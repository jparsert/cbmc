// Author: OpenAI Codex
/// \file Derive rank expressions from loop guards and updates.

#include "ranking_synthesis.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/expr_util.h>
#include <util/find_symbols.h>

#include <algorithm>
#include <set>

namespace
{
constexpr std::size_t max_terms = 24;
constexpr std::size_t max_predicates = 8;
constexpr std::size_t max_expression_visits = 512;
constexpr std::size_t max_rank_queries = 96;

bool integer_term(const exprt &term)
{
  return term.type().id() == ID_signedbv || term.type().id() == ID_unsignedbv;
}

bool comparison(const exprt &term)
{
  const auto &id = term.id();
  return id == ID_equal || id == ID_notequal || id == ID_lt || id == ID_le ||
         id == ID_gt || id == ID_ge;
}

/// Generate distances from same-width expressions compared in a guard.
void append_guard_distances(const exprt &expr, std::vector<exprt> &terms)
{
  if(!comparison(expr) || expr.operands().size() != 2)
    return;
  const auto &lhs = expr.operands()[0], &rhs = expr.operands()[1];
  if(integer_term(lhs) && lhs.type() == rhs.type())
  {
    terms.emplace_back(minus_exprt(lhs, rhs));
    terms.emplace_back(minus_exprt(rhs, lhs));
  }
}

/// A tested or updated bit can be a useful phase component.
void append_bit_projections(const exprt &expr, std::vector<exprt> &terms)
{
  if(expr.id() != ID_bitand && expr.id() != ID_bitxor && expr.id() != ID_bitor)
    return;
  if(expr.operands().size() != 2 || !integer_term(expr))
    return;
  for(std::size_t i : {0, 1})
  {
    const auto &value = expr.operands()[i];
    const auto &mask = expr.operands()[1 - i];
    const auto bits = numeric_cast<mp_integer>(mask);
    if(
      !bits || *bits <= 0 || value.type() != mask.type() || value.is_constant())
      continue;
    terms.emplace_back(bitand_exprt(value, mask));
    auto remaining = *bits;
    mp_integer bit = 1;
    for(unsigned found = 0; remaining != 0 && found < 4; bit *= 2)
    {
      if(remaining % 2 != 0)
      {
        terms.emplace_back(
          bitand_exprt(value, from_integer(bit, value.type())));
        ++found;
      }
      remaining /= 2;
    }
  }
}

/// Any registered generator may propose expressions. Only the common SAT
/// check below establishes that a proposal ranks a transition.
using generatort = void (*)(const exprt &, std::vector<exprt> &);
constexpr generatort term_generators[] = {
  append_bit_projections,
  append_guard_distances};

struct directed_termt
{
  exprt before, after;
  bool increasing;

  exprt strict() const
  {
    return binary_relation_exprt(after, increasing ? ID_gt : ID_lt, before);
  }

  exprt weak() const
  {
    return binary_relation_exprt(after, increasing ? ID_ge : ID_le, before);
  }
};
} // namespace

std::optional<scalar_rankt> find_scalar_rank(
  const std::vector<symbol_exprt> &variables,
  const exprt &steps,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver)
{
  for(std::size_t i = 0; i < variables.size(); ++i)
    if(integer_term(variables[i]))
      for(bool increasing : {false, true})
      {
        const scalar_rankt rank{i, increasing};
        if(
          solver.unsatisfiable(
            and_exprt(steps, not_exprt(space.strict_progress(rank)))))
          return rank;
      }
  return {};
}

path_ranking_synthesist::path_ranking_synthesist(
  const single_loop_modelt &loop,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  bool lexicographic)
  : loop(loop), space(space), solver(solver), lexicographic(lexicographic)
{
  const std::set<symbol_exprt> head(
    loop.variables.begin(), loop.variables.end());
  const auto usable = [&](const exprt &expr)
  {
    if(has_subexpr(expr, ID_side_effect))
      return false;
    const auto symbols = find_symbols(expr);
    return !symbols.empty() &&
           std::all_of(
             symbols.begin(),
             symbols.end(),
             [&](const auto &symbol) { return head.count(symbol); });
  };
  const auto append_unique =
    [&](exprt expr, std::vector<exprt> &out, std::size_t limit)
  {
    if(out.size() >= limit)
      return;
    expr = solver.simplify(std::move(expr));
    if(
      !expr.is_constant() && usable(expr) &&
      std::find(out.begin(), out.end(), expr) == out.end())
      out.push_back(std::move(expr));
  };

  std::size_t visits = 0;
  const auto visit = [&](const exprt &root, bool guard)
  {
    std::vector<const exprt *> pending{&root};
    while(!pending.empty() && visits < max_expression_visits)
    {
      const auto &expr = *pending.back();
      pending.pop_back();
      ++visits;
      if(expr.id() == ID_if)
        append_unique(to_if_expr(expr).cond(), predicates, max_predicates);
      if(guard && comparison(expr))
        append_unique(expr, predicates, max_predicates);
      std::vector<exprt> proposals;
      for(auto generate : term_generators)
        generate(expr, proposals);
      for(auto &proposal : proposals)
        append_unique(std::move(proposal), terms, max_terms);
      for(auto it = expr.operands().rbegin(); it != expr.operands().rend();
          ++it)
        pending.push_back(&*it);
    }
  };
  const auto inspect = [&](const exprt &root, bool guard)
  {
    // Keep comparisons whose expression structure simplification removes.
    // The simplified form can expose constants in masks and arithmetic.
    visit(root, guard);
    if(visits < max_expression_visits)
    {
      const auto simplified = solver.simplify(root);
      if(simplified != root)
        visit(simplified, guard);
    }
  };

  for(const auto &path : loop.paths)
  {
    inspect(path.guard, true);
    for(const auto &variable : loop.variables)
    {
      exprt value = variable;
      path.updates(value);
      if(value != variable)
        inspect(value, false);
    }
  }
  for(const auto &variable : loop.variables)
    if(variable.type().id() == ID_signedbv)
      append_unique(
        less_than_exprt(variable, from_integer(0, variable.type())),
        predicates,
        max_predicates);
}

std::optional<exprt>
path_ranking_synthesist::find_progress(const exprt &steps) const
{
  if(terms.empty())
    return {};
  std::vector<directed_termt> derived;
  for(const auto &term : terms)
    for(bool increasing : {false, true})
      derived.push_back({term, space.post_value(term), increasing});

  // Try guard distances before bit projections. Scalar ranks have already
  // been tried by the caller.
  std::stable_partition(derived.begin(), derived.end(), [](const auto &term) {
    return term.before.id() == ID_minus;
  });

  std::size_t remaining = max_rank_queries;
  const auto implies = [&](const exprt &condition)
  {
    if(!remaining || !rank_queries_left)
      return false;
    --remaining;
    --rank_queries_left;
    ++solver.derived_rank_queries;
    const bool holds =
      solver.unsatisfiable(and_exprt(steps, not_exprt(condition)));
    if(!holds)
      ++solver.derived_rank_counterexamples;
    return holds;
  };
  for(const auto &term : derived)
    if(const auto progress = term.strict(); implies(progress))
      return progress;

  if(!lexicographic || loop.variables.size() > 8)
    return {};
  std::vector<directed_termt> components = derived;
  for(const auto &variable : loop.variables)
    if(integer_term(variable))
      for(bool increasing : {false, true})
        components.push_back(
          {variable, space.post_value(variable), increasing});
  for(std::size_t i = 0;
      i < components.size() && remaining && rank_queries_left;
      ++i)
  {
    const auto &primary = components[i];
    const auto strict = primary.strict();
    if(!implies(primary.weak()) || implies(not_exprt(strict)))
      continue;
    for(std::size_t j = 0;
        j < components.size() && remaining && rank_queries_left;
        ++j)
    {
      // The separate scalar-pair search already covers pairs of variables.
      if(
        (i >= derived.size() && j >= derived.size()) ||
        primary.before == components[j].before)
        continue;
      // The first component is already nondecreasing in its direction.
      // Check the second component only on transitions where it ties.
      const auto tie = equal_exprt(primary.after, primary.before);
      if(!implies(or_exprt(not_exprt(tie), components[j].strict())))
        continue;
      return or_exprt(
        strict,
        and_exprt(
          equal_exprt(primary.after, primary.before), components[j].strict()));
    }
  }
  return {};
}

bool enumerate_rank_terms(
  const single_loop_modelt &loop,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  rank_deadlinet deadline,
  const std::function<bool(const exprt &)> &visit,
  const std::function<bool()> &finish_layer)
{
  const auto expired = [&]
  { return std::chrono::steady_clock::now() >= deadline; };
  std::set<exprt> seen;
  std::vector<std::vector<exprt>> layers(1);
  const path_ranking_synthesist seeds(loop, space, solver, false);
  const auto add = [&](exprt term)
  {
    term = solver.simplify(std::move(term));
    if(!seen.insert(term).second)
      return false;
    layers.back().push_back(term);
    if(term.is_constant())
      return false;
    ++solver.iterative_rank_terms;
    return visit(term);
  };

  for(const auto &variable : loop.variables)
    if(integer_term(variable))
    {
      if(expired())
        return false;
      if(add(variable))
        return true;
      add(from_integer(0, variable.type()));
      add(from_integer(1, variable.type()));
    }
  if(!expired() && finish_layer())
    return true;

  // Depth measures added operators above a variable or a typed constant.
  // Use one operand from the preceding layer so pairs are visited once.
  for(std::size_t depth = 1; !expired() && !layers.back().empty(); ++depth)
  {
    solver.iterative_rank_depth = std::max(solver.iterative_rank_depth, depth);
    layers.emplace_back();
    for(std::size_t i = 0; i < depth && !expired(); ++i)
      for(std::size_t j = 0; j < depth && !expired(); ++j)
      {
        if(std::max(i, j) != depth - 1)
          continue;
        for(const auto &a : layers[i])
        {
          if(expired())
            break;
          for(const auto &b : layers[j])
          {
            if(expired())
              break;
            if(a.type() != b.type())
              continue;
            if(
              add(plus_exprt(a, b)) || (!expired() && add(minus_exprt(a, b))) ||
              (!expired() && add(bitand_exprt(a, b))))
              return true;
            for(const auto &predicate : seeds.split_predicates())
            {
              if(expired())
                break;
              if(add(if_exprt(predicate, a, b)))
                return true;
            }
          }
        }
      }
    if(!expired() && finish_layer())
      return true;
  }
  return false;
}
