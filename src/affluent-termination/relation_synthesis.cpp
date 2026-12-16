// Author: OpenAI Codex
/// \file
/// Enumerate finite-width ranking expressions and verify their strict order.

#include <util/arith_tools.h>
#include <util/expr_util.h>

#include <goto-synthesizer/cegis_evaluator.h>
#include <goto-synthesizer/expr_enumerator.h>

#include "relations.h"

std::vector<exprt> affluence_obligationst::arithmetic_rank_terms(
  const std::vector<symbol_exprt> &variables) const
{
  expr_sett inputs;
  for(const auto &v : variables)
    if(v.type().id() == ID_unsignedbv || v.type().id() == ID_signedbv)
      inputs.insert(v);

  // Bound the quadratic grammar before enumeration.
  if(inputs.size() > 8)
    return {};

  leaf_enumeratort leaves(inputs, ns);
  std::vector<exprt> result;
  for(const auto &op : {ID_plus, ID_minus})
  {
    binary_functional_enumeratort terms(op, leaves, leaves, ns);
    for(const auto &term : terms.enumerate(3))
    {
      // Keep differences simplified to x + (-y), but skip constants
      // and products introduced by simplification of x-x and x+x.
      if(term.id() == ID_plus || term.id() == ID_minus)
        result.push_back(term);
    }
  }
  return result;
}

std::optional<exprt> affluence_obligationst::synthesize_progress(
  const exprt &step,
  const std::vector<symbol_exprt> &variables,
  const loop_relation_spacet &space) const
{
  const auto terms = arithmetic_rank_terms(variables);
  if(terms.empty())
    return {};

  std::vector<exprt> symbols;
  for(const auto &v : variables)
    if(v.type().id() == ID_unsignedbv || v.type().id() == ID_signedbv)
    {
      symbols.push_back(v);
      symbols.push_back(space.post_value(v));
    }

  std::vector<cext> examples;
  for(const auto &term : terms)
  {
    // The path example evaluator only supports the binary fragment.
    if(has_subexpr(term, ID_unary_minus))
      continue;
    for(const auto &order : {ID_lt, ID_gt})
    {
      binary_relation_exprt progress(space.post_value(term), order, term);
      cegis_evaluatort evaluator(progress, examples);
      bool rejected = false;
      for(const auto &example : examples)
        if(!evaluator.holds_on(example))
        {
          rejected = true;
          break;
        }
      if(rejected)
        continue;

      cext example(cext::violation_typet::cex_other);
      ++sat_queries;
      const auto start = std::chrono::steady_clock::now();
      auto result = cegis_verifiert::verify_relation(
        and_exprt(step, not_exprt(progress)), symbols, ns, messages, example);
      solver_time += std::chrono::steady_clock::now() - start;
      if(result == decision_proceduret::resultt::D_UNSATISFIABLE)
        return progress;
      if(result == decision_proceduret::resultt::D_ERROR)
        throw affluence_inconclusivet("relation verifier failed");
      if(example.loop_entry_values.size() == symbols.size())
        examples.push_back(std::move(example));
    }
  }
  return {};
}

namespace
{
/// Enumerate max(u, max(v-c, 0)) using unsigned saturating subtraction.
void append_truncated_maxima(
  const std::vector<symbol_exprt> &variables,
  std::vector<exprt> &terms)
{
  for(const auto &u : variables)
    for(const auto &v : variables)
    {
      if(u == v || u.type() != v.type() || u.type().id() != ID_unsignedbv)
        continue;
      for(int offset : {0, 1, 2})
      {
        const exprt c = from_integer(offset, v.type());
        const if_exprt truncated(
          less_than_exprt(v, c), from_integer(0, v.type()), minus_exprt(v, c));
        terms.emplace_back(
          if_exprt(less_than_exprt(u, truncated), truncated, u));
      }
    }
}
} // namespace

std::vector<exprt>
ranking_template_terms(const std::vector<symbol_exprt> &variables)
{
  // Register generators here. Each appends finite-width integer terms, and
  // the caller checks their ranking obligations against the actual steps.
  using generatort =
    void (*)(const std::vector<symbol_exprt> &, std::vector<exprt> &);
  static const generatort generators[] = {append_truncated_maxima};
  std::vector<exprt> terms;
  for(auto generate : generators)
    generate(variables, terms);
  return terms;
}
