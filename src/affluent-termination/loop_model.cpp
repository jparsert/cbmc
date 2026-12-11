// Author: OpenAI Codex
/// \file
/// Extract loop-head transitions from a C GOTO program.

#include "loop_model.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/expr_util.h>
#include <util/find_symbols.h>
#include <util/namespace.h>
#include <util/std_code.h>
#include <util/symbol.h>

#include <goto-programs/goto_model.h>

#include "loop_facts.h"
#include "relations.h"

#include <algorithm>
#include <map>
#include <set>

namespace
{
using pct = goto_programt::const_targett;

struct loop_boundst
{
  pct head;
  pct latch; // Last instruction with a back edge to head.

  bool contains(pct pc) const
  {
    return head->location_number <= pc->location_number &&
           pc->location_number <= latch->location_number;
  }
};

struct loop_regiont
{
  loop_boundst bounds;
  std::vector<loop_regiont> children;
};

/// Back edges define a forest of disjoint or strictly nested regions.
/// Validate entries against every region, including each enclosing loop.
std::vector<loop_regiont>
find_loops(const goto_programt &body, bool sequential, bool allow_nested)
{
  std::map<unsigned, loop_boundst> by_head;
  for(auto pc = body.instructions.begin(); pc != body.instructions.end(); ++pc)
  {
    if(pc->is_goto())
    {
      if(pc->targets.size() != 1)
        throw affluence_inconclusivet("multi-target GOTO");
      if(pc->is_backwards_goto())
      {
        const auto head = pc->get_target();
        by_head.insert_or_assign(head->location_number, loop_boundst{head, pc});
      }
    }
    else if(!(pc->is_assign() || pc->is_decl() || pc->is_dead() ||
              pc->is_skip() || pc->is_location() || pc->is_assume() ||
              pc->is_assert() || pc->is_set_return_value() ||
              pc->is_end_function()))
      throw affluence_inconclusivet(
        "unsupported instruction in function: " + pc->to_string());
  }

  if(!sequential && by_head.size() > 1)
    throw affluence_inconclusivet("multiple loop heads");

  std::vector<loop_regiont> loops;
  std::vector<loop_regiont *> parents;
  for(const auto &entry : by_head)
  {
    const auto &loop = entry.second;
    while(!parents.empty() && !parents.back()->bounds.contains(loop.head))
      parents.pop_back();
    if(
      !parents.empty() &&
      (!allow_nested || !parents.back()->bounds.contains(loop.latch)))
      throw affluence_inconclusivet("nested or overlapping loops");
    auto &siblings = parents.empty() ? loops : parents.back()->children;
    siblings.push_back({loop, {}});
    parents.push_back(&siblings.back());
  }
  for(auto pc = body.instructions.begin(); pc != body.instructions.end(); ++pc)
    if(pc->is_goto() && !pc->condition().is_false())
    {
      const auto target = pc->get_target();
      for(const auto &entry : by_head)
      {
        const auto &bounds = entry.second;
        if(
          bounds.contains(target) && target != bounds.head &&
          !bounds.contains(pc))
          throw affluence_inconclusivet("jump into loop interior");
      }
    }
  return loops;
}

using variable_mapt = std::map<irep_idt, symbol_exprt>;

void collect_variables(
  const exprt &expr,
  const namespacet &ns,
  variable_mapt &variables)
{
  const auto &type = expr.type();
  if(
    type.id() != ID_signedbv && type.id() != ID_unsignedbv &&
    type.id() != ID_bool && type.id() != ID_c_bool)
    throw affluence_inconclusivet("non-integer loop expression");

  if(expr.id() == ID_symbol)
  {
    const auto &symbol = ns.lookup(to_symbol_expr(expr));
    if(
      symbol.is_static_lifetime || symbol.is_volatile ||
      symbol.type.get_bool(ID_C_volatile) || type.get_bool(ID_C_volatile))
      throw affluence_inconclusivet("global, static or volatile loop variable");
    auto insertion = variables.emplace(symbol.name, to_symbol_expr(expr));
    if(insertion.first->second.type() != type)
      throw affluence_inconclusivet(
        "variable used with inconsistent GOTO types");
    return;
  }

  if(expr.id() == ID_side_effect && expr.get(ID_statement) == ID_nondet)
    return;

  static const std::set<irep_idt> operators = {
    ID_constant, ID_typecast, ID_plus, ID_minus,  ID_unary_minus,
    ID_mult,     ID_div,      ID_mod,  ID_equal,  ID_notequal,
    ID_lt,       ID_le,       ID_gt,   ID_ge,     ID_not,
    ID_and,      ID_or,       ID_if,   ID_bitand, ID_bitor,
    ID_bitxor,   ID_bitnot,   ID_ashr, ID_lshr,   ID_shl};
  if(operators.count(expr.id()) == 0)
    throw affluence_inconclusivet(
      "unsupported loop expression: " + id2string(expr.id()));
  for(const auto &operand : expr.operands())
    collect_variables(operand, ns, variables);
}

variable_mapt loop_variables(
  const loop_boundst &loop,
  const namespacet &ns,
  bool keep_locals = false)
{
  variable_mapt variables;
  for(auto pc = loop.head; pc != std::next(loop.latch); ++pc)
  {
    if(pc->is_assign())
    {
      if(pc->assign_lhs().id() != ID_symbol)
        throw affluence_inconclusivet("indirect assignment");
      collect_variables(pc->assign_lhs(), ns, variables);
      collect_variables(pc->assign_rhs(), ns, variables);
    }
    else if(pc->is_goto() || pc->is_assume())
      collect_variables(pc->condition(), ns, variables);
  }
  // At internal cutpoints locals may be live across a transition.
  if(keep_locals)
    return variables;
  // Project iteration-local storage out of the loop-head state. Later checks
  // reject any residual reference after sequential substitution.
  for(auto pc = loop.head; pc != std::next(loop.latch); ++pc)
    if(pc->is_decl())
      variables.erase(pc->decl_symbol().identifier());
  for(auto pc = loop.head; pc != std::next(loop.latch); ++pc)
    if(pc->is_dead() && variables.count(pc->dead_symbol().identifier()))
      throw affluence_inconclusivet("loop-carried variable lifetime ends");
  return variables;
}

exprt evaluate(exprt expr, const iteration_patht &path)
{
  path.updates(expr);
  return expr;
}

struct work_itemt
{
  pct pc;
  iteration_patht path;
};

struct summary_exitt
{
  pct target;
  std::vector<symbol_exprt> zero_values;
  std::vector<binary_relation_exprt> inequalities;
};

struct loop_summaryt
{
  std::set<symbol_exprt> modified;
  std::vector<summary_exitt> exits;
  std::set<binary_relation_exprt> candidates;
};

using loop_summariest = std::map<unsigned, loop_summaryt>;
struct cutpointt
{
  pct instruction;
  exprt guard;
  exprt suggested_guard;
};
using cutpointst = std::map<unsigned, cutpointt>;

using path_snapshots_t =
  std::map<unsigned, std::optional<std::vector<iteration_patht>>>;

struct loop_path_observationst
{
  path_snapshots_t entries;
  path_snapshots_t exits;
};

/// Drop optional facts for a location if its complete path set is too large.
void record_path(
  path_snapshots_t &snapshots,
  pct location,
  const iteration_patht &path)
{
  auto &paths = snapshots.try_emplace(location->location_number, std::in_place)
                  .first->second;
  if(paths && paths->size() == 16)
    paths.reset();
  if(paths)
    paths->push_back(path);
}

const std::vector<iteration_patht> *
paths_at(const path_snapshots_t &snapshots, pct location)
{
  const auto it = snapshots.find(location->location_number);
  return it != snapshots.end() && it->second ? &*it->second : nullptr;
}

/// Propose a guard comparison and its complement. Normalize both so the
/// variable havoced by the summary is on the left. SAT will decide which
/// polarity (if either) holds across all paths to a particular exit.
void collect_guard_bounds(const exprt &guard, loop_summaryt &summary)
{
  const auto op = guard.id();
  if(op == ID_and || op == ID_or || op == ID_not)
  {
    for(const auto &part : guard.operands())
      collect_guard_bounds(part, summary);
    return;
  }
  if(op != ID_lt && op != ID_le && op != ID_gt && op != ID_ge)
    return;
  const auto &comparison = to_binary_relation_expr(guard);
  auto left = comparison.lhs();
  auto right = comparison.rhs();
  if(
    left.id() != ID_symbol || right.id() != ID_symbol ||
    left.type() != right.type() ||
    (left.type().id() != ID_signedbv && left.type().id() != ID_unsignedbv))
    return;
  bool less = op == ID_lt || op == ID_le;
  const bool strict = op == ID_lt || op == ID_gt;
  if(!summary.modified.count(to_symbol_expr(left)))
  {
    std::swap(left, right);
    less = !less;
  }
  if(
    !summary.modified.count(to_symbol_expr(left)) ||
    summary.modified.count(to_symbol_expr(right)))
    return;
  summary.candidates.emplace(
    left, less ? (strict ? ID_lt : ID_le) : (strict ? ID_gt : ID_ge), right);
  summary.candidates.emplace(
    left, less ? (strict ? ID_ge : ID_gt) : (strict ? ID_le : ID_lt), right);
}

/// Include every structural exit, even when it may be infeasible. The
/// enclosing proof may use this summary only after proving the child.
loop_summaryt summarize_loop(
  const goto_programt &body,
  const loop_boundst &loop,
  const affluence_obligationst &solver,
  bool propose_inequalities)
{
  loop_summaryt summary;
  std::map<unsigned, std::pair<pct, exprt::operandst>> exit_edges;
  for(auto pc = loop.head; loop.contains(pc); ++pc)
  {
    if(pc->is_assign())
      summary.modified.insert(to_symbol_expr(pc->assign_lhs()));
    if(pc->is_decl())
      summary.modified.insert(pc->decl_symbol());
    if(pc->is_dead())
      summary.modified.insert(pc->dead_symbol());
    for(auto next : body.get_successors(pc))
      if(!loop.contains(next))
      {
        auto &exit =
          exit_edges
            .try_emplace(next->location_number, next, exprt::operandst{})
            .first->second;
        // Each guard describes the state immediately before this exit.
        if(
          pc->is_goto() && next == pc->get_target() && next != std::next(pc) &&
          !has_subexpr(pc->condition(), ID_side_effect))
          exit.second.push_back(pc->condition());
        else
          exit.second.push_back(true_exprt());
      }
  }
  if(propose_inequalities)
    for(auto pc = loop.head; loop.contains(pc); ++pc)
      if(pc->is_goto())
        collect_guard_bounds(pc->condition(), summary);

  // Restore a zero value only when every edge to this destination forces it.
  for(const auto &entry : exit_edges)
  {
    const auto &exit = entry.second;
    summary_exitt effect{exit.first, {}, {}};
    const auto guard = disjunction(exit.second);
    for(const auto &variable : find_symbols(guard))
      if(
        summary.modified.count(variable) &&
        (variable.type().id() == ID_signedbv ||
         variable.type().id() == ID_unsignedbv) &&
        solver.unsatisfiable(and_exprt(
          guard, notequal_exprt(variable, from_integer(0, variable.type())))))
        effect.zero_values.push_back(variable);
    summary.exits.push_back(std::move(effect));
  }
  return summary;
}

void enumerate_paths_from(
  const loop_boundst &loop,
  pct source,
  exprt source_guard,
  const loop_summariest &summaries,
  const cutpointst &cutpoints,
  single_loop_modelt &model,
  loop_path_observationst *observations = nullptr)
{
  iteration_patht initial;
  initial.guard = std::move(source_guard);
  const auto &location = model.control_location;
  if(location)
    initial.guard = conjunction(
      initial.guard,
      equal_exprt(
        *location, from_integer(source->location_number, location->type())));
  std::vector<work_itemt> pending{{source, std::move(initial)}};

  // A budget exhaustion invalidates the entire extraction. Dropping an edge
  // at this point could incorrectly prove termination of the remaining paths.
  auto follow = [&](pct next, iteration_patht path, const exprt &guard)
  {
    if(guard.is_false())
      return;
    if(!guard.is_true())
      path.guard = conjunction(std::move(path.guard), guard);
    if(cutpoints.count(next->location_number))
    {
      if(model.paths.size() == 16)
        throw affluence_inconclusivet("loop path limit reached (maximum 16 paths per obligation)");
      if(location)
      {
        path.cutpoint_edge = {source->location_number, next->location_number};
        path.updates.set(
          *location, from_integer(next->location_number, location->type()));
      }
      model.paths.push_back(std::move(path));
    }
    else if(loop.contains(next))
      pending.push_back({next, std::move(path)});
    else if(observations)
      record_path(observations->exits, next, path);
  };

  std::set<symbol_exprt> head_symbols(
    model.variables.begin(), model.variables.end());
  const auto uses_only_head_symbols = [&](const exprt &value)
  {
    for(const auto &symbol : find_symbols(value))
      if(!head_symbols.count(symbol))
        return false;
    return true;
  };
  auto check_head_expression = [&](const exprt &value)
  {
    if(!uses_only_head_symbols(value))
      throw affluence_inconclusivet("uninitialized or unprojected loop local");
  };

  std::size_t steps = 0;
  while(!pending.empty())
  {
    if(++steps > 4096)
      throw affluence_inconclusivet("loop path exploration budget exhausted");
    auto item = std::move(pending.back());
    pending.pop_back();
    const auto pc = item.pc;
    auto &path = item.path;
    const auto summary = summaries.find(pc->location_number);
    if(summary != summaries.end())
    {
      if(observations)
        record_path(observations->entries, pc, path);
      for(const auto &symbol : summary->second.modified)
      {
        path.exit_bounds.erase(symbol.identifier());
        path.updates.set(
          symbol,
          side_effect_expr_nondett(symbol.type(), pc->source_location()));
      }
      for(const auto &exit : summary->second.exits)
      {
        auto next_path = path;
        for(const auto &variable : exit.zero_values)
          next_path.updates.set(variable, from_integer(0, variable.type()));
        for(const auto &fact : exit.inequalities)
        {
          const auto bound = evaluate(fact.rhs(), path);
          if(
            !has_subexpr(bound, ID_side_effect) &&
            uses_only_head_symbols(bound))
          {
            next_path.exit_bounds[to_symbol_expr(fact.lhs()).identifier()]
              .emplace_back(fact.id(), bound);
          }
        }
        follow(exit.target, std::move(next_path), true_exprt());
      }
      continue;
    }
    if(pc->is_end_function())
      continue;
    if(pc->is_goto())
    {
      const exprt guard = evaluate(pc->condition(), path);
      check_head_expression(guard);
      // When a guard depends on a fresh choice, allowing either successor
      // overapproximates it (exact for an unconstrained Boolean choice).
      if(has_subexpr(guard, ID_side_effect))
      {
        follow(pc->get_target(), path, true_exprt());
        follow(std::next(pc), std::move(path), true_exprt());
        continue;
      }
      follow(pc->get_target(), path, guard);
      follow(std::next(pc), std::move(path), boolean_negate(guard));
    }
    else
    {
      if(pc->is_decl() || pc->is_dead())
      {
        const auto &symbol =
          pc->is_decl() ? pc->decl_symbol() : pc->dead_symbol();
        path.exit_bounds.erase(symbol.identifier());
        if(location && head_symbols.count(symbol))
          path.updates.set(
            symbol,
            side_effect_expr_nondett(symbol.type(), pc->source_location()));
        else
          path.updates.erase(symbol.identifier());
      }
      if(pc->is_assign())
      {
        const exprt value = evaluate(pc->assign_rhs(), path);
        check_head_expression(value);
        const auto &lhs = to_symbol_expr(pc->assign_lhs());
        const auto &rhs = pc->assign_rhs();
        // Direct copies preserve bounds, including through local temporaries.
        // Every other write forgets the old value's bounds.
        if(rhs != lhs)
        {
          path.exit_bounds.erase(lhs.identifier());
          if(rhs.id() == ID_symbol)
          {
            const auto source =
              path.exit_bounds.find(to_symbol_expr(rhs).identifier());
            if(source != path.exit_bounds.end())
              path.exit_bounds.emplace(lhs.identifier(), source->second);
          }
        }
        path.updates.set(lhs, value);
      }
      // Capture arithmetic failures before a later guard or break can hide
      // them. Ordinary assertions never serve as loop invariants.
      if(pc->is_assert())
      {
        const auto &property = pc->source_location().get_property_class();
        if(
          property == "overflow" || property == "division-by-zero" ||
          property == "undefined-shift")
        {
          auto failure = and_exprt(
            path.guard, boolean_negate(evaluate(pc->condition(), path)));
          check_head_expression(failure);
          if(has_subexpr(failure, ID_side_effect))
            throw affluence_inconclusivet(
              property == "overflow" ? "nondeterministic overflow check"
              : property == "undefined-shift"
                ? "nondeterministic shift check"
                : "nondeterministic zero-divisor check");
          auto &failures = property == "overflow" ? model.overflow_cases
                           : property == "undefined-shift"
                             ? model.undefined_shift_cases
                             : model.zero_divisor_cases;
          failures.push_back(std::move(failure));
        }
      }
      const exprt guard =
        pc->is_assume() ? evaluate(pc->condition(), path) : true_exprt();
      check_head_expression(guard);
      follow(
        std::next(pc),
        std::move(path),
        has_subexpr(guard, ID_side_effect) ? true_exprt() : guard);
    }
  }
}

/// Move a cutpoint past a pure sequence of exit guards if the only way into
/// the skipped prefix is through the original head.
void collect_cutpoints(
  const loop_regiont &region,
  const std::set<unsigned> &jump_targets,
  cutpointst &result)
{
  const auto &loop = region.bounds;
  auto point = loop.head;
  exprt::operandst guards;
  exprt suggested_guard = true_exprt();
  for(auto pc = loop.head; pc != loop.latch; ++pc)
  {
    if(pc != loop.head && jump_targets.count(pc->location_number))
      break;
    if(pc->is_skip() || pc->is_location())
      continue;
    if(
      !pc->is_goto() || pc->condition().is_true() ||
      pc->get_target()->location_number <= loop.latch->location_number ||
      has_subexpr(pc->condition(), ID_side_effect))
      break;
    const auto next = std::next(pc);
    if(jump_targets.count(next->location_number))
    {
      // It is still a useful invariant template, even when the next
      // instruction has other predecessors and cannot be used here.
      suggested_guard = boolean_negate(pc->condition());
      break;
    }
    guards.push_back(boolean_negate(pc->condition()));
    point = next;
  }
  const auto guard = conjunction(guards);
  result.emplace(
    point->location_number,
    cutpointt{point, guard, conjunction(guard, suggested_guard)});
  for(const auto &child : region.children)
    collect_cutpoints(child, jump_targets, result);
}

/// Removing cutpoints must leave an acyclic graph. This guarantees that
/// every infinite execution inside this region induces infinitely many steps.
void check_cutpoints(
  const goto_programt &body,
  const loop_boundst &loop,
  const cutpointst &cutpoints)
{
  auto internal = [&](pct pc)
  { return loop.contains(pc) && !cutpoints.count(pc->location_number); };
  std::map<unsigned, unsigned> indegree;
  for(auto pc = loop.head; loop.contains(pc); ++pc)
    if(internal(pc))
    {
      indegree.try_emplace(pc->location_number, 0);
      for(auto next : body.get_successors(pc))
        if(internal(next))
          ++indegree[next->location_number];
    }
  std::vector<pct> pending;
  for(auto pc = loop.head; loop.contains(pc); ++pc)
    if(internal(pc) && indegree.at(pc->location_number) == 0)
      pending.push_back(pc);
  for(std::size_t i = 0; i < pending.size(); ++i)
    for(auto next : body.get_successors(pending[i]))
      if(internal(next) && --indegree.at(next->location_number) == 0)
        pending.push_back(next);
  if(pending.size() != indegree.size())
    throw affluence_inconclusivet("cutpoints do not cover all loop cycles");
}

single_loop_modelt extract_cutpoint_model(
  const goto_programt &body,
  const loop_regiont &region,
  const irep_idt &function,
  const namespacet &ns,
  const affluence_obligationst &solver,
  bool inner_entries)
{
  std::set<unsigned> jump_targets;
  for(const auto &pc : body.instructions)
    if(pc.is_goto())
      jump_targets.insert(pc.get_target()->location_number);
  cutpointst cutpoints;
  collect_cutpoints(region, jump_targets, cutpoints);
  check_cutpoints(body, region.bounds, cutpoints);

  single_loop_modelt result;
  result.has_loop = true;
  for(const auto &entry : loop_variables(region.bounds, ns, true))
    result.variables.push_back(entry.second);
  result.control_location.emplace(
    id2string(function) + "#cutpoint", unsignedbv_typet(32));
  result.variables.push_back(*result.control_location);
  std::vector<std::pair<unsigned, exprt>> guards;
  for(const auto &point : cutpoints)
  {
    enumerate_paths_from(
      region.bounds,
      point.second.instruction,
      point.second.guard,
      {},
      cutpoints,
      result);
    guards.emplace_back(point.first, point.second.suggested_guard);
  }
  // Region entry is through the outer head. Its possible shifted prefix
  // contains only skips and guards that leave the entire region.
  apply_cutpoint_facts(
    result, guards, cutpoints.begin()->first, solver, inner_entries);
  return result;
}

single_loop_modelt extract_compositional_model(
  const goto_programt &body,
  const loop_regiont &region,
  const namespacet &ns,
  const affluence_obligationst &solver,
  std::vector<single_loop_modelt> &obligations,
  const fact_optionst &options,
  bool inner_loop,
  const std::vector<iteration_patht> *arrivals,
  const exprt &enclosing_fact,
  loop_path_observationst &observations)
{
  loop_summariest summaries;
  for(const auto &child : region.children)
    summaries.emplace(
      child.bounds.head->location_number,
      summarize_loop(
        body, child.bounds, solver, options.inner_exit_inequalities));

  single_loop_modelt result;
  result.has_loop = true;
  const auto &loop = region.bounds;
  for(const auto &entry : loop_variables(loop, ns))
    result.variables.push_back(entry.second);
  const cutpointst head{
    {loop.head->location_number, {loop.head, true_exprt(), true_exprt()}}};
  const auto enumerate = [&](loop_path_observationst *capture)
  {
    enumerate_paths_from(
      loop, loop.head, true_exprt(), summaries, head, result, capture);
  };
  // Use conservative summaries when collecting arrivals or establishing
  // induction. A refined exit summary may rely on these very facts.
  enumerate(
    (options.inner_entries && (arrivals || !region.children.empty())) ||
        (inner_loop && options.inner_exit_inequalities)
      ? &observations
      : nullptr);
  if(arrivals)
    apply_inner_entry_facts(result, *arrivals, enclosing_fact, solver);

  bool summaries_refined = false;
  for(const auto &child : region.children)
  {
    loop_path_observationst child_observations;
    auto model = extract_compositional_model(
      body,
      child,
      ns,
      solver,
      obligations,
      options,
      true,
      options.inner_entries ? paths_at(observations.entries, child.bounds.head)
                            : nullptr,
      result.inner_entry_fact,
      child_observations);
    auto &summary = summaries.at(child.bounds.head->location_number);
    if(!model.inner_entry_fact.is_true())
      for(auto &exit : summary.exits)
        if(const auto *paths = paths_at(child_observations.exits, exit.target))
          for(const auto &zero :
              verified_inner_exit_zeroes(model, *paths, solver))
            if(
              summary.modified.count(zero) &&
              std::find(
                exit.zero_values.begin(), exit.zero_values.end(), zero) ==
                exit.zero_values.end())
            {
              exit.zero_values.push_back(zero);
              summaries_refined = true;
            }
    if(options.inner_exit_inequalities && !summary.candidates.empty())
    {
      for(auto &exit : summary.exits)
        if(const auto *paths = paths_at(child_observations.exits, exit.target))
        {
          exit.inequalities = verified_inner_exit_inequalities(
            model, *paths, summary.candidates, solver);
          for(const auto &fact : exit.inequalities)
            model.exit_inequalities.emplace_back(
              exit.target->location_number, fact);
          summaries_refined |= !exit.inequalities.empty();
        }
    }
    obligations.push_back(std::move(model));
  }
  if(summaries_refined)
  {
    result.paths.clear();
    result.overflow_cases.clear();
    result.zero_divisor_cases.clear();
    result.undefined_shift_cases.clear();
    enumerate(nullptr);
    restrict_to_loop_head_fact(result, result.inner_entry_fact);
  }
  return result;
}
} // namespace

std::vector<single_loop_modelt> extract_affluence_loops(
  const goto_modelt &model,
  const irep_idt &function,
  const affluence_obligationst &solver,
  fact_optionst options,
  bool sequential,
  nested_loop_strategyt nested)
{
  const auto it = model.goto_functions.function_map.find(function);
  if(
    it == model.goto_functions.function_map.end() ||
    !it->second.body_available())
    throw affluence_inconclusivet(
      "function body unavailable: " + id2string(function));

  const auto &body = it->second.body;
  const namespacet ns(model.symbol_table);
  std::vector<single_loop_modelt> results;
  for(const auto &region :
      find_loops(body, sequential, nested != nested_loop_strategyt::off))
  {
    if(!region.children.empty() && nested == nested_loop_strategyt::cutpoints)
    {
      results.push_back(
        extract_cutpoint_model(
          body, region, function, ns, solver, options.inner_entries));
      continue;
    }
    loop_path_observationst observations;
    auto result = extract_compositional_model(
      body,
      region,
      ns,
      solver,
      results,
      options,
      false,
      nullptr,
      true_exprt(),
      observations);
    // The first loop has an acyclic prefix. Later loops are proved for
    // arbitrary head states, including all exits from preceding loops.
    if(results.empty())
      apply_loop_facts(
        result,
        function,
        body,
        region.bounds.head,
        region.bounds.latch,
        ns,
        solver,
        options);
    results.push_back(std::move(result));
  }
  return results;
}
