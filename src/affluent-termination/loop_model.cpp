// Author: OpenAI Codex
/// \file
/// Extract loop-head transitions from a C GOTO program.

#include "loop_model.h"

#include <util/expr_util.h>
#include <util/find_symbols.h>
#include <util/namespace.h>
#include <util/symbol.h>

#include <goto-programs/goto_model.h>

#include "loop_facts.h"

#include <map>
#include <set>

namespace
{
using pct = goto_programt::const_targett;

struct loop_boundst
{
  pct head;
  pct latch; // Last instruction with a back edge to head.
};

/// Each cycle must include a backward edge. Group these by target and
/// accept only disjoint regions with no forward entry into their interiors.
std::vector<loop_boundst> find_loops(const goto_programt &body, bool sequential)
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

  std::vector<loop_boundst> loops;
  for(const auto &entry : by_head)
  {
    const auto &loop = entry.second;
    if(
      !loops.empty() &&
      loops.back().latch->location_number >= loop.head->location_number)
      throw affluence_inconclusivet("nested or overlapping loops");
    loops.push_back(loop);
  }
  for(const auto &instruction : body.instructions)
    if(instruction.is_goto() && !instruction.condition().is_false())
    {
      const auto target = instruction.get_target()->location_number;
      const auto loop = by_head.upper_bound(target);
      if(loop == by_head.begin())
        continue;
      const auto &bounds = std::prev(loop)->second;
      const auto first = bounds.head->location_number;
      const auto last = bounds.latch->location_number;
      if(
        first < target && target <= last &&
        (instruction.location_number < first ||
         instruction.location_number > last))
        throw affluence_inconclusivet("jump into loop interior");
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
    ID_constant, ID_typecast, ID_plus,   ID_minus,    ID_unary_minus, ID_mult,
    ID_div,      ID_mod,      ID_equal,  ID_notequal, ID_lt,          ID_le,
    ID_gt,       ID_ge,       ID_not,    ID_and,      ID_or,          ID_if,
    ID_bitand,   ID_bitor,    ID_bitxor, ID_bitnot};
  if(operators.count(expr.id()) == 0)
    throw affluence_inconclusivet(
      "unsupported loop expression: " + id2string(expr.id()));
  for(const auto &operand : expr.operands())
    collect_variables(operand, ns, variables);
}

variable_mapt loop_variables(const loop_boundst &loop, const namespacet &ns)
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

void enumerate_paths(const loop_boundst &loop, single_loop_modelt &model)
{
  std::vector<work_itemt> pending{{loop.head, {}}};

  // A budget exhaustion invalidates the entire extraction. Dropping an edge
  // at this point could incorrectly prove termination of the remaining paths.
  auto follow = [&](pct next, iteration_patht path, const exprt &guard)
  {
    if(guard.is_false())
      return;
    if(!guard.is_true())
      path.guard = conjunction(std::move(path.guard), guard);
    if(next == loop.head)
    {
      if(model.paths.size() == 16)
        throw affluence_inconclusivet("more than 16 loop paths");
      model.paths.push_back(std::move(path));
    }
    else if(next->location_number <= loop.latch->location_number)
      pending.push_back({next, std::move(path)});
    // Past the last latch, all edges are forward; this iteration has exited.
  };

  std::set<symbol_exprt> head_symbols(
    model.variables.begin(), model.variables.end());
  auto check_head_expression = [&](const exprt &value)
  {
    for(const auto &symbol : find_symbols(value))
      if(!head_symbols.count(symbol))
        throw affluence_inconclusivet(
          "uninitialized or unprojected loop local");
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
        path.updates.erase(
          pc->is_decl() ? pc->decl_symbol().identifier()
                        : pc->dead_symbol().identifier());
      if(pc->is_assign())
      {
        const exprt value = evaluate(pc->assign_rhs(), path);
        check_head_expression(value);
        path.updates.set(to_symbol_expr(pc->assign_lhs()), value);
      }
      // Capture arithmetic failures before a later guard or break can hide
      // them. Ordinary assertions never serve as loop invariants.
      if(pc->is_assert())
      {
        const auto &property = pc->source_location().get_property_class();
        if(property == "overflow" || property == "division-by-zero")
        {
          auto failure = and_exprt(
            path.guard, boolean_negate(evaluate(pc->condition(), path)));
          check_head_expression(failure);
          if(has_subexpr(failure, ID_side_effect))
            throw affluence_inconclusivet(
              property == "overflow" ? "nondeterministic overflow check"
                                     : "nondeterministic zero-divisor check");
          auto &failures = property == "overflow" ? model.overflow_cases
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
} // namespace

std::vector<single_loop_modelt> extract_affluence_loops(
  const goto_modelt &model,
  const irep_idt &function,
  const affluence_obligationst &solver,
  fact_optionst options,
  bool sequential)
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
  for(const auto &loop : find_loops(body, sequential))
  {
    single_loop_modelt result;
    result.has_loop = true;
    for(const auto &entry : loop_variables(loop, ns))
      result.variables.push_back(entry.second);
    enumerate_paths(loop, result);
    // The first loop has an acyclic prefix. Later loops are proved for
    // arbitrary head states, including all exits from preceding loops.
    if(results.empty())
      apply_loop_facts(
        result, function, body, loop.head, loop.latch, ns, solver, options);
    results.push_back(std::move(result));
  }
  return results;
}
