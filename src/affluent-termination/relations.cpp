// Author: OpenAI Codex
/// \file
/// Build relation formulas and discharge bit-vector obligations.

#include "relations.h"

#include <util/expr_util.h>
#include <util/find_symbols.h>
#include <util/simplify_expr.h>

#include <solvers/flattening/bv_pointers.h>
#include <solvers/sat/satcheck.h>

bool affluence_obligationst::unsatisfiable(const exprt &formula, modelt *model)
  const
{
  ++sat_queries;
  satcheckt sat(messages);
  bv_pointerst bv(ns, sat, messages);
  bv.set_to_true(formula);
  const auto result = bv();
  if(result == decision_proceduret::resultt::D_ERROR)
    throw affluence_inconclusivet("decision procedure returned an error");
  if(model && result == decision_proceduret::resultt::D_SATISFIABLE)
    for(const auto &symbol : find_symbols(formula))
    {
      auto value = bv.get(symbol);
      if(value.is_constant() || value.is_true() || value.is_false())
        model->emplace_back(symbol, std::move(value));
    }
  return result == decision_proceduret::resultt::D_UNSATISFIABLE;
}

exprt affluence_obligationst::simplify(exprt formula) const
{
  return simplify_expr(std::move(formula), ns);
}

loop_relation_spacet::loop_relation_spacet(
  const std::vector<symbol_exprt> &variables)
  : before(variables)
{
  for(const auto &x : before)
  {
    const auto &name = id2string(x.identifier());
    // '#' cannot occur in a C identifier. Keep every variable's machine type.
    symbol_exprt y(name + "#next", x.type()), z(name + "#last", x.type());
    after.push_back(y);
    shift_both.insert(x, y);
    shift_both.insert(y, z);
    shift_after.insert(y, z);
  }
}

exprt loop_relation_spacet::strict_progress(scalar_rankt rank) const
{
  // A strict chain in either order on a fixed-width integer is finite.
  return binary_relation_exprt(
    after[rank.variable],
    rank.increasing ? ID_gt : ID_lt,
    before[rank.variable]);
}

exprt loop_relation_spacet::step(
  const iteration_patht &path,
  std::optional<scalar_rankt> widening,
  bool bound_progress) const
{
  exprt::operandst terms{path.guard};
  for(std::size_t i = 0; i < before.size(); ++i)
  {
    const auto bounds = path.exit_bounds.find(before[i].identifier());
    if(bounds != path.exit_bounds.end())
      for(const auto &bound : bounds->second)
        terms.emplace_back(
          binary_relation_exprt(after[i], bound.first, bound.second));
    exprt value = before[i];
    path.updates(value); // An unassigned variable keeps its incoming value.
    // Project fresh choices out by allowing every value of a dependent
    // post-state variable. The resulting relation is quantifier-free even
    // when negated in a composition query.
    const bool arbitrary = has_subexpr(value, ID_side_effect);
    if(widening && widening->variable == i)
    {
      // Allow an intermediate amount of progress toward the exact result,
      // preserving the guard and every other variable's update.
      terms.push_back(strict_progress(*widening));
      if(bound_progress && !arbitrary)
        terms.emplace_back(binary_relation_exprt(
          after[i], widening->increasing ? ID_le : ID_ge, std::move(value)));
    }
    else if(!arbitrary)
      terms.push_back(equal_exprt(after[i], std::move(value)));
  }
  return conjunction(terms);
}

exprt loop_relation_spacet::exact_step(const iteration_patht &path) const
{
  return step(path, {});
}

exprt loop_relation_spacet::widened_step(
  const iteration_patht &path,
  scalar_rankt rank) const
{
  return step(path, rank);
}

// Keep the guard and other updates, allowing any strict progress in the rank.
exprt loop_relation_spacet::generalized_step(
  const iteration_patht &path,
  scalar_rankt rank) const
{
  return step(path, rank, false);
}

std::optional<exprt> loop_relation_spacet::shortcut(
  const affluence_obligationst::modelt &model) const
{
  exprt::operandst equalities;
  auto constrain = [&](const symbol_exprt &variable, const exprt &state_symbol)
  {
    for(const auto &entry : model)
      if(entry.first == state_symbol)
      {
        if(variable.type().id() == ID_bool)
          equalities.push_back(
            entry.second.is_true() ? exprt(variable)
                                   : exprt(not_exprt(variable)));
        else
          equalities.push_back(equal_exprt(variable, entry.second));
        return true;
      }
    return false;
  };
  for(std::size_t i = 0; i < before.size(); ++i)
    if(
      !constrain(before[i], before[i]) ||
      !constrain(after[i], post_value(after[i])))
      return {};
  return conjunction(equalities);
}

exprt loop_relation_spacet::on_middle_and_last(exprt expr) const
{
  shift_both(expr);
  return expr;
}

exprt loop_relation_spacet::on_first_and_last(exprt expr) const
{
  shift_after(expr);
  return expr;
}
