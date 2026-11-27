#include "loop_facts.h"

#include <util/expr_util.h>
#include <util/namespace.h>
#include <util/symbol.h>

#include <analyses/ai.h>
#include <analyses/interval_domain.h>

#include "relations.h"

namespace
{
using pct = goto_programt::const_targett;

struct prefix_statet
{
  pct pc;
  iteration_patht path;
};

// Prefix support is deliberately scalar. Unknown reads are unconstrained;
// an indirect write may alias any local, so abandon the entire prefix model.
class prefix_evaluatort
{
public:
  explicit prefix_evaluatort(const namespacet &ns) : ns(ns)
  {
  }

  exprt fresh(const typet &type)
  {
    return symbol_exprt("#affluence_prefix" + std::to_string(serial++), type);
  }

  bool introduced_unknowns() const
  {
    return serial != 0;
  }

  exprt read(exprt value, iteration_patht &path)
  {
    if(value.id() == ID_constant)
      return value;
    if(value.id() == ID_symbol)
    {
      const auto &symbol = ns.lookup(to_symbol_expr(value));
      if(
        symbol.is_volatile || symbol.type.get_bool(ID_C_volatile) ||
        symbol.is_static_lifetime)
        return fresh(value.type());
      if(!path.updates.replaces_symbol(symbol.name))
        path.updates.set(to_symbol_expr(value), fresh(value.type()));
      path.updates(value);
      return value;
    }
    static const std::set<irep_idt> operations = {
      ID_typecast,
      ID_plus,
      ID_minus,
      ID_unary_minus,
      ID_mult,
      ID_equal,
      ID_notequal,
      ID_lt,
      ID_le,
      ID_gt,
      ID_ge,
      ID_not,
      ID_and,
      ID_or,
      ID_if,
      ID_bitand,
      ID_bitor,
      ID_bitxor,
      ID_bitnot,
      ID_overflow_plus,
      ID_overflow_minus,
      ID_overflow_mult,
      ID_overflow_unary_minus};
    if(!operations.count(value.id()))
      return fresh(value.type());
    for(auto &operand : value.operands())
      operand = read(operand, path);
    return value;
  }

private:
  const namespacet &ns;
  std::size_t serial = 0;
};

/// Overapproximate all first visits to the head. On exhaustion or an edge
/// entering the middle of the loop, discard all partial information.
std::optional<exprt> first_head_states(
  const goto_programt &body,
  pct head,
  pct latch,
  const std::vector<symbol_exprt> &variables,
  const namespacet &ns)
{
  prefix_evaluatort eval(ns);
  std::vector<prefix_statet> pending{{body.instructions.begin(), {}}};
  exprt::operandst arrivals;
  std::size_t visits = 0;
  while(!pending.empty())
  {
    if(++visits > 512 || arrivals.size() > 32)
      return {};
    auto [pc, path] = std::move(pending.back());
    pending.pop_back();
    if(pc == head)
    {
      exprt::operandst facts{path.guard};
      for(const auto &v : variables)
        if(path.updates.replaces_symbol(v.identifier()))
          facts.push_back(equal_exprt(v, eval.read(v, path)));
      arrivals.push_back(conjunction(facts));
      continue;
    }
    if(pc->location_number > head->location_number)
    {
      if(pc->location_number <= latch->location_number)
        return {};
      continue;
    }
    if(pc->is_goto())
    {
      const auto guard = eval.read(pc->condition(), path);
      if(!guard.is_false())
      {
        auto taken = path;
        taken.guard = conjunction(path.guard, guard);
        pending.push_back({pc->get_target(), std::move(taken)});
      }
      if(guard.is_true())
        continue;
      path.guard = conjunction(path.guard, boolean_negate(guard));
    }
    else if(pc->is_assign())
    {
      if(pc->assign_lhs().id() != ID_symbol)
        return {};
      auto rhs = eval.read(pc->assign_rhs(), path);
      path.updates.set(to_symbol_expr(pc->assign_lhs()), rhs);
    }
    else if(pc->is_decl() || pc->is_dead())
      path.updates.erase(
        pc->is_decl() ? pc->decl_symbol().identifier()
                      : pc->dead_symbol().identifier());
    else if(pc->is_assume())
      path.guard = conjunction(path.guard, eval.read(pc->condition(), path));
    pending.push_back({std::next(pc), std::move(path)});
  }
  return disjunction(arrivals);
}

/// Interval provider. Use a separate GOTO body because the interval pass
/// expects return values lowered. Setting the return slot has no effect on
/// local loop variables or control flow in this call-free analysis.
exprt interval_candidate(
  const irep_idt &function,
  const goto_programt &body,
  pct head,
  const std::vector<symbol_exprt> &variables,
  const namespacet &ns)
{
  goto_programt copy;
  copy.copy_from(body);
  auto copied_head = copy.instructions.begin();
  std::advance(copied_head, std::distance(body.instructions.begin(), head));
  for(auto &instruction : copy.instructions)
    if(instruction.is_set_return_value())
      instruction.turn_into_skip();
  ait<interval_domaint> ai;
  ai(function, copy, ns);
  exprt::operandst facts;
  for(const auto &v : variables)
  {
    auto bound = ai[copied_head].make_expression(v);
    if(!bound.is_true())
      facts.push_back(std::move(bound));
  }
  return conjunction(facts);
}

bool apply_invariant(
  single_loop_modelt &loop,
  const exprt &entry,
  const exprt &candidate,
  const affluence_obligationst &solver)
{
  if(
    candidate.is_true() ||
    !solver.unsatisfiable(and_exprt(entry, not_exprt(candidate))))
    return false;
  // Recheck inductiveness with the exact machine-width updates before
  // trusting any bound, including bounds inferred through narrowing casts.
  exprt::operandst violations;
  const loop_relation_spacet space(loop.variables);
  const auto violates_next = not_exprt(space.post_value(candidate));
  for(const auto &p : loop.paths)
    violations.push_back(
      and_exprt(candidate, space.exact_step(p), violates_next));
  if(!solver.unsatisfiable(disjunction(violations)))
    return false;
  for(auto &p : loop.paths)
    p.guard = conjunction(candidate, p.guard);
  for(auto *cases : {&loop.overflow_cases, &loop.zero_divisor_cases})
    for(auto &failure : *cases)
      failure = conjunction(candidate, failure);
  return true;
}

/// Discover scalar relationships that hold on entry and survive each step.
void collect_relational_facts(
  single_loop_modelt &loop,
  const exprt &entry,
  const affluence_obligationst &solver)
{
  const auto &vars = loop.variables;
  if(vars.size() > 8)
    return;
  for(std::size_t i = 0; i < vars.size(); ++i)
    for(std::size_t j = i + 1; j < vars.size(); ++j)
    {
      const auto &x = vars[i], &y = vars[j];
      if(
        x.type() != y.type() ||
        (x.type().id() != ID_signedbv && x.type().id() != ID_unsignedbv))
        continue;
      for(const auto &op : {ID_equal, ID_lt, ID_gt, ID_le, ID_ge})
      {
        const binary_relation_exprt fact(x, op, y);
        if(apply_invariant(loop, entry, fact, solver))
        {
          loop.relational_fact = conjunction(loop.relational_fact, fact);
          if(op == ID_equal)
            break;
        }
      }
    }
}

/// Check two base iterations and one induction step over the loop model.
/// Safety includes exit paths. The ranking search still checks all modeled
/// back edges, so this proof does not need to export a new transition model.
bool prove_overflow_freedom(
  const single_loop_modelt &loop,
  const exprt &entry,
  const affluence_obligationst &solver)
{
  const auto bad = disjunction(loop.overflow_cases);
  const loop_relation_spacet space(loop.variables);
  exprt::operandst transitions;
  for(const auto &path : loop.paths)
    transitions.push_back(space.exact_step(path));
  const auto step = disjunction(transitions);
  const auto next_bad = space.post_value(bad);

  if(
    !solver.unsatisfiable(and_exprt(entry, bad)) ||
    !solver.unsatisfiable(and_exprt(entry, step, next_bad)))
    return false;

  return solver.unsatisfiable(conjunction(
    {not_exprt(bad),
     step,
     not_exprt(next_bad),
     space.on_middle_and_last(step),
     space.post_value(next_bad)}));
}

/// Confirm overflow on a bounded replay from function entry. A replay stops
/// at any unknown input, unsupported effect, or failed preceding assertion.
std::string replay_overflow(
  const goto_programt &body,
  pct head,
  pct latch,
  const namespacet &ns,
  const affluence_obligationst &solver)
{
  prefix_evaluatort eval(ns);
  iteration_patht path;
  auto pc = body.instructions.begin();
  auto read_constant = [&](const exprt &expr) -> std::optional<exprt>
  {
    auto value = solver.simplify(eval.read(expr, path));
    if(
      eval.introduced_unknowns() ||
      !(value.is_constant() || value.is_true() || value.is_false()))
      return {};
    return value;
  };

  for(std::size_t visits = 0; visits < 128 && pc != body.instructions.end();
      ++visits)
  {
    if(pc->is_goto() || pc->is_assume() || pc->is_assert())
    {
      const auto condition = read_constant(pc->condition());
      if(!condition || !(condition->is_true() || condition->is_false()))
        return {};
      if(pc->is_goto() && condition->is_true())
      {
        pc = pc->get_target();
        continue;
      }
      if(!pc->is_goto() && condition->is_false())
      {
        if(
          pc->is_assert() &&
          pc->source_location().get_property_class() == "overflow" &&
          head->location_number <= pc->location_number &&
          pc->location_number <= latch->location_number)
          return pc->source_location().as_string();
        return {};
      }
    }
    else if(pc->is_assign())
    {
      const auto &lhs = pc->assign_lhs();
      if(
        lhs.id() != ID_symbol ||
        (lhs.type().id() != ID_signedbv && lhs.type().id() != ID_unsignedbv &&
         lhs.type().id() != ID_bool && lhs.type().id() != ID_c_bool))
        return {};
      const auto &symbol = ns.lookup(to_symbol_expr(lhs));
      if(
        symbol.is_static_lifetime || symbol.is_volatile ||
        symbol.type.get_bool(ID_C_volatile))
        return {};
      const auto rhs = read_constant(pc->assign_rhs());
      if(!rhs)
        return {};
      path.updates.set(to_symbol_expr(lhs), *rhs);
    }
    else if(pc->is_decl() || pc->is_dead())
      path.updates.erase(
        pc->is_decl() ? pc->decl_symbol().identifier()
                      : pc->dead_symbol().identifier());
    else if(!pc->is_skip() && !pc->is_location())
      return {};
    ++pc;
  }
  return {};
}

/// First-entry provider. A successful check rules out every first back edge
/// and every overflow in that iteration. Never reuse entry as an invariant.
void check_first_entry(
  single_loop_modelt &loop,
  const exprt &entry,
  const affluence_obligationst &solver)
{
  exprt::operandst possible = loop.overflow_cases;
  possible.insert(
    possible.end(),
    loop.zero_divisor_cases.begin(),
    loop.zero_divisor_cases.end());
  for(const auto &p : loop.paths)
    possible.push_back(p.guard);
  if(solver.unsatisfiable(and_exprt(entry, disjunction(possible))))
  {
    loop.no_first_backedge = true;
    loop.paths.clear();
    loop.overflow_cases.clear();
    loop.zero_divisor_cases.clear();
  }
}
} // namespace

void apply_loop_facts(
  single_loop_modelt &loop,
  const irep_idt &function,
  const goto_programt &body,
  pct head,
  pct latch,
  const namespacet &ns,
  const affluence_obligationst &solver,
  fact_optionst options)
{
  if(
    !options.intervals && !options.first_entry && !options.relational &&
    !options.overflow_induction)
    return;
  auto entry = first_head_states(body, head, latch, loop.variables, ns);
  if(!entry)
    return;
  if(options.intervals)
  {
    const auto candidate =
      interval_candidate(function, body, head, loop.variables, ns);
    if(apply_invariant(loop, *entry, candidate, solver))
      loop.interval_fact = candidate;
  }
  if(options.first_entry && !entry->is_true())
    check_first_entry(loop, *entry, solver);

  // Spend extra queries only when the current model admits overflow.
  if(
    (options.relational || options.overflow_induction) &&
    !loop.overflow_cases.empty() &&
    !solver.unsatisfiable(disjunction(loop.overflow_cases)))
  {
    if(options.relational)
      collect_relational_facts(loop, *entry, solver);
    if(
      options.overflow_induction &&
      !solver.unsatisfiable(disjunction(loop.overflow_cases)) &&
      prove_overflow_freedom(loop, *entry, solver))
    {
      loop.overflow_cases.clear();
      loop.overflow_proved_by_induction = true;
    }
    if(!solver.unsatisfiable(disjunction(loop.overflow_cases)))
      loop.reachable_overflow_location =
        replay_overflow(body, head, latch, ns, solver);
  }
}
