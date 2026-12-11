#include "loop_facts.h"

#include <util/arith_tools.h>
#include <util/expr_iterator.h>
#include <util/expr_util.h>
#include <util/find_symbols.h>
#include <util/namespace.h>
#include <util/symbol.h>

#include <analyses/ai.h>
#include <analyses/interval_domain.h>

#include "relations.h"

#include <algorithm>
#include <map>
#include <set>

namespace
{
using pct = goto_programt::const_targett;

void collect_supporting_invariants(
  single_loop_modelt &loop,
  const exprt &entry,
  const affluence_obligationst &solver);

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
  restrict_to_loop_head_fact(loop, candidate);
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

/// The overflow checks have already been translated to loop-head expressions
/// by substituting the assignments before each check.
void collect_overflow_facts(
  single_loop_modelt &loop,
  const exprt::operandst &failures,
  const exprt &entry,
  const affluence_obligationst &solver)
{
  std::set<exprt> tried;
  for(std::size_t i = 0; i < failures.size() && tried.size() < 16; ++i)
  {
    if(solver.unsatisfiable(loop.overflow_cases[i]))
      continue;
    const auto &failure = failures[i];
    // Try the operation's safety condition first, then its guarded form.
    // The guarded form allows unsafe operands when the operation is skipped.
    const auto &operation = to_and_expr(failure).op1();
    for(const auto *bad : {&operation, &failure})
    {
      auto safe = solver.simplify(not_exprt(*bad));
      if(tried.insert(safe).second && apply_invariant(loop, entry, safe, solver))
        loop.relational_fact = conjunction(loop.relational_fact, safe);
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

/// Replay deterministic scalar instructions from function entry. Stop at
/// unknown input, unsupported effects, or a failed assertion.
std::string replay_from_entry(
  const goto_programt &body,
  pct head,
  pct latch,
  const namespacet &ns,
  const affluence_obligationst &solver,
  bool &repeated_head_state)
{
  prefix_evaluatort eval(ns);
  iteration_patht path;
  std::vector<replace_symbolt::expr_mapt> head_states;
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
    if(pc == head)
    {
      // Compare every tracked local, including locals absent from the model.
      const auto &state = path.updates.get_expr_map();
      if(
        std::find(head_states.begin(), head_states.end(), state) !=
        head_states.end())
      {
        repeated_head_state = true;
        return {};
      }
      head_states.push_back(state);
    }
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
  possible.insert(
    possible.end(),
    loop.undefined_shift_cases.begin(),
    loop.undefined_shift_cases.end());
  for(const auto &p : loop.paths)
    possible.push_back(p.guard);
  if(solver.unsatisfiable(and_exprt(entry, disjunction(possible))))
  {
    loop.no_first_backedge = true;
    loop.paths.clear();
    loop.overflow_cases.clear();
    loop.zero_divisor_cases.clear();
    loop.undefined_shift_cases.clear();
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
    !options.overflow_induction && !options.ranking_refinement &&
    !options.supporting_invariants)
    return;
  auto entry = first_head_states(body, head, latch, loop.variables, ns);
  if(!entry)
    return;
  // Save the original guard and operation before loop facts wrap the check.
  const auto original_overflow_cases =
    options.relational ? loop.overflow_cases : exprt::operandst{};
  if(options.ranking_refinement && !entry->is_true())
    loop.ranking_entry_states = *entry;
  if(options.intervals)
  {
    const auto candidate =
      interval_candidate(function, body, head, loop.variables, ns);
    if(apply_invariant(loop, *entry, candidate, solver))
      loop.interval_fact = candidate;
  }
  if(options.supporting_invariants && !entry->is_true())
    collect_supporting_invariants(loop, *entry, solver);
  if(options.first_entry && !entry->is_true())
    check_first_entry(loop, *entry, solver);

  // Spend extra queries only when the current model admits overflow.
  if(
    (options.relational || options.overflow_induction) &&
    !loop.overflow_cases.empty() &&
    !solver.unsatisfiable(disjunction(loop.overflow_cases)))
  {
    if(options.relational)
    {
      collect_overflow_facts(loop, original_overflow_cases, *entry, solver);
      if(!solver.unsatisfiable(disjunction(loop.overflow_cases)))
        collect_relational_facts(loop, *entry, solver);
    }
    if(
      options.overflow_induction &&
      !solver.unsatisfiable(disjunction(loop.overflow_cases)) &&
      prove_overflow_freedom(loop, *entry, solver))
    {
      loop.overflow_cases.clear();
      loop.overflow_proved_by_induction = true;
    }
  }
  if(
    options.ranking_refinement ||
    ((options.relational || options.overflow_induction) &&
     !solver.unsatisfiable(disjunction(loop.overflow_cases))))
  {
    const auto overflow = replay_from_entry(
      body, head, latch, ns, solver, loop.repeated_head_state);
    if(!loop.overflow_cases.empty())
      loop.reachable_overflow_location = overflow;
  }
}

namespace
{
bool integer_variable(const symbol_exprt &variable)
{
  return variable.type().id() == ID_signedbv ||
         variable.type().id() == ID_unsignedbv;
}

/// Propose the same integer comparisons at inner heads in both models.
/// Limit program constants to keep large guards from dominating setup.
void propose_inner_comparisons(
  const single_loop_modelt &loop,
  const exprt &arrival,
  std::set<exprt> &proposals)
{
  const auto data_count =
    loop.variables.size() - (loop.control_location ? 1 : 0);
  if(data_count > 8)
    return;

  std::set<exprt> constants;
  const auto collect = [&](const exprt &expr)
  {
    for(auto it = expr.depth_begin();
        it != expr.depth_end() && constants.size() < 8;
        ++it)
      if(
        it->is_constant() &&
        (it->type().id() == ID_signedbv || it->type().id() == ID_unsignedbv))
        constants.insert(*it);
  };
  collect(arrival);
  for(const auto &path : loop.paths)
  {
    collect(path.guard);
    for(std::size_t i = 0; i < data_count; ++i)
    {
      exprt value = loop.variables[i];
      path.updates(value);
      collect(value);
    }
  }

  for(std::size_t i = 0; i < data_count; ++i)
  {
    const auto &x = loop.variables[i];
    if(!integer_variable(x))
      continue;
    const auto compare = [&](const exprt &rhs)
    {
      if(x.type() == rhs.type())
        for(const auto &op :
            {ID_equal, ID_notequal, ID_lt, ID_le, ID_gt, ID_ge})
          proposals.insert(binary_relation_exprt(x, op, rhs));
    };
    compare(from_integer(0, x.type()));
    for(const auto &constant : constants)
      compare(constant);
    for(std::size_t j = i + 1; j < data_count; ++j)
      compare(loop.variables[j]);
  }
}
} // namespace

void apply_cutpoint_facts(
  single_loop_modelt &loop,
  const std::vector<std::pair<unsigned, exprt>> &guards,
  unsigned entry,
  const affluence_obligationst &solver,
  bool inner_entries)
{
  const auto &location = *loop.control_location;
  loop.ranking_entry_states =
    equal_exprt(location, from_integer(entry, location.type()));
  const loop_relation_spacet space(loop.variables);
  // The outer cutpoint is reached first, with arbitrary data satisfying
  // its own guard. Propose no additional facts at that location.
  std::set<exprt> templates;
  for(const auto &guard : guards)
    if(!guard.second.is_true() && templates.size() < 8)
      templates.insert(guard.second);
  if(inner_entries && guards.size() > 1)
    propose_inner_comparisons(loop, true_exprt(), templates);
  if(templates.empty())
    return;

  std::map<unsigned, std::set<exprt>> candidates;
  for(const auto &guard : guards)
    if(guard.first != entry)
    {
      candidates[guard.first] = templates;
      candidates[guard.first].erase(guard.second);
    }

  std::vector<exprt> steps;
  for(const auto &path : loop.paths)
    steps.push_back(space.exact_step(path));

  // Eliminate failed candidates until all remaining facts are mutually
  // inductive. After weakening a source, check its successors again.
  bool changed;
  do
  {
    changed = false;
    for(std::size_t i = 0; i < loop.paths.size(); ++i)
    {
      const auto &edge = *loop.paths[i].cutpoint_edge;
      if(edge.second == entry)
        continue;
      auto &target = candidates.at(edge.second);
      const auto source = candidates.find(edge.first);
      exprt::operandst premise{steps[i]};
      if(source != candidates.end())
        premise.insert(
          premise.end(), source->second.begin(), source->second.end());
      const auto enabled = conjunction(premise);
      for(auto fact = target.begin(); fact != target.end();)
        if(
          solver.unsatisfiable(
            and_exprt(enabled, not_exprt(space.post_value(*fact)))))
          ++fact;
        else
        {
          fact = target.erase(fact);
          changed = true;
        }
    }
  } while(changed);

  exprt::operandst facts;
  for(const auto &point : candidates)
    if(!point.second.empty())
      facts.push_back(implies_exprt(
        equal_exprt(location, from_integer(point.first, location.type())),
        conjunction(
          exprt::operandst(point.second.begin(), point.second.end()))));
  loop.relational_fact = conjunction(facts);
  restrict_to_loop_head_fact(loop, loop.relational_fact);
}

void restrict_to_loop_head_fact(single_loop_modelt &loop, const exprt &fact)
{
  if(fact.is_true())
    return;
  for(auto &path : loop.paths)
    path.guard = conjunction(fact, path.guard);
  for(auto *failures :
      {&loop.overflow_cases,
       &loop.zero_divisor_cases,
       &loop.undefined_shift_cases})
    for(auto &failure : *failures)
      failure = conjunction(fact, failure);
}

namespace
{
void propose_guard_conjuncts(
  const exprt &expr,
  const std::set<symbol_exprt> &variables,
  std::set<exprt> &proposals)
{
  if(expr.id() == ID_and)
  {
    for(const auto &part : expr.operands())
      propose_guard_conjuncts(part, variables, proposals);
    return;
  }
  if(proposals.size() >= 32 || expr.is_true() || expr.is_false())
    return;
  const auto symbols = find_symbols(expr);
  if(
    !symbols.empty() && std::all_of(
                          symbols.begin(),
                          symbols.end(),
                          [&](const auto &v) { return variables.count(v); }))
    proposals.insert(expr);
}

/// Propose bounds and relations at the loop head. The conjunction is first
/// checked on all entry states, then weakened until every remaining fact is
/// preserved by every modeled back edge. Candidates may support each other.
void collect_supporting_invariants(
  single_loop_modelt &loop,
  const exprt &entry,
  const affluence_obligationst &solver)
{
  if(loop.variables.size() > 8)
    return;
  exprt::operandst facts;
  const auto propose = [&](exprt fact)
  {
    if(!solver.unsatisfiable(and_exprt(entry, not_exprt(fact))))
      return;
    if(solver.unsatisfiable(and_exprt(loop.interval_fact, not_exprt(fact))))
      return;
    facts.push_back(std::move(fact));
  };
  for(std::size_t i = 0; i < loop.variables.size(); ++i)
  {
    const auto &x = loop.variables[i];
    if(!integer_variable(x))
      continue;
    const auto zero = from_integer(0, x.type());
    for(const auto &op : {ID_equal, ID_lt, ID_le, ID_gt, ID_ge})
      propose(binary_relation_exprt(x, op, zero));
    for(std::size_t j = i + 1; j < loop.variables.size(); ++j)
      if(x.type() == loop.variables[j].type())
        for(const auto &op : {ID_equal, ID_lt, ID_le, ID_gt, ID_ge})
          propose(binary_relation_exprt(x, op, loop.variables[j]));
  }
  const loop_relation_spacet space(loop.variables);
  exprt::operandst steps;
  for(const auto &path : loop.paths)
    steps.push_back(space.exact_step(path));
  const auto transition = disjunction(steps);
  std::size_t previous;
  do
  {
    previous = facts.size();
    const auto premise = conjunction(conjunction(facts), transition);
    facts.erase(
      std::remove_if(
        facts.begin(),
        facts.end(),
        [&](const exprt &fact)
        {
          return !solver.unsatisfiable(
            and_exprt(premise, not_exprt(space.post_value(fact))));
        }),
      facts.end());
  } while(!facts.empty() && facts.size() != previous);
  loop.supporting_fact = conjunction(facts);
  restrict_to_loop_head_fact(loop, loop.supporting_fact);
}
} // namespace

void apply_inner_entry_facts(
  single_loop_modelt &loop,
  const std::vector<iteration_patht> &arrivals,
  const exprt &enclosing_fact,
  const affluence_obligationst &solver)
{
  if(arrivals.empty() || loop.variables.size() > 8)
    return;
  const loop_relation_spacet space(loop.variables);
  const std::set<symbol_exprt> variables(
    loop.variables.begin(), loop.variables.end());
  std::set<exprt> proposals;
  exprt::operandst entries, steps;
  for(const auto &path : arrivals)
  {
    // The prefix's inputs and the child's arrival values must be distinct,
    // even when they refer to the same C variable.
    entries.push_back(space.exact_step(path));
    propose_guard_conjuncts(solver.simplify(path.guard), variables, proposals);
  }
  propose_guard_conjuncts(enclosing_fact, variables, proposals);
  const auto entry = conjunction(enclosing_fact, disjunction(entries));
  propose_inner_comparisons(loop, entry, proposals);

  // Later refinement checks predicates over head variables. Rename prefix
  // inputs apart before mapping the arrival values back to those variables.
  replace_symbolt rename;
  for(const auto &v : loop.variables)
  {
    rename.insert(
      v, symbol_exprt(id2string(v.identifier()) + "#prefix", v.type()));
    rename.insert(to_symbol_expr(space.post_value(v)), v);
  }
  loop.ranking_entry_states = entry;
  rename(*loop.ranking_entry_states);
  exprt::operandst facts;
  for(const auto &candidate : proposals)
    if(
      !solver.simplify(candidate).is_true() &&
      solver.unsatisfiable(
        and_exprt(entry, not_exprt(space.post_value(candidate)))))
      facts.push_back(candidate);
  if(facts.empty())
    return;

  for(const auto &path : loop.paths)
    steps.push_back(space.exact_step(path));
  const auto backedges = disjunction(steps);
  // Start with all initiated facts and eliminate failures to a fixed point.
  // Facts that need each other can survive when their conjunction is inductive.
  std::size_t previous_size;
  do
  {
    previous_size = facts.size();
    const auto premise = conjunction(conjunction(facts), backedges);
    facts.erase(
      std::remove_if(
        facts.begin(),
        facts.end(),
        [&](const auto &fact)
        {
          return !solver.unsatisfiable(
            and_exprt(premise, not_exprt(space.post_value(fact))));
        }),
      facts.end());
  } while(!facts.empty() && facts.size() != previous_size);

  loop.inner_entry_fact = conjunction(facts);
  restrict_to_loop_head_fact(loop, loop.inner_entry_fact);
}

/// Paths are the complete observations for a single exit target. Its guard
/// may hold on only one predecessor (e.g. a break bypasses the loop test).
static exprt modeled_inner_exit(
  const single_loop_modelt &loop,
  const std::vector<iteration_patht> &exits,
  const loop_relation_spacet &space)
{
  exprt::operandst steps;
  for(const auto &path : exits)
    steps.push_back(space.exact_step(path));
  return conjunction(loop.inner_entry_fact, disjunction(steps));
}

std::vector<binary_relation_exprt> verified_inner_exit_inequalities(
  const single_loop_modelt &loop,
  const std::vector<iteration_patht> &exits,
  const std::set<binary_relation_exprt> &candidates,
  const affluence_obligationst &solver)
{
  const loop_relation_spacet space(loop.variables);
  const auto premise = modeled_inner_exit(loop, exits, space);
  const std::set<symbol_exprt> variables(
    loop.variables.begin(), loop.variables.end());
  std::vector<binary_relation_exprt> result;
  for(const auto &fact : candidates)
    if(
      variables.count(to_symbol_expr(fact.lhs())) &&
      variables.count(to_symbol_expr(fact.rhs())) &&
      solver.unsatisfiable(
        and_exprt(premise, not_exprt(space.post_value(fact)))))
      result.push_back(fact);
  return result;
}

std::vector<symbol_exprt> verified_inner_exit_zeroes(
  const single_loop_modelt &loop,
  const std::vector<iteration_patht> &exits,
  const affluence_obligationst &solver)
{
  if(loop.inner_entry_fact.is_true() || exits.empty())
    return {};
  const loop_relation_spacet space(loop.variables);
  const auto reachable_exit = modeled_inner_exit(loop, exits, space);
  std::vector<symbol_exprt> zeroes;
  for(const auto &variable : loop.variables)
    if(
      integer_variable(variable) &&
      solver.unsatisfiable(and_exprt(
        reachable_exit,
        notequal_exprt(
          space.post_value(variable), from_integer(0, variable.type())))))
      zeroes.push_back(variable);
  return zeroes;
}

exprt refine_ranking_invariant(
  single_loop_modelt &loop,
  const affluence_obligationst &solver)
{
  if(!loop.ranking_entry_states || loop.variables.size() > 8)
    return true_exprt();
  const std::set<symbol_exprt> variables(
    loop.variables.begin(), loop.variables.end());
  std::set<exprt> proposals;
  for(const auto &path : loop.paths)
    propose_guard_conjuncts(solver.simplify(path.guard), variables, proposals);
  for(std::size_t i = 0; i < loop.variables.size(); ++i)
    for(std::size_t j = i + 1; j < loop.variables.size(); ++j)
      if(loop.variables[i].type() == loop.variables[j].type())
        proposals.insert(equal_exprt(loop.variables[i], loop.variables[j]));

  const auto previous =
    and_exprt(loop.interval_fact, loop.relational_fact, loop.inner_entry_fact);
  exprt::operandst facts;
  for(const auto &candidate : proposals)
  {
    // Skip candidates already implied by the verified facts.
    const auto known = and_exprt(previous, conjunction(facts));
    if(solver.unsatisfiable(and_exprt(known, not_exprt(candidate))))
      continue;
    if(apply_invariant(loop, *loop.ranking_entry_states, candidate, solver))
      facts.push_back(candidate);
  }
  return conjunction(facts);
}

bool apply_ranking_invariant(
  single_loop_modelt &loop,
  const exprt &candidate,
  const affluence_obligationst &solver)
{
  return loop.ranking_entry_states &&
         apply_invariant(loop, *loop.ranking_entry_states, candidate, solver);
}
