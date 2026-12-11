// Optional facts used by the termination analysis.
#ifndef CPROVER_AFFLUENT_TERMINATION_LOOP_FACTS_H
#define CPROVER_AFFLUENT_TERMINATION_LOOP_FACTS_H

#include <goto-programs/goto_program.h>

#include "loop_model.h"

class affluence_obligationst;
class namespacet;

/// Use the prefix to check first arrival and initiate loop-head invariants.
/// Retain the entry model for ranking refinement when enabled.
void apply_loop_facts(
  single_loop_modelt &,
  const irep_idt &function,
  const goto_programt &,
  goto_programt::const_targett head,
  goto_programt::const_targett latch,
  const namespacet &,
  const affluence_obligationst &,
  fact_optionst);

/// Transfer successful loop guards to other cutpoints by checked induction.
void apply_cutpoint_facts(
  single_loop_modelt &,
  const std::vector<std::pair<unsigned, exprt>> &guards,
  unsigned entry,
  const affluence_obligationst &,
  bool inner_entries);

/// Check initiation on all modeled arrivals and inductiveness over back edges.
void apply_inner_entry_facts(
  single_loop_modelt &,
  const std::vector<iteration_patht> &arrivals,
  const exprt &enclosing_fact,
  const affluence_obligationst &);

/// Prove each proposed comparison on every path to one inner-loop exit.
std::vector<binary_relation_exprt> verified_inner_exit_inequalities(
  const single_loop_modelt &,
  const std::vector<iteration_patht> &exits,
  const std::set<binary_relation_exprt> &candidates,
  const affluence_obligationst &);

/// Verify a zero value on every modeled path to a given inner-loop exit.
std::vector<symbol_exprt> verified_inner_exit_zeroes(
  const single_loop_modelt &,
  const std::vector<iteration_patht> &exits,
  const affluence_obligationst &);

/// Restrict transitions and arithmetic failures to a verified head invariant.
void restrict_to_loop_head_fact(single_loop_modelt &, const exprt &);

/// Remove unreachable modeled states by proving additional head invariants.
/// Returns the conjunction of added facts, or true when none were proved.
exprt refine_ranking_invariant(
  single_loop_modelt &,
  const affluence_obligationst &);

/// Check a synthesized predicate on entry and every modeled back edge.
bool apply_ranking_invariant(
  single_loop_modelt &,
  const exprt &,
  const affluence_obligationst &);

#endif
