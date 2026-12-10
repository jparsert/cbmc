// Author: OpenAI Codex
/// \file
/// Guarded transitions for one loop iteration.

#ifndef CPROVER_AFFLUENT_TERMINATION_LOOP_MODEL_H
#define CPROVER_AFFLUENT_TERMINATION_LOOP_MODEL_H

#include <util/replace_symbol.h>
#include <util/std_expr.h>

#include <map>
#include <optional>
#include <stdexcept>
#include <vector>

class goto_modelt;
class affluence_obligationst;

struct fact_optionst
{
  bool intervals = false;
  bool first_entry = false;
  bool relational = false;
  bool overflow_induction = false;
  bool inner_entries = true;
  bool ranking_refinement = true;
  bool supporting_invariants = true;
  bool inner_exit_inequalities = true;
};

/// The analysis cannot establish a verdict for this input.
class affluence_inconclusivet : public std::runtime_error
{
public:
  using std::runtime_error::runtime_error;
};

struct iteration_patht
{
  // Both the guard and all right-hand sides refer to the loop-entry state.
  exprt guard = true_exprt();
  replace_symbolt updates;
  // Bounds on the current value of a variable. Each right-hand side is
  // frozen in the enclosing path's incoming state when the summary is used.
  using boundst = std::vector<std::pair<irep_idt, exprt>>;
  std::map<irep_idt, boundst> exit_bounds;
  // Source and destination in a model with explicit control locations.
  std::optional<std::pair<unsigned, unsigned>> cutpoint_edge;
};

struct single_loop_modelt
{
  std::vector<symbol_exprt> variables;
  std::optional<symbol_exprt> control_location;
  std::vector<iteration_patht> paths;
  exprt::operandst overflow_cases;
  exprt::operandst zero_divisor_cases;
  exprt::operandst undefined_shift_cases;
  exprt interval_fact = true_exprt();
  exprt relational_fact = true_exprt();
  // Verified summary facts keyed by the destination GOTO location.
  std::vector<std::pair<unsigned, exprt>> exit_inequalities;
  exprt inner_entry_fact = true_exprt();
  exprt supporting_fact = true_exprt();
  std::optional<exprt> ranking_entry_states;
  bool overflow_proved_by_induction = false;
  std::string reachable_overflow_location;
  bool repeated_head_state = false;
  bool no_first_backedge = false;
  bool has_loop = false;
};

enum class nested_loop_strategyt
{
  off,
  compositional,
  cutpoints
};

/// Extract obligations for the selected function. Compositional models are
/// returned inside out, and all must be proved before accepting the function.
std::vector<single_loop_modelt> extract_affluence_loops(
  const goto_modelt &,
  const irep_idt &function,
  const affluence_obligationst &,
  fact_optionst options = {},
  bool sequential = true,
  nested_loop_strategyt nested = nested_loop_strategyt::compositional);

#endif
