// Author: OpenAI Codex
/// \file
/// Guarded transitions for one loop iteration.

#ifndef CPROVER_AFFLUENT_TERMINATION_LOOP_MODEL_H
#define CPROVER_AFFLUENT_TERMINATION_LOOP_MODEL_H

#include <util/replace_symbol.h>
#include <util/std_expr.h>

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
};

struct single_loop_modelt
{
  std::vector<symbol_exprt> variables;
  std::vector<iteration_patht> paths;
  exprt::operandst overflow_cases;
  exprt::operandst zero_divisor_cases;
  exprt interval_fact = true_exprt();
  exprt relational_fact = true_exprt();
  bool overflow_proved_by_induction = false;
  std::string reachable_overflow_location;
  bool no_first_backedge = false;
  bool has_loop = false;
};

/// Extract one transition system per disjoint loop in the selected function.
/// An acyclic function yields no loop models.
std::vector<single_loop_modelt> extract_affluence_loops(
  const goto_modelt &,
  const irep_idt &function,
  const affluence_obligationst &,
  fact_optionst options = {},
  bool sequential = true);

#endif
