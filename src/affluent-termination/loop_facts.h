// Optional facts used by the termination analysis.
#ifndef CPROVER_AFFLUENT_TERMINATION_LOOP_FACTS_H
#define CPROVER_AFFLUENT_TERMINATION_LOOP_FACTS_H

#include <goto-programs/goto_program.h>

#include "loop_model.h"

class affluence_obligationst;
class namespacet;

/// The shared prefix model is used for initiation checks. Only interval
/// invariants may restrict subsequent iterations.
void apply_loop_facts(
  single_loop_modelt &,
  const irep_idt &function,
  const goto_programt &,
  goto_programt::const_targett head,
  goto_programt::const_targett latch,
  const namespacet &,
  const affluence_obligationst &,
  fact_optionst);

#endif
