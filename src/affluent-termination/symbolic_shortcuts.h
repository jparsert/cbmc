#ifndef CPROVER_AFFLUENT_TERMINATION_SYMBOLIC_SHORTCUTS_H
#define CPROVER_AFFLUENT_TERMINATION_SYMBOLIC_SHORTCUTS_H

#include "affluence.h"

/// Derive guarded two-step endpoint relations containing the failed shortcut.
std::vector<ranked_loop_relationt> symbolic_shortcuts(
  const single_loop_modelt &loop,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  const std::vector<ranked_loop_relationt> &family,
  const affluence_obligationst::modelt &witness,
  std::size_t limit);

#endif
