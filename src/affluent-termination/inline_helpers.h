// Validate direct calls before expanding them into the selected function.
#ifndef CPROVER_AFFLUENT_TERMINATION_INLINE_HELPERS_H
#define CPROVER_AFFLUENT_TERMINATION_INLINE_HELPERS_H

#include <util/irep.h>

class goto_modelt;
class message_handlert;

void inline_affluence_helpers(
  goto_modelt &,
  const irep_idt &function,
  message_handlert &);

#endif
