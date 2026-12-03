#ifndef CPROVER_AFFLUENT_TERMINATION_LEAN_CERTIFICATE_H
#define CPROVER_AFFLUENT_TERMINATION_LEAN_CERTIFICATE_H

#include "affluence.h"

#include <string>

/// Render a Lean proof for the analyzed transition model and its certificate.
std::string lean_certificate(
  const std::vector<single_loop_modelt> &loops,
  const std::vector<affluence_certificatet> &proofs);

#endif
