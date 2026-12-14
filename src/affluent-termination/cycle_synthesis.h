#ifndef CPROVER_AFFLUENT_TERMINATION_CYCLE_SYNTHESIS_H
#define CPROVER_AFFLUENT_TERMINATION_CYCLE_SYNTHESIS_H

#include "affluence.h"

struct precedence_cyclest
{
  using edget = std::pair<std::size_t, std::size_t>;
  std::vector<std::vector<std::size_t>> components;
  std::vector<edget> repair_order;
};

/// Partition the fixed family and prioritize edges shared by sampled cycles.
precedence_cyclest analyze_precedence(
  std::size_t size,
  const std::vector<precedence_cyclest::edget> &edges);

/// Replace each cyclic component by its exact union with a verified local rank.
std::optional<std::vector<ranked_loop_relationt>> rank_components(
  const std::vector<ranked_loop_relationt> &family,
  const precedence_cyclest &cycles,
  const single_loop_modelt &loop,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  bool lexicographic);

#endif
