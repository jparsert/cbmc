// Author: OpenAI Codex
/// \file Construct and verify ranks independently of composition checks.

#ifndef CPROVER_AFFLUENT_TERMINATION_RANKING_SYNTHESIS_H
#define CPROVER_AFFLUENT_TERMINATION_RANKING_SYNTHESIS_H

#include "relations.h"

#include <chrono>
#include <functional>

using rank_deadlinet = std::chrono::steady_clock::time_point;

/// Visit each new term at a depth before constructing the next layer.
/// A visitor returning true stops the search. Return false on exhaustion
/// or when the deadline is reached.
bool enumerate_rank_terms(
  const single_loop_modelt &,
  const loop_relation_spacet &,
  const affluence_obligationst &,
  rank_deadlinet,
  const std::function<bool(const exprt &)> &visit,
  const std::function<bool()> &finish_layer);

std::optional<scalar_rankt> find_scalar_rank(
  const std::vector<symbol_exprt> &,
  const exprt &steps,
  const loop_relation_spacet &,
  const affluence_obligationst &);

/// Bounded, program-derived rank expressions and source-state predicates.
class path_ranking_synthesist
{
public:
  path_ranking_synthesist(
    const single_loop_modelt &,
    const loop_relation_spacet &,
    const affluence_obligationst &,
    bool lexicographic);

  /// Return a strict, well-founded order that covers every given transition.
  std::optional<exprt> find_progress(const exprt &steps) const;
  const std::vector<exprt> &split_predicates() const
  {
    return predicates;
  }

private:
  const single_loop_modelt &loop;
  const loop_relation_spacet &space;
  const affluence_obligationst &solver;
  bool lexicographic;
  mutable std::size_t rank_queries_left = 192;
  std::vector<exprt> terms, predicates;
};

#endif
