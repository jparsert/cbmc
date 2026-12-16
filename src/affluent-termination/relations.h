// Author: OpenAI Codex
/// \file
/// Finite-width rankings and relations between loop states.

#ifndef CPROVER_AFFLUENT_TERMINATION_RELATIONS_H
#define CPROVER_AFFLUENT_TERMINATION_RELATIONS_H

#include "loop_model.h"

#include <chrono>
#include <functional>

class loop_relation_spacet;
class message_handlert;
class namespacet;

/// A fresh propositional query for each obligation. Only UNSAT discharges it.
class affluence_obligationst
{
public:
  affluence_obligationst(
    const namespacet &ns,
    message_handlert &messages,
    bool transitive_only = false)
    : transitive_only(transitive_only), ns(ns), messages(messages)
  {
  }

  const bool transitive_only;
  mutable std::size_t sat_queries = 0;
  mutable std::chrono::duration<double> solver_time{};
  mutable std::size_t failure_refinements = 0;
  mutable std::size_t families_checked = 0;
  mutable std::size_t rank_pairs_tried = 0;
  mutable std::size_t derived_rank_queries = 0;
  mutable std::size_t derived_rank_counterexamples = 0;
  mutable std::size_t split_paths = 0;
  mutable std::size_t iterative_rank_depth = 0;
  mutable std::size_t iterative_rank_terms = 0;

  /// Bounded sums and differences shared by path and SCC ranking.
  std::vector<exprt>
  arithmetic_rank_terms(const std::vector<symbol_exprt> &variables) const;

  std::optional<exprt> synthesize_progress(
    const exprt &step,
    const std::vector<symbol_exprt> &variables,
    const loop_relation_spacet &space) const;

  /// Optionally capture concrete values from a satisfiable obligation.
  using modelt = std::vector<std::pair<symbol_exprt, exprt>>;
  bool unsatisfiable(const exprt &, modelt *model = nullptr) const;
  exprt simplify(exprt) const;

  /// Abandon an optional candidate if a solver query cannot finish in budget.
  bool try_speculative(
    std::optional<std::chrono::steady_clock::time_point> deadline,
    const std::function<void()> &attempt) const;

  mutable std::size_t composition_queries = 0;
  mutable std::size_t composition_cache_hits = 0;
  mutable std::size_t scc_merge_attempts = 0;
  mutable std::size_t cycle_prioritizations = 0;
  mutable std::size_t shortcut_attempts = 0;
  mutable std::size_t symbolic_shortcut_attempts = 0;
  mutable std::size_t symbolic_shortcut_successes = 0;
  mutable std::size_t speculative_queries_abandoned = 0;
  mutable std::size_t family_selection_queries = 0;

private:
  mutable std::optional<std::chrono::steady_clock::time_point>
    speculative_deadline;
  const namespacet &ns;
  message_handlert &messages;
};

/// Instantiate the registered expression templates for primary ranks.
std::vector<exprt>
ranking_template_terms(const std::vector<symbol_exprt> &variables);

struct scalar_rankt
{
  std::size_t variable;
  bool increasing;
};

/// Relations are stored as expressions over (x,y). Simultaneous substitution
/// constructs their (y,z) and (x,z) instances for composition checks.
class loop_relation_spacet
{
public:
  explicit loop_relation_spacet(const std::vector<symbol_exprt> &variables);

  exprt exact_step(const iteration_patht &) const;
  exprt strict_progress(scalar_rankt) const;
  exprt widened_step(const iteration_patht &, scalar_rankt) const;
  exprt generalized_step(const iteration_patht &, scalar_rankt) const;
  exprt post_value(exprt value) const
  {
    shift_both(value);
    return value;
  }

  /// Turn the first and last states of a model into a singleton relation.
  std::optional<exprt> shortcut(const affluence_obligationst::modelt &) const;

  exprt on_middle_and_last(exprt) const;
  exprt on_first_and_last(exprt) const;

private:
  exprt step(
    const iteration_patht &,
    std::optional<scalar_rankt> widening,
    bool bound_progress = true) const;

  std::vector<symbol_exprt> before, after;
  replace_symbolt shift_both, shift_after;
};

#endif
