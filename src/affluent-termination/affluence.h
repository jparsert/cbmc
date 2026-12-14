// Author: OpenAI Codex
/// \file
/// Termination certificates for ranked loop relations.

#ifndef CPROVER_AFFLUENT_TERMINATION_AFFLUENCE_H
#define CPROVER_AFFLUENT_TERMINATION_AFFLUENCE_H

#include "relations.h"

#include <chrono>

/// Extract the strict comparisons in a scalar or lexicographic rank.
void collect_rank_components(
  const exprt &progress,
  std::vector<const exprt *> &components);

struct ranked_loop_relationt
{
  exprt clause;
  exprt progress; // Strict order on a finite-width expression.
};

struct affluence_certificatet
{
  // Relations are listed in the affluent order, earliest first.
  std::vector<ranked_loop_relationt> relations;
  std::optional<bool> transitive_union;
  exprt ranking_invariant = true_exprt();
  const char *strategy = "path-family";
};

/// Independent switches for comparing candidate searches.
struct affluence_search_optionst
{
  bool lexicographic = true;
  bool path_generalization = true;
  bool ranking_templates = true;
  bool shortcut_repair = true;
  bool path_rank_refinement = true;
  std::optional<std::chrono::steady_clock::time_point> iterative_rank_deadline;
  bool family_selection = true;
  bool symbolic_shortcuts = true;
  bool scc_merging = true;
  bool cycle_prioritization = true;
};

/// The proof search reached its configured deadline.
class affluence_timeoutt : public std::runtime_error
{
public:
  using std::runtime_error::runtime_error;
};

/// Search ranked path abstractions and check coverage and ordered composition.
/// Throws affluence_inconclusivet if no certificate is found.
affluence_certificatet prove_by_affluence(
  const single_loop_modelt &loop,
  const affluence_obligationst &solver,
  bool check_transitivity,
  affluence_search_optionst options = {});

/// Verify a supplied primary/secondary ranking pair against the step relation.
std::optional<affluence_certificatet> check_rank_pair(
  const exprt &steps,
  const exprt &primary,
  const exprt &secondary,
  const loop_relation_spacet &,
  const affluence_obligationst &,
  bool check_transitivity,
  bool primary_increasing = false,
  bool secondary_increasing = false);

#endif
