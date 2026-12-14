// Author: OpenAI Codex
/// \file
/// Check local ranks, coverage, and ordered composition.

#include "affluence.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>

#include "cycle_synthesis.h"
#include "family_batches.h"
#include "loop_facts.h"
#include "ranking_synthesis.h"
#include "symbolic_shortcuts.h"

#include <algorithm>
#include <functional>
#include <map>
#include <set>

// Each disjunct of a synthesized lexicographic comparison ends in the
// strict comparison for that component. Lean checks the clause against
// the resulting tuple order, including all the preceding equality tests.
void collect_rank_components(
  const exprt &progress,
  std::vector<const exprt *> &components)
{
  if(progress.id() == ID_or)
  {
    for(const auto &part : progress.operands())
      collect_rank_components(part, components);
    return;
  }
  const auto *strict = &progress;
  while(strict->id() == ID_and && !strict->operands().empty())
    strict = &strict->operands().back();
  components.push_back(strict);
}

namespace
{
struct ranked_patht
{
  exprt exact;
  exprt widened;
  exprt progress;
  exprt generalized;
  std::optional<std::pair<unsigned, unsigned>> cutpoint_edge;
};

exprt cutpoint_at(const exprt &location, unsigned number)
{
  return equal_exprt(location, from_integer(number, location.type()));
}

exprt control_edge(
  const std::optional<symbol_exprt> &location,
  const ranked_patht &path,
  const loop_relation_spacet &space)
{
  if(!location || !path.cutpoint_edge)
    return true_exprt();
  return conjunction(
    cutpoint_at(*location, path.cutpoint_edge->first),
    cutpoint_at(space.post_value(*location), path.cutpoint_edge->second));
}

ranked_patht ranked_clause(
  const single_loop_modelt &loop,
  const iteration_patht &path,
  const loop_relation_spacet &space,
  const exprt &exact,
  const exprt &progress)
{
  ranked_patht result{exact, progress, progress, exact, path.cutpoint_edge};
  result.widened =
    conjunction(control_edge(loop.control_location, result, space), progress);
  return result;
}

/// Split only at a source-state predicate. Independently rank each feasible
/// part and check that dropping infeasible parts has preserved coverage.
std::vector<ranked_patht> rank_split(
  const single_loop_modelt &loop,
  const iteration_patht &path,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  const path_ranking_synthesist &extended,
  const exprt &exact)
{
  for(const auto &predicate : extended.split_predicates())
  {
    const auto taken = and_exprt(exact, predicate);
    const auto skipped = and_exprt(exact, not_exprt(predicate));
    if(solver.unsatisfiable(taken) || solver.unsatisfiable(skipped))
      continue;
    std::vector<ranked_patht> parts;
    for(const auto *part : {&taken, &skipped})
    {
      const auto scalar =
        find_scalar_rank(loop.variables, *part, space, solver);
      auto progress = scalar
                        ? std::optional<exprt>(space.strict_progress(*scalar))
                        : extended.find_progress(*part);
      if(!progress)
        break;
      parts.push_back(ranked_clause(loop, path, space, *part, *progress));
    }
    if(
      parts.size() == 2 &&
      solver.unsatisfiable(
        and_exprt(exact, not_exprt(or_exprt(parts[0].exact, parts[1].exact)))))
    {
      ++solver.split_paths;
      return parts;
    }
  }
  return {};
}

std::vector<ranked_patht> rank_paths(
  const single_loop_modelt &loop,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  bool generalize,
  const path_ranking_synthesist *extended,
  std::optional<exprt> &unranked)
{
  unranked.reset();
  std::vector<ranked_patht> result;
  std::vector<std::pair<const iteration_patht *, exprt>> feasible;
  std::map<unsigned, exprt::operandst> outgoing;
  for(const auto &path : loop.paths)
  {
    exprt exact = space.exact_step(path);
    if(solver.unsatisfiable(exact))
      continue;
    if(path.cutpoint_edge)
      outgoing[path.cutpoint_edge->first].push_back(exact);
    feasible.emplace_back(&path, std::move(exact));
  }

  // Prefer a common rank across the exits of a cutpoint. Picking ranks
  // independently can split paths that would compose under the same rank.
  std::map<unsigned, scalar_rankt> source_ranks;
  for(const auto &entry : outgoing)
    if(entry.second.size() > 1)
      if(
        const auto rank = find_scalar_rank(
          loop.variables, disjunction(entry.second), space, solver))
        source_ranks.emplace(entry.first, *rank);

  for(auto &step : feasible)
  {
    const auto &path = *step.first;
    auto &exact = step.second;
    const auto shared = path.cutpoint_edge
                          ? source_ranks.find(path.cutpoint_edge->first)
                          : source_ranks.end();
    const auto rank =
      shared != source_ranks.end()
        ? std::optional<scalar_rankt>(shared->second)
        : find_scalar_rank(loop.variables, exact, space, solver);
    if(!rank)
    {
      auto progress = solver.synthesize_progress(exact, loop.variables, space);
      if(!progress && extended)
        progress = extended->find_progress(exact);
      if(!progress)
      {
        auto parts = extended
                       ? rank_split(loop, path, space, solver, *extended, exact)
                       : std::vector<ranked_patht>{};
        if(parts.empty())
        {
          unranked = exact;
          return result; // Keep verified ranks for the next round.
        }
        for(auto &part : parts)
          result.push_back(std::move(part));
        continue;
      }
      result.push_back(ranked_clause(loop, path, space, exact, *progress));
      continue;
    }
    // A location rank already describes a move between fixed cutpoints.
    if(
      loop.control_location &&
      loop.variables[rank->variable] == *loop.control_location)
    {
      result.push_back(
        {exact,
         exact,
         space.strict_progress(*rank),
         exact,
         path.cutpoint_edge});
      continue;
    }
    exprt widened = space.widened_step(path, *rank);
    // An exact clause ranked above is well founded. Its widened counterpart
    // explicitly includes the same strict progress. Check one-step coverage
    // before using the widened clause in any candidate family.
    if(!solver.unsatisfiable(and_exprt(exact, not_exprt(widened))))
      throw affluence_inconclusivet(
        "path widening failed its coverage obligation");
    auto generalized = generalize ? space.generalized_step(path, *rank) : exact;
    // The scalar progress check already proves coverage: generalization
    // drops the bound from the checked widening.
    result.push_back(
      {std::move(exact),
       std::move(widened),
       space.strict_progress(*rank),
       std::move(generalized),
       path.cutpoint_edge});
  }
  return result;
}

using ordert = std::vector<std::size_t>;

using modelt = affluence_obligationst::modelt;

/// Results for unchanged clause pairs can survive a change to the union.
class composition_cachet
{
  struct entryt
  {
    std::vector<exprt> covered_by;
    bool covered;
    modelt witness;
  };

  std::map<std::pair<exprt, exprt>, std::vector<entryt>> entries;
  std::map<exprt, std::vector<exprt>> supersets;

public:
  /// Record the inclusion established by a path's widening check.
  void record_superset(const exprt &clause, const exprt &superset)
  {
    supersets[clause].push_back(superset);
  }

  // A present result is a missing-shortcut witness. An empty model still
  // records a failed check if the solver could not extract all values.
  std::optional<modelt> missing_shortcut(
    const exprt &first,
    const exprt &second,
    const std::vector<exprt> &family,
    const exprt &outside,
    const loop_relation_spacet &space,
    const affluence_obligationst &solver)
  {
    auto &pair_results = entries[{first, second}];
    for(const auto &result : pair_results)
    {
      if(
        result.covered &&
        std::all_of(
          result.covered_by.begin(),
          result.covered_by.end(),
          [&](const exprt &clause)
          {
            const auto contains = [&](const exprt &candidate)
            {
              return std::find(family.begin(), family.end(), candidate) !=
                     family.end();
            };
            const auto known = supersets.find(clause);
            return contains(clause) ||
                   (known != supersets.end() &&
                    std::any_of(
                      known->second.begin(), known->second.end(), contains));
          }))
      {
        ++solver.composition_cache_hits;
        return {};
      }
      if(!result.covered)
      {
        replace_symbolt assign;
        for(const auto &value : result.witness)
          assign.set(value.first, value.second);
        exprt still_outside = outside;
        assign(still_outside);
        if(
          result.covered_by == family ||
          (!result.witness.empty() &&
           solver.simplify(std::move(still_outside)).is_true()))
        {
          ++solver.composition_cache_hits;
          return result.witness;
        }
      }
    }

    const auto composition = and_exprt(first, space.on_middle_and_last(second));
    // A contradiction in the two clauses is independent of the union.
    if(solver.simplify(composition).is_false())
    {
      pair_results.push_back({{}, true, {}});
      return {};
    }

    ++solver.composition_queries;
    modelt witness;
    const bool covered =
      solver.unsatisfiable(and_exprt(composition, outside), &witness);
    pair_results.push_back({family, covered, witness});
    if(covered)
      return {};
    return witness;
  }
};

using edges_t = std::vector<ordert>;

/// Kahn's algorithm returns a total order extending the discovered edges.
std::optional<ordert> topological_order(const edges_t &successors)
{
  std::vector<std::size_t> indegree(successors.size(), 0);
  for(const auto &edges : successors)
    for(auto next : edges)
      ++indegree[next];
  ordert order;
  for(std::size_t i = 0; i < indegree.size(); ++i)
    if(indegree[i] == 0)
      order.push_back(i);
  for(std::size_t i = 0; i < order.size(); ++i)
    for(auto next : successors[order[i]])
      if(--indegree[next] == 0)
        order.push_back(next);
  if(order.size() != successors.size())
    return {};
  return order;
}

struct ordering_resultt
{
  std::optional<ordert> order;
  std::vector<modelt> cycle;
};

/// Verify only the later-then-earlier pairs required by the current order.
ordering_resultt affluent_order(
  const std::vector<exprt> &family,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  composition_cachet &cache)
{
  const exprt outside = not_exprt(space.on_first_and_last(disjunction(family)));
  edges_t successors(family.size());
  std::map<std::pair<std::size_t, std::size_t>, modelt> witnesses;
  while(auto order = topological_order(successors))
  {
    bool reorder = false;
    for(std::size_t later = 1; later < order->size() && !reorder; ++later)
      for(std::size_t earlier = 0; earlier < later; ++earlier)
      {
        const auto a = (*order)[later], b = (*order)[earlier];
        auto witness = cache.missing_shortcut(
          family[a], family[b], family, outside, space, solver);
        if(!witness)
          continue;

        // A then B escapes the union, so A must precede B.
        successors[a].push_back(b);
        witnesses.emplace(std::make_pair(a, b), std::move(*witness));

        // A path from B back to A closes a cycle with the new edge.
        ordert pending{b};
        ordert parent(family.size(), family.size());
        parent[b] = b;
        for(std::size_t i = 0; i < pending.size() && parent[a] == family.size();
            ++i)
          for(auto next : successors[pending[i]])
            if(parent[next] == family.size())
            {
              parent[next] = pending[i];
              pending.push_back(next);
            }
        if(parent[a] != family.size())
        {
          std::vector<modelt> cycle{witnesses.at({a, b})};
          for(auto v = a; v != b; v = parent[v])
            cycle.push_back(witnesses.at({parent[v], v}));
          return {{}, std::move(cycle)};
        }

        reorder = true;
        break;
      }
    if(!reorder)
      return {std::move(order), {}};
  }
  return {};
}

std::optional<affluence_certificatet> check_family(
  const std::vector<ranked_loop_relationt> &candidates,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  bool check_transitivity,
  composition_cachet *shared_cache = nullptr,
  std::vector<modelt> *failure_witnesses = nullptr)
{
  ++solver.families_checked;
  std::vector<exprt> family;
  for(const auto &candidate : candidates)
    family.push_back(candidate.clause);
  const auto is_transitive = [&](modelt *witness = nullptr)
  {
    const exprt u = disjunction(family);
    return solver.unsatisfiable(
      and_exprt(
        u, space.on_middle_and_last(u), not_exprt(space.on_first_and_last(u))),
      witness);
  };

  if(solver.transitive_only)
  {
    // A transitive union satisfies the affluence condition in every order.
    modelt witness;
    if(!is_transitive(failure_witnesses ? &witness : nullptr))
    {
      if(failure_witnesses)
        failure_witnesses->push_back(std::move(witness));
      return {};
    }
    return affluence_certificatet{candidates, true};
  }

  composition_cachet local_cache;
  auto ordering = affluent_order(
    family, space, solver, shared_cache ? *shared_cache : local_cache);
  if(!ordering.order)
  {
    if(failure_witnesses)
      *failure_witnesses = std::move(ordering.cycle);
    return {};
  }
  affluence_certificatet proof;
  for(auto index : *ordering.order)
    proof.relations.push_back(candidates[index]);
  if(check_transitivity)
    proof.transitive_union = is_transitive();
  return proof;
}
/// Add a concrete shortcut only if an existing strict rank proves progress.
std::optional<affluence_certificatet> repair_family(
  const std::vector<ranked_loop_relationt> &family,
  const std::vector<modelt> &cycle,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  bool check_transitivity,
  composition_cachet &cache,
  std::size_t &remaining)
{
  for(const auto &witness : cycle)
  {
    if(remaining == 0)
      break;
    const auto shortcut = space.shortcut(witness);
    if(!shortcut)
      continue;
    --remaining;
    ++solver.shortcut_attempts;
    for(const auto &ranked : family)
      if(solver.unsatisfiable(and_exprt(*shortcut, not_exprt(ranked.progress))))
      {
        auto candidate = family;
        candidate.push_back({*shortcut, ranked.progress});
        std::vector<modelt> next_cycle;
        if(
          auto proof = check_family(
            candidate, space, solver, check_transitivity, &cache, &next_cycle))
          return proof;
        if(
          auto proof = repair_family(
            candidate,
            next_cycle,
            space,
            solver,
            check_transitivity,
            cache,
            remaining))
          return proof;
        break;
      }
  }
  return {};
}

/// Prefer a single transitive certificate when the paths share a rank.
std::optional<affluence_certificatet> common_rank_proof(
  const std::vector<ranked_patht> &paths,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  bool check_transitivity)
{
  exprt::operandst steps;
  for(const auto &path : paths)
    steps.push_back(path.exact);
  const exprt all_steps = disjunction(steps);
  for(const auto &candidate : paths)
  {
    const auto &progress = candidate.progress;
    if(solver.unsatisfiable(and_exprt(all_steps, not_exprt(progress))))
      return check_family(
        {{progress, progress}}, space, solver, check_transitivity);
  }
  return {};
}

/// Widen paths with the same source and rank into one relation. Its set of
/// destinations stays explicit, so unrelated control edges cannot compose.
std::vector<ranked_loop_relationt> cutpoint_rank_family(
  const std::vector<ranked_patht> &paths,
  const std::vector<symbol_exprt> &variables,
  const symbol_exprt &location,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver)
{
  std::map<std::pair<unsigned, exprt>, std::vector<const ranked_patht *>>
    groups;
  for(const auto &path : paths)
    groups[{path.cutpoint_edge->first, path.progress}].push_back(&path);

  std::vector<ranked_loop_relationt> family;
  const auto next = space.post_value(location);
  for(const auto &entry : groups)
  {
    const auto &progress = entry.first.second;
    std::set<unsigned> destinations;
    exprt::operandst targets, exact;
    for(const auto *path : entry.second)
    {
      destinations.insert(path->cutpoint_edge->second);
      exact.push_back(path->exact);
    }
    for(auto destination : destinations)
      targets.push_back(cutpoint_at(next, destination));
    exprt::operandst facts{
      cutpoint_at(location, entry.first.first), disjunction(targets), progress};
    // A control-only move must retain data that it leaves unchanged so
    // that composing with it preserves a neighboring data rank.
    const auto steps = disjunction(exact);
    for(const auto &variable : variables)
      if(variable != location)
      {
        const equal_exprt unchanged(space.post_value(variable), variable);
        if(solver.unsatisfiable(and_exprt(steps, not_exprt(unchanged))))
          facts.push_back(unchanged);
      }
    family.push_back({conjunction(facts), progress});
  }
  return family;
}

} // namespace

// Keep the blocking formula so the scheduler can use a model of it to
// propose invariants. Confirmed undefined behavior is a separate outcome.
static std::pair<exprt, std::string> arithmetic_blocker(
  const single_loop_modelt &loop,
  const affluence_obligationst &solver)
{
  if(!loop.reachable_overflow_location.empty())
    throw affluence_inconclusivet(
      "reachable signed overflow, confirmed by concrete replay at " +
      loop.reachable_overflow_location);
  const auto check = [&](const exprt::operandst &cases, const char *reason)
    -> std::pair<exprt, std::string>
  {
    auto failure = disjunction(cases);
    if(!cases.empty() && !solver.unsatisfiable(failure))
      return {std::move(failure), reason};
    return {false_exprt(), {}};
  };
  auto failure = check(
    loop.zero_divisor_cases, "possible division or remainder by zero");
  if(failure.second.empty())
    failure = check(loop.undefined_shift_cases, "possible undefined shift");
  if(failure.second.empty())
    failure = check(
      loop.overflow_cases,
      "possible signed overflow in the loop model, reachability unconfirmed");
  return failure;
}

constexpr std::size_t max_selection_candidates = 64;

/// Refine choices of ranked clauses and their order using concrete witnesses.
std::optional<affluence_certificatet> select_affluent_family(
  const std::vector<ranked_loop_relationt> &pool,
  const exprt &steps,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  bool check_transitivity,
  composition_cachet &cache,
  const std::optional<std::chrono::steady_clock::time_point> &deadline)
{
  constexpr std::size_t max_proposals = 32;
  if(pool.size() < 2 || pool.size() > max_selection_candidates)
    return {};

  const unsignedbv_typet position_type(6);
  std::vector<symbol_exprt> selected, positions;
  for(std::size_t i = 0; i < pool.size(); ++i)
  {
    const auto suffix = std::to_string(i);
    selected.emplace_back("#family_selected_" + suffix, bool_typet());
    positions.emplace_back("#family_position_" + suffix, position_type);
  }
  exprt::operandst constraints{
    disjunction(exprt::operandst(selected.begin(), selected.end()))};
  // Give every clause a distinct position, yielding a total order even
  // when a proposal selects only a subset.
  for(std::size_t i = 0; i < pool.size(); ++i)
    for(std::size_t j = 0; j < i; ++j)
      constraints.emplace_back(notequal_exprt(positions[i], positions[j]));

  for(std::size_t attempt = 0; attempt < max_proposals; ++attempt)
  {
    if(deadline && std::chrono::steady_clock::now() >= *deadline)
      break;
    modelt model;
    ++solver.family_selection_queries;
    if(solver.unsatisfiable(conjunction(constraints), &model))
      break;
    replace_symbolt proposal;
    for(const auto &value : model)
      proposal.set(value.first, value.second);
    std::vector<std::pair<mp_integer, std::size_t>> ordered;
    exprt::operandst block;
    for(std::size_t i = 0; i < pool.size(); ++i)
    {
      exprt enabled = selected[i];
      proposal(enabled);
      if(!enabled.is_true() && !enabled.is_false())
        return {};
      block.push_back(
        enabled.is_true() ? not_exprt(selected[i]) : exprt(selected[i]));
      if(enabled.is_true())
      {
        exprt position = positions[i];
        proposal(position);
        mp_integer value;
        if(
          !position.is_constant() ||
          to_integer(to_constant_expr(position), value))
          return {};
        ordered.emplace_back(value, i);
      }
    }
    std::sort(ordered.begin(), ordered.end());
    ++solver.families_checked;

    std::vector<exprt> family;
    for(const auto &entry : ordered)
      family.push_back(pool[entry.second].clause);
    const auto joined = disjunction(family);
    auto learn =
      [&](const modelt &witness, bool composition, exprt::operandst clause)
    {
      replace_symbolt assign;
      for(const auto &value : witness)
        assign.set(value.first, value.second);
      for(std::size_t i = 0; i < pool.size(); ++i)
      {
        auto edge = composition ? space.on_first_and_last(pool[i].clause)
                                : pool[i].clause;
        assign(edge);
        // Keep unresolved candidates as possible repairs if the model
        // does not supply enough values to evaluate their clauses.
        if(!solver.simplify(std::move(edge)).is_false())
          clause.push_back(selected[i]);
      }
      constraints.push_back(disjunction(clause));
    };

    modelt witness;
    if(!solver.unsatisfiable(and_exprt(steps, not_exprt(joined)), &witness))
    {
      learn(witness, false, {});
      constraints.push_back(disjunction(block));
      continue;
    }

    const auto outside = not_exprt(space.on_first_and_last(joined));
    bool valid = true;
    for(std::size_t later = 1; later < family.size() && valid; ++later)
      for(std::size_t earlier = 0; earlier < later; ++earlier)
      {
        auto missing = cache.missing_shortcut(
          family[later], family[earlier], family, outside, space, solver);
        if(!missing)
          continue;
        const auto a = ordered[later].second, b = ordered[earlier].second;
        learn(
          *missing,
          true,
          {not_exprt(selected[a]),
           not_exprt(selected[b]),
           less_than_exprt(positions[a], positions[b])});
        valid = false;
        break;
      }
    if(!valid)
    {
      // Block the failed proposal even when a partial witness yields a
      // weaker constraint. Adjacent comparisons pin the selected order.
      for(std::size_t i = 1; i < ordered.size(); ++i)
        block.emplace_back(less_than_exprt(
          positions[ordered[i].second], positions[ordered[i - 1].second]));
      constraints.push_back(disjunction(block));
      continue;
    }

    affluence_certificatet proof;
    for(const auto &entry : ordered)
      proof.relations.push_back(pool[entry.second]);
    if(check_transitivity)
      proof.transitive_union = solver.unsatisfiable(
        and_exprt(joined, space.on_middle_and_last(joined), outside));
    return proof;
  }
  return {};
}

/// One search per fixed loop model. An invariant restart invalidates both
/// the path inclusions and the composition results, so rebuild them together.
struct ranking_searcht
{
  using familyt = std::vector<ranked_loop_relationt>;
  using failed_familyt = std::pair<familyt, std::vector<modelt>>;
  const single_loop_modelt &loop;
  const affluence_obligationst &solver;
  const loop_relation_spacet &space;
  bool check_transitivity;
  const affluence_search_optionst &options;
  composition_cachet cache;
  std::map<exprt, familyt> candidates;
  std::map<exprt, ranked_loop_relationt> generalized;
  std::set<std::pair<exprt, exprt>> seen;
  familyt pool;
  std::size_t last_pool_size = 0;
  std::vector<failed_familyt> failures;
  std::set<std::vector<exprt>> tried;

  ranking_searcht(
    const single_loop_modelt &loop,
    const affluence_obligationst &solver,
    const loop_relation_spacet &space,
    bool check_transitivity,
    const affluence_search_optionst &options)
    : loop(loop),
      solver(solver),
      space(space),
      check_transitivity(check_transitivity),
      options(options)
  {
  }

  void remember(const ranked_loop_relationt &candidate)
  {
    if(
      !options.family_selection || solver.transitive_only ||
      pool.size() >= max_selection_candidates)
      return;
    if(
      std::none_of(
        pool.begin(),
        pool.end(),
        [&](const auto &entry) { return entry.clause == candidate.clause; }))
      pool.push_back(candidate);
  }

  // Key by the exact relation: a rank verified on a split path must never
  // be promoted to a rank for its unsplit parent. Selection checks coverage
  // independently and can use either kind of clause.
  void add(const exprt &exact, const ranked_loop_relationt &candidate)
  {
    auto &list = candidates[exact];
    if(list.empty())
    {
      list.push_back({exact, candidate.progress});
      seen.emplace(exact, exact);
      remember(list.front());
    }
    if(!seen.emplace(exact, candidate.clause).second)
      return;
    list.push_back(candidate);
    cache.record_superset(exact, candidate.clause);
    remember(candidate);
  }

  std::optional<affluence_certificatet>
  check(const familyt &family, bool save = true)
  {
    // Closure depends only on the relations. A different verified rank
    // for the same clause does not change any composition.
    std::vector<exprt> clauses;
    for(const auto &entry : family)
      clauses.push_back(entry.clause);
    if(!tried.insert(std::move(clauses)).second)
      return {};
    const bool collect =
      save && failures.size() < 8 &&
      (solver.transitive_only
         ? options.shortcut_repair && options.symbolic_shortcuts
         : options.shortcut_repair || options.scc_merging);
    std::vector<modelt> witnesses;
    auto proof = check_family(
      family,
      space,
      solver,
      check_transitivity,
      &cache,
      collect ? &witnesses : nullptr);
    if(!witnesses.empty())
      failures.emplace_back(family, std::move(witnesses));
    return proof;
  }

  std::optional<affluence_certificatet>
  select(const exprt &steps, std::optional<rank_deadlinet> deadline)
  {
    if(pool.size() == last_pool_size)
      return {};
    last_pool_size = pool.size();
    std::optional<affluence_certificatet> proof;
    if(!solver.try_speculative(
         deadline,
         [&]
         {
           proof = select_affluent_family(
             pool, steps, space, solver, check_transitivity, cache, deadline);
         }))
      return {};
    if(proof)
      proof->strategy = "family-selection";
    return proof;
  }

  std::optional<affluence_certificatet>
  analyze_cycles(const failed_familyt &failed, std::vector<modelt> &priority);

  std::optional<affluence_certificatet> repair_shortcuts(
    const std::vector<failed_familyt> &failed_families,
    std::optional<rank_deadlinet> deadline);

  std::optional<affluence_certificatet>
  repair(std::optional<rank_deadlinet> deadline);
};

std::optional<affluence_certificatet> ranking_searcht::analyze_cycles(
  const failed_familyt &failed,
  std::vector<modelt> &priority)
{
  const auto &family = failed.first;
  exprt::operandst clauses;
  for(const auto &candidate : family)
    clauses.push_back(candidate.clause);
  const auto original = disjunction(clauses);
  const auto outside = not_exprt(space.on_first_and_last(original));

  // The lazy ordering check stops at its first cycle. Complete the graph
  // only here, reusing composition checks against this same union.
  using edget = precedence_cyclest::edget;
  std::vector<edget> edges;
  std::map<edget, modelt> witnesses;
  for(std::size_t i = 0; i < clauses.size(); ++i)
    for(std::size_t j = 0; j < clauses.size(); ++j)
      if(i != j)
        if(
          auto missing = cache.missing_shortcut(
            clauses[i], clauses[j], clauses, outside, space, solver))
        {
          edges.emplace_back(i, j);
          witnesses.emplace(edges.back(), std::move(*missing));
        }

  const auto cycles = analyze_precedence(clauses.size(), edges);
  if(
    options.shortcut_repair && options.cycle_prioritization &&
    cycles.repair_order.size() > failed.second.size())
  {
    for(const auto &edge : cycles.repair_order)
      priority.push_back(std::move(witnesses.at(edge)));
  }
  if(!options.scc_merging || cycles.components.size() == family.size())
    return {};

  ++solver.scc_merge_attempts;
  const auto merged =
    rank_components(family, cycles, loop, space, solver, options.lexicographic);
  if(!merged)
    return {};

  // The input family already covers the loop. Check preservation explicitly
  // and verify the new order independently of the graph used for synthesis.
  exprt::operandst cover;
  for(const auto &candidate : *merged)
    cover.push_back(candidate.clause);
  if(!solver.unsatisfiable(and_exprt(original, not_exprt(disjunction(cover)))))
    return {};
  auto proof = check_family(*merged, space, solver, check_transitivity);
  if(proof)
    proof->strategy = "scc-merge";
  return proof;
}

std::optional<affluence_certificatet>
ranking_searcht::repair(std::optional<rank_deadlinet> deadline)
{
  std::vector<failed_familyt> failed_families;
  failed_families.swap(failures);
  // One bounded graph analysis per round. Merging preserves the union,
  // so it cannot change the outcome of a transitivity check.
  if(
    !solver.transitive_only && !failed_families.empty() &&
    failed_families.front().first.size() <= 12 &&
    (options.scc_merging || options.cycle_prioritization))
  {
    const auto limit = std::min(
      deadline.value_or(rank_deadlinet::max()),
      std::chrono::steady_clock::now() + std::chrono::milliseconds(1250));
    const auto &failed = failed_families.front();
    std::vector<modelt> priority;
    std::optional<affluence_certificatet> proof;
    if(
      solver.try_speculative(
        limit, [&] { proof = analyze_cycles(failed, priority); }))
    {
      if(proof)
        return proof;
      // Preserve the original first-cycle repair budget if prioritizing
      // shared edges fails. The score is a heuristic, not a proof.
      if(!priority.empty())
      {
        ++solver.cycle_prioritizations;
        if(auto repaired = repair_shortcuts({{failed.first, priority}}, limit))
          return repaired;
      }
    }
  }
  if(!options.shortcut_repair)
    return {};
  return repair_shortcuts(failed_families, deadline);
}

std::optional<affluence_certificatet> ranking_searcht::repair_shortcuts(
  const std::vector<failed_familyt> &failed_families,
  std::optional<rank_deadlinet> deadline)
{
  std::size_t remaining = 4;
  if(!solver.transitive_only)
    for(const auto &failed : failed_families)
    {
      if(remaining == 0)
        break;
      std::optional<affluence_certificatet> proof;
      const auto repair = [&]
      {
        proof = repair_family(
          failed.first,
          failed.second,
          space,
          solver,
          check_transitivity,
          cache,
          remaining);
      };
      if(solver.try_speculative(deadline, repair) && proof)
      {
        proof->strategy = "concrete-shortcut";
        return proof;
      }
    }
  // Keep the concrete repair baseline intact. Try symbolic repairs only
  // after it fails, rechecking the enlarged family in the active proof mode.
  std::size_t symbolic_budget = 8;
  if(options.symbolic_shortcuts)
    for(const auto &failed : failed_families)
    {
      std::set<exprt> tried;
      for(const auto &witness : failed.second)
      {
        if(
          symbolic_budget == 0 ||
          (deadline && std::chrono::steady_clock::now() >= *deadline))
          return {};
        std::vector<ranked_loop_relationt> shortcuts;
        const auto synthesize = [&]
        {
          shortcuts = symbolic_shortcuts(
            loop, space, solver, failed.first, witness, symbolic_budget);
        };
        if(!solver.try_speculative(deadline, synthesize))
          continue;

        for(const auto &shortcut : shortcuts)
        {
          if(symbolic_budget == 0)
            return {};
          if(!tried.insert(shortcut.clause).second)
            continue;
          --symbolic_budget;
          ++solver.symbolic_shortcut_attempts;
          auto candidate = failed.first;
          candidate.push_back(shortcut);
          std::optional<affluence_certificatet> proof;
          const auto check_shortcut = [&]
          {
            proof = check_family(
              candidate, space, solver, check_transitivity, &cache);
          };
          if(!solver.try_speculative(deadline, check_shortcut))
            continue;
          if(proof)
          {
            ++solver.symbolic_shortcut_successes;
            proof->strategy = "symbolic-shortcut";
            return proof;
          }
        }
      }
    }
  return {};
}

static std::optional<affluence_certificatet> try_path_ranks(
  ranking_searcht &search,
  const path_ranking_synthesist *extended,
  std::optional<exprt> &unranked,
  const std::function<std::optional<affluence_certificatet>()> &try_global_pair)
{
  const auto &loop = search.loop;
  const auto &solver = search.solver;
  const auto &space = search.space;
  const auto &options = search.options;
  const bool check_transitivity = search.check_transitivity;
  const auto paths = rank_paths(
    loop, space, solver, options.path_generalization, extended, unranked);
  for(const auto &path : paths)
  {
    search.add(path.exact, {path.widened, path.progress});
    search.add(path.exact, {path.generalized, path.progress});
    if(options.path_generalization && path.generalized != path.exact)
      search.cache.record_superset(path.widened, path.generalized);
  }
  if(unranked)
    return {};
  if(auto proof = common_rank_proof(paths, space, solver, check_transitivity))
    return *proof;

  std::vector<ranked_loop_relationt> family;
  if(loop.control_location)
  {
    const auto grouped = cutpoint_rank_family(
      paths, loop.variables, *loop.control_location, space, solver);
    exprt::operandst clauses, steps;
    for(const auto &candidate : grouped)
      clauses.push_back(candidate.clause);
    for(const auto &path : paths)
      steps.push_back(path.exact);
    if(!solver.unsatisfiable(
         and_exprt(disjunction(steps), not_exprt(disjunction(clauses)))))
      throw affluence_inconclusivet("cutpoint family failed coverage");
    if(auto proof = search.check(grouped))
      return *proof;
    for(const auto &candidate : grouped)
      search.remember(candidate);
  }
  for(const auto &path : paths)
    family.push_back({path.exact, path.progress});

  if(auto proof = search.check(family))
    return *proof;
  for(std::size_t i = 0; i < paths.size(); ++i)
  {
    family[i].clause = paths[i].widened;
    if(auto proof = search.check(family))
      return *proof;
    family[i].clause = paths[i].exact;
  }
  for(std::size_t i = 0; i < paths.size(); ++i)
    family[i].clause = paths[i].widened;
  if(auto proof = search.check(family))
    return *proof;

  // Generalize each path to its rank plus scalar non-increase facts.
  // Each retained fact holds on the exact step, so coverage is preserved.
  for(std::size_t i = 0; i < paths.size(); ++i)
  {
    exprt::operandst facts{
      paths[i].progress, control_edge(loop.control_location, paths[i], space)};
    for(const auto &v : loop.variables)
    {
      if(v.type().id() != ID_signedbv && v.type().id() != ID_unsignedbv)
        continue;
      const less_than_or_equal_exprt fact(space.post_value(v), v);
      if(paths[i].progress == less_than_exprt(space.post_value(v), v))
        continue;
      if(solver.unsatisfiable(and_exprt(paths[i].exact, not_exprt(fact))))
        facts.push_back(fact);
    }
    family[i].clause = conjunction(facts);
    search.add(paths[i].exact, family[i]);
  }
  if(auto proof = search.check(family))
    return *proof;
  if(options.path_generalization)
  {
    // Try relaxing one scalar update at a time, then all such updates.
    for(std::size_t i = 0; i < paths.size(); ++i)
      family[i].clause = paths[i].exact;
    for(std::size_t i = 0; i < paths.size(); ++i)
    {
      if(paths[i].generalized == paths[i].exact)
        continue;
      family[i].clause = paths[i].generalized;
      if(auto proof = search.check(family))
        return *proof;
      family[i].clause = paths[i].exact;
    }
    for(std::size_t i = 0; i < paths.size(); ++i)
    {
      family[i].clause = paths[i].generalized;
      search.generalized.emplace(paths[i].exact, family[i]);
    }
    if(auto proof = search.check(family))
      return proof;
  }
  // Give a whole-loop rank a chance before attempting shortcut repairs.
  if(auto proof = try_global_pair())
    return proof;

  return search.repair(options.iterative_rank_deadline);
}

// Cover the entire loop with one relation that decreases a finite tuple.
std::optional<affluence_certificatet> check_rank_pair(
  const exprt &steps,
  const exprt &primary,
  const exprt &secondary,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  bool check_transitivity,
  bool primary_increasing,
  bool secondary_increasing)
{
  ++solver.rank_pairs_tried;
  const exprt next = space.post_value(primary);
  const binary_relation_exprt first(
    next, primary_increasing ? ID_gt : ID_lt, primary);
  const binary_relation_exprt second(
    space.post_value(secondary),
    secondary_increasing ? ID_gt : ID_lt,
    secondary);
  const auto progress =
    or_exprt(first, and_exprt(equal_exprt(next, primary), second));
  if(!solver.unsatisfiable(and_exprt(steps, not_exprt(progress))))
    return {};
  auto proof =
    check_family({{progress, progress}}, space, solver, check_transitivity);
  if(proof)
    proof->strategy = "global-lexicographic-pair";
  return proof;
}

static std::optional<affluence_certificatet> try_global_rank_pairs(
  const single_loop_modelt &loop,
  const affluence_obligationst &solver,
  const loop_relation_spacet &space,
  const exprt &steps,
  bool check_transitivity,
  affluence_search_optionst options)
{
  if(!options.lexicographic || loop.variables.size() > 8)
    return {};

  // Scalar pairs need no compound expression templates. Try independently
  // chosen directions because a reset can accompany progress in either order.
  for(const auto &primary : loop.variables)
    for(const auto &secondary : loop.variables)
    {
      const auto integer = [](const exprt &term)
      {
        return term.type().id() == ID_signedbv ||
               term.type().id() == ID_unsignedbv;
      };
      if(primary == secondary || !integer(primary) || !integer(secondary))
        continue;
      for(bool up_primary : {false, true})
        for(bool up_secondary : {false, true})
          if(
            auto proof = check_rank_pair(
              steps,
              primary,
              secondary,
              space,
              solver,
              check_transitivity,
              up_primary,
              up_secondary))
            return *proof;
    }

  // Template terms also form lexicographic pairs with a scalar secondary.
  if(options.ranking_templates)
    for(const auto &primary : ranking_template_terms(loop.variables))
      for(const auto &secondary : loop.variables)
        if(secondary.type() == primary.type())
          if(
            auto proof = check_rank_pair(
              steps, primary, secondary, space, solver, check_transitivity))
            return *proof;

  return {};
}

namespace
{
struct rank_search_resultt
{
  std::optional<affluence_certificatet> proof;
  std::optional<exprt> unranked;
  bool modeled_self_loop;
};

std::optional<affluence_certificatet>
deepen_ranking(ranking_searcht &search, rank_deadlinet deadline)
{
  const auto &loop = search.loop;
  const auto &solver = search.solver;
  const auto &space = search.space;
  const bool check_transitivity = search.check_transitivity;
  const bool lexicographic = search.options.lexicographic;
  const auto expired = [&]
  { return std::chrono::steady_clock::now() >= deadline; };
  std::vector<const iteration_patht *> paths;
  exprt::operandst exact;
  for(const auto &path : loop.paths)
  {
    if(expired())
      return {};
    auto step = space.exact_step(path);
    if(!solver.unsatisfiable(step))
    {
      paths.push_back(&path);
      exact.push_back(std::move(step));
    }
  }
  const auto steps = disjunction(exact);
  auto remaining_steps = steps;
  exprt equal_prefix = true_exprt();
  exprt::operandst lexicographic_progress;
  bool tuple_complete = false;
  std::optional<affluence_certificatet> proof;
  std::vector<const ranking_searcht::familyt *> candidates;
  for(const auto &step : exact)
    candidates.push_back(&search.candidates[step]);
  const auto visit = [&](const exprt &term)
  {
    for(const auto &order : {ID_lt, ID_gt})
    {
      if(expired())
        return false;
      const binary_relation_exprt progress(space.post_value(term), order, term);
      if(solver.unsatisfiable(and_exprt(steps, not_exprt(progress))))
      {
        proof = check_family(
          {{progress, progress}}, space, solver, check_transitivity);
        if(proof)
          return true;
      }
      if(lexicographic && !tuple_complete && !expired())
      {
        const auto next = space.post_value(term);
        const auto equal = equal_exprt(next, term);
        // A component must never move backwards on transitions left tied
        // by previous components, and must resolve some of those ties.
        if(
          solver.unsatisfiable(
            and_exprt(remaining_steps, not_exprt(or_exprt(progress, equal)))) &&
          !solver.unsatisfiable(and_exprt(remaining_steps, progress)))
        {
          lexicographic_progress.push_back(and_exprt(equal_prefix, progress));
          equal_prefix = conjunction(equal_prefix, equal);
          remaining_steps = conjunction(steps, equal_prefix);
          tuple_complete = solver.unsatisfiable(remaining_steps);
          if(tuple_complete)
          {
            const auto rank = disjunction(lexicographic_progress);
            proof =
              check_family({{rank, rank}}, space, solver, check_transitivity);
            if(proof)
              return true;
          }
        }
      }
      for(std::size_t i = 0; i < exact.size() && !expired(); ++i)
        if(solver.unsatisfiable(and_exprt(exact[i], not_exprt(progress))))
        {
          const auto ranked =
            ranked_clause(loop, *paths[i], space, exact[i], progress);
          search.add(exact[i], {ranked.widened, progress});
        }
    }
    return false;
  };
  std::vector<ranked_loop_relationt> family;
  bool revised = false;
  bool revised_proof = false;
  // Try repair and selection once per depth, before a large Cartesian
  // product can consume the deadline. Reserve time for further ranks.
  const auto revise = [&]
  {
    revised = true;
    const auto now = std::chrono::steady_clock::now();
    if(now >= deadline)
      return;
    // The SAT backend stops launching speculative queries one second
    // before their deadline. Allow 250 ms to launch, plus that margin.
    const auto limit =
      std::min(deadline, now + std::chrono::milliseconds(1250));
    proof = search.repair(limit);
    if(!proof)
      proof = search.select(steps, limit);
    revised_proof = proof.has_value();
  };
  // Keep the candidate lists and the set of checked families across
  // depths. A larger product can insert new choices before an old one,
  // so count only previously untested combinations against the budget.
  constexpr std::size_t initial_budget = 32;
  constexpr std::size_t expression_batch = 16;
  constexpr std::size_t family_batch = 16;
  constexpr auto slice = std::chrono::milliseconds(250);
  using clockt = std::chrono::steady_clock;
  family_batchest batches;
  bool newest = false;
  std::size_t remaining = 0;
  auto family_limit = deadline;
  const auto stopped = [&]
  { return proof || remaining == 0 || clockt::now() >= family_limit; };
  const auto check = [&]
  {
    const auto before = search.tried.size();
    proof = search.check(family, !revised);
    if(search.tried.size() != before)
      --remaining;
    if(!proof && !revised && search.failures.size() >= 4)
      revise();
  };
  // A short depth-first prefix varies mostly the last paths. First try
  // changing one path at a time in the initial generalized family so a
  // useful widening on an early path also gets a chance.
  const auto vary_one_path = [&]
  {
    for(const auto &step : exact)
    {
      const auto entry = search.generalized.find(step);
      if(entry == search.generalized.end())
      {
        family.clear();
        return;
      }
      family.push_back(entry->second);
    }
    for(std::size_t i = 0; i < family.size() && !stopped(); ++i)
    {
      const auto original = family[i];
      for(const auto &candidate : *candidates[i])
      {
        if(stopped())
          break;
        family[i] = candidate;
        check();
      }
      family[i] = original;
    }
    family.clear();
  };
  // Keep indices, never references into the growing candidate vectors.
  // Only previously unchecked families consume a slot.
  const auto try_families = [&](bool initial)
  {
    std::vector<std::size_t> sizes;
    for(const auto *path : candidates)
      sizes.push_back(path->size());
    batches.update(sizes);
    remaining = initial ? initial_budget : family_batch;
    family_limit =
      initial ? deadline : std::min(deadline, clockt::now() + slice);
    if(initial && !search.generalized.empty())
      vary_one_path();
    while(!stopped())
    {
      const auto indices = batches.next(newest);
      if(!indices)
        return false;
      family.clear();
      for(std::size_t i = 0; i < indices->size(); ++i)
        family.push_back((*candidates[i])[(*indices)[i]]);
      const auto before = remaining;
      check();
      if(remaining != before)
        newest = !newest;
    }
    return true;
  };

  // The enumerator retains its position while we check families. Keep
  // repair and selection on their own once-per-depth schedule.
  bool initial = true;
  std::size_t terms = 0;
  auto expression_limit = deadline;
  const auto interleave = [&](const exprt &term)
  {
    if(visit(term))
      return true;
    if(
      !initial &&
      (++terms >= expression_batch || clockt::now() >= expression_limit))
    {
      try_families(false);
      terms = 0;
      expression_limit = clockt::now() + slice;
    }
    return proof.has_value();
  };
  const auto finish_layer = [&]
  {
    if(initial || terms != 0)
      try_families(initial);
    if(!proof && !revised)
      revise();
    revised = false;
    initial = false;
    terms = 0;
    expression_limit = clockt::now() + slice;
    return proof.has_value();
  };
  enumerate_rank_terms(loop, space, solver, deadline, interleave, finish_layer);
  // Drain deferred combinations if the expression grammar saturates.
  while(!proof && !expired() && try_families(false))
  {
  }
  if(!proof && !revised && !search.failures.empty())
    revise();
  if(proof && !revised_proof)
    proof->strategy = "iterative-ranking";
  return proof;
}

rank_search_resultt initial_round(ranking_searcht &search)
{
  const auto &loop = search.loop;
  const auto &space = search.space;
  const auto &solver = search.solver;
  const auto &options = search.options;
  const bool check_transitivity = search.check_transitivity;
  std::optional<exprt> unranked;
  exprt::operandst paths;
  for(const auto &path : loop.paths)
    paths.push_back(space.exact_step(path));
  const auto steps = disjunction(paths);

  // The path search invokes this before repair. If path ranking failed
  // earlier, try it here as well, at most once for this loop model.
  bool tried_global_pair = false;
  const auto try_global_pair = [&]() -> std::optional<affluence_certificatet>
  {
    if(tried_global_pair)
      return {};
    tried_global_pair = true;
    return try_global_rank_pairs(
      loop, solver, space, steps, check_transitivity, options);
  };
  if(auto proof = try_path_ranks(search, nullptr, unranked, try_global_pair))
    return {std::move(proof), {}, false};
  if(auto proof = try_global_pair())
    return {std::move(proof), {}, false};

  if(unranked)
  {
    // Every strict rank rejects an identity transition. A model witness
    // may be unreachable, so the caller can try a verified invariant.
    exprt::operandst identity{steps};
    for(const auto &v : loop.variables)
      identity.emplace_back(equal_exprt(v, space.post_value(v)));
    if(!solver.unsatisfiable(conjunction(identity)))
      return {{}, {}, true};
  }
  if(options.path_rank_refinement)
  {
    const path_ranking_synthesist extended(
      loop, space, solver, options.lexicographic);
    if(auto progress = extended.find_progress(steps))
      if(
        auto proof = check_family(
          {{*progress, *progress}}, space, solver, check_transitivity))
      {
        proof->strategy = "global-derived-rank";
        return {std::move(proof), {}, false};
      }
    if(unranked)
      if(
        auto proof =
          try_path_ranks(search, &extended, unranked, try_global_pair))
        return {std::move(proof), {}, false};
  }
  if(auto proof = search.select(steps, options.iterative_rank_deadline))
    return {std::move(proof), {}, false};
  return {{}, std::move(unranked), false};
}

/// Both failed closure checks admit a missing shortcut. Search all such
/// triples over exact steps, since an arbitrary single witness may be
/// reachable and widened clauses may introduce artificial compositions.
exprt missing_shortcuts(
  const single_loop_modelt &model,
  const loop_relation_spacet &space)
{
  exprt::operandst steps;
  for(const auto &path : model.paths)
    steps.push_back(space.exact_step(path));
  const auto exact = disjunction(steps);
  return and_exprt(
    exact,
    space.on_middle_and_last(exact),
    not_exprt(space.on_first_and_last(exact)));
}

/// A useful predicate excludes some blocked state, holds on every arrival,
/// and is preserved by every exact back edge under the facts proved so far.
bool refine_blocker(
  single_loop_modelt &model,
  const affluence_obligationst &solver,
  const exprt &blocker,
  rank_deadlinet deadline,
  exprt &invariant,
  bool composition = false)
{
  const loop_relation_spacet space(model.variables);
  const auto expired = [&]
  { return std::chrono::steady_clock::now() >= deadline; };
  affluence_obligationst::modelt witness;
  if(solver.unsatisfiable(blocker, &witness))
    return false;
  const auto excludes_blocked_state = [&](const exprt &candidate)
  {
    // Each composed step starts at a loop head, so a proved invariant
    // can exclude either the first or the intermediate state.
    auto required = composition
                      ? conjunction(candidate, space.post_value(candidate))
                      : candidate;
    return !solver.unsatisfiable(and_exprt(blocker, not_exprt(required)));
  };
  const auto try_fact = [&](const exprt &candidate)
  {
    if(
      expired() || !excludes_blocked_state(candidate) ||
      !apply_ranking_invariant(model, candidate, solver))
      return false;
    invariant = conjunction(invariant, candidate);
    return true;
  };
  // Different state variables often have the same model value.
  std::set<exprt> bounds;
  for(const auto &value : witness)
    bounds.insert(value.second);
  const auto visit = [&](const exprt &term)
  {
    const auto zero = from_integer(0, term.type());
    if(
      try_fact(equal_exprt(term, zero)) || try_fact(notequal_exprt(term, zero)))
      return true;
    for(const auto &bound : bounds)
      if(bound.type() == term.type())
        for(const auto &order : {ID_lt, ID_le, ID_gt, ID_ge})
          if(try_fact(binary_relation_exprt(term, order, bound)))
            return true;
    return false;
  };
  return enumerate_rank_terms(
    model, space, solver, deadline, visit, [] { return false; });
}
} // namespace

affluence_certificatet prove_by_affluence(
  const single_loop_modelt &loop,
  const affluence_obligationst &solver,
  bool check_transitivity,
  affluence_search_optionst options)
{
  if(loop.repeated_head_state)
    throw affluence_inconclusivet(
      "reachable cycle, confirmed by concrete replay");

  auto model = loop;
  const loop_relation_spacet space(model.variables);
  exprt invariant = true_exprt();
  const auto deadline = options.iterative_rank_deadline;
  const auto expired = [&]
  { return deadline && std::chrono::steady_clock::now() >= *deadline; };
  const auto complete = [&](affluence_certificatet proof)
  {
    proof.ranking_invariant = invariant;
    return proof;
  };

  bool tried_guard_facts = false;
  // A failed rank or composition can also be repaired by a better rank.
  // Reserve most of the remaining budget for that alternative.
  std::optional<rank_deadlinet> refinement_deadline;
  while(true)
  {
    auto [blocker, reason] = arithmetic_blocker(model, solver);
    const bool arithmetic_blocked = !reason.empty();
    if(!arithmetic_blocked)
    {
      if(expired())
        throw affluence_timeoutt("before ranking search");
      ranking_searcht search(model, solver, space, check_transitivity, options);
      auto result = initial_round(search);
      if(result.proof)
        return complete(std::move(*result.proof));

      if(!result.modeled_self_loop)
      {
        reason = result.unranked
                   ? "no rank found for a feasible path"
                   : (solver.transitive_only
                        ? "no transitive union for the candidate families"
                        : "no affluent ordering for the candidate families");
        if(
          deadline && options.path_rank_refinement &&
          model.ranking_entry_states)
        {
          const auto now = std::chrono::steady_clock::now();
          if(!refinement_deadline)
            refinement_deadline = std::min(
              now + std::chrono::seconds(1), now + (*deadline - now) / 8);
          if(now < *refinement_deadline)
          {
            const auto target = result.unranked
                                  ? *result.unranked
                                  : missing_shortcuts(model, space);
            if(
              refine_blocker(
                model,
                solver,
                target,
                *refinement_deadline,
                invariant,
                !result.unranked))
            {
              ++solver.failure_refinements;
              continue; // Recompute ranks, coverage and closure from scratch.
            }
          }
        }
        if(deadline && !expired())
          if(auto proof = deepen_ranking(search, *deadline))
            return complete(std::move(*proof));
        if(expired())
          throw affluence_timeoutt(reason);
        throw affluence_inconclusivet(reason);
      }

      exprt::operandst steps;
      for(const auto &path : model.paths)
        steps.push_back(space.exact_step(path));
      exprt::operandst identity{disjunction(steps)};
      for(const auto &variable : model.variables)
        identity.emplace_back(equal_exprt(variable, space.post_value(variable)));
      blocker = conjunction(identity);
      reason = "modeled self-loop, reachability unconfirmed";
    }

    if(expired())
      throw affluence_timeoutt(reason);
    if(!options.path_rank_refinement || !model.ranking_entry_states)
      throw affluence_inconclusivet(reason);

    if(!deadline && arithmetic_blocked)
      throw affluence_inconclusivet(reason);

    if(!tried_guard_facts)
    {
      tried_guard_facts = true;
      const auto facts = refine_ranking_invariant(model, solver);
      if(!facts.is_true())
      {
        invariant = conjunction(invariant, facts);
        continue;
      }
    }

    if(!deadline)
      throw affluence_inconclusivet(reason);

    if(refine_blocker(model, solver, blocker, *deadline, invariant))
      continue;
    if(expired())
      throw affluence_timeoutt(reason);
    throw affluence_inconclusivet(reason);
  }
}
