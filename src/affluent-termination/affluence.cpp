// Author: OpenAI Codex
/// \file
/// Check local ranks, coverage, and ordered composition.

#include "affluence.h"

#include <util/arith_tools.h>

#include <algorithm>
#include <map>
#include <set>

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

/// Pick the first variable and direction that rank the entire path.
std::optional<scalar_rankt> find_rank(
  const std::vector<symbol_exprt> &variables,
  const exprt &exact,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver)
{
  for(std::size_t i = 0; i < variables.size(); ++i)
  {
    const auto &type = variables[i].type().id();
    if(type != ID_signedbv && type != ID_unsignedbv)
      continue;
    for(bool increasing : {false, true})
    {
      const scalar_rankt candidate{i, increasing};
      if(
        solver.unsatisfiable(
          and_exprt(exact, not_exprt(space.strict_progress(candidate)))))
        return candidate;
    }
  }
  return {};
}

std::optional<std::vector<ranked_patht>> rank_paths(
  const single_loop_modelt &loop,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  bool generalize)
{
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
        const auto rank =
          find_rank(loop.variables, disjunction(entry.second), space, solver))
        source_ranks.emplace(entry.first, *rank);

  for(auto &step : feasible)
  {
    const auto &path = *step.first;
    auto &exact = step.second;
    const auto shared = path.cutpoint_edge
                          ? source_ranks.find(path.cutpoint_edge->first)
                          : source_ranks.end();
    const auto rank = shared != source_ranks.end()
                        ? std::optional<scalar_rankt>(shared->second)
                        : find_rank(loop.variables, exact, space, solver);
    if(!rank)
    {
      auto progress = solver.synthesize_progress(exact, loop.variables, space);
      if(!progress)
        return {};
      result.push_back(
        {exact, *progress, *progress, exact, path.cutpoint_edge});
      result.back().widened = conjunction(
        control_edge(loop.control_location, result.back(), space), *progress);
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
  std::vector<modelt> *cycle = nullptr)
{
  std::vector<exprt> family;
  for(const auto &candidate : candidates)
    family.push_back(candidate.clause);
  const auto is_transitive = [&]
  {
    const exprt u = disjunction(family);
    return solver.unsatisfiable(and_exprt(
      u, space.on_middle_and_last(u), not_exprt(space.on_first_and_last(u))));
  };

  if(solver.transitive_only)
  {
    // A transitive union satisfies the affluence condition in every order.
    if(!is_transitive())
      return {};
    return affluence_certificatet{candidates, true};
  }

  composition_cachet local_cache;
  auto ordering = affluent_order(
    family, space, solver, shared_cache ? *shared_cache : local_cache);
  if(!ordering.order)
  {
    if(cycle)
      *cycle = std::move(ordering.cycle);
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

static std::optional<affluence_certificatet> try_path_ranks(
  const single_loop_modelt &loop,
  const affluence_obligationst &solver,
  bool check_transitivity,
  affluence_search_optionst options)
{
  if(
    !loop.zero_divisor_cases.empty() &&
    !solver.unsatisfiable(disjunction(loop.zero_divisor_cases)))
    throw affluence_inconclusivet("possible division or remainder by zero");

  if(!loop.reachable_overflow_location.empty())
    throw affluence_inconclusivet(
      "reachable signed overflow, confirmed by concrete replay at " +
      loop.reachable_overflow_location);
  if(
    !loop.overflow_cases.empty() &&
    !solver.unsatisfiable(disjunction(loop.overflow_cases)))
    throw affluence_inconclusivet(
      "possible signed overflow in the loop model, reachability unconfirmed");

  const loop_relation_spacet space(loop.variables);
  const auto ranked =
    rank_paths(loop, space, solver, options.path_generalization);
  if(!ranked)
    return {};
  const auto &paths = *ranked;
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
    if(auto proof = check_family(grouped, space, solver, check_transitivity))
      return *proof;
  }
  for(const auto &path : paths)
    family.push_back({path.exact, path.progress});

  composition_cachet cache;
  for(const auto &path : paths)
  {
    cache.record_superset(path.exact, path.widened);
    cache.record_superset(path.exact, path.generalized);
    if(options.path_generalization && path.generalized != path.exact)
      cache.record_superset(path.widened, path.generalized);
  }
  using failed_familyt =
    std::pair<std::vector<ranked_loop_relationt>, std::vector<modelt>>;
  std::vector<failed_familyt> failed_families;
  const auto check = [&]()
  {
    std::vector<modelt> cycle;
    auto proof =
      check_family(family, space, solver, check_transitivity, &cache, &cycle);
    if(options.shortcut_repair && !cycle.empty())
      failed_families.emplace_back(family, std::move(cycle));
    return proof;
  };

  if(auto proof = check())
    return *proof;
  for(std::size_t i = 0; i < paths.size(); ++i)
  {
    family[i].clause = paths[i].widened;
    if(auto proof = check())
      return *proof;
    family[i].clause = paths[i].exact;
  }
  for(std::size_t i = 0; i < paths.size(); ++i)
    family[i].clause = paths[i].widened;
  if(auto proof = check())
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
  }
  if(auto proof = check())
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
      if(auto proof = check())
        return *proof;
      family[i].clause = paths[i].exact;
    }
    for(std::size_t i = 0; i < paths.size(); ++i)
      family[i].clause = paths[i].generalized;
    if(auto proof = check())
      return proof;
  }
  // Keep the existing family search first and bound extra synthesis work.
  std::size_t remaining = 4;
  for(const auto &failed : failed_families)
    if(
      auto proof = repair_family(
        failed.first,
        failed.second,
        space,
        solver,
        check_transitivity,
        cache,
        remaining))
      return proof;
  return {};
}

// Both clauses carry a strict finite-width rank. The weaker primary
// comparison on the secondary clause allows either clause to cover a step.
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
  // Using non-strict progress here gives the same union as the usual
  // lexicographic comparison with equality in the second clause.
  const and_exprt guarded(
    second,
    binary_relation_exprt(next, primary_increasing ? ID_ge : ID_le, primary));
  if(!solver.unsatisfiable(
       and_exprt(steps, not_exprt(or_exprt(first, guarded)))))
    return {};
  return check_family(
    {{first, first}, {guarded, second}}, space, solver, check_transitivity);
}

affluence_certificatet prove_by_affluence(
  const single_loop_modelt &loop,
  const affluence_obligationst &solver,
  bool check_transitivity,
  affluence_search_optionst options)
{
  if(auto proof = try_path_ranks(loop, solver, check_transitivity, options))
    return *proof;

  const loop_relation_spacet space(loop.variables);
  exprt::operandst paths;
  for(const auto &path : loop.paths)
    paths.push_back(space.exact_step(path));
  const exprt steps = disjunction(paths);
  // Scalar pairs need no compound expression templates. Try independently
  // chosen directions because a reset can accompany progress in either order.
  if(options.lexicographic && loop.variables.size() <= 8)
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

  if(options.ranking_templates && loop.variables.size() <= 8)
    for(const auto &primary : ranking_template_terms(loop.variables))
      for(const auto &secondary : loop.variables)
        if(secondary.type() == primary.type())
          if(
            auto proof = check_rank_pair(
              steps, primary, secondary, space, solver, check_transitivity))
            return *proof;

  throw affluence_inconclusivet(
    "no affluent ordering for the candidate families");
}
