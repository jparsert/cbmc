#include "cycle_synthesis.h"

#include <util/expr_util.h>
#include <util/graph.h>

#include <algorithm>
#include <map>
#include <set>

precedence_cyclest analyze_precedence(
  std::size_t size,
  const std::vector<precedence_cyclest::edget> &edges)
{
  grapht<> graph;
  graph.resize(size);
  for(const auto &edge : edges)
    graph.add_edge(edge.first, edge.second);

  precedence_cyclest result;
  std::vector<std::size_t> component;
  result.components.resize(graph.SCCs(component));
  for(std::size_t i = 0; i < size; ++i)
    result.components[component[i]].push_back(i);

  // Sample one shortest return path per cyclic edge. Count a cycle only
  // once even when discovered from several of its edges.
  using edget = precedence_cyclest::edget;
  std::set<std::set<edget>> sampled;
  std::map<edget, std::size_t> score;
  for(const auto &edge : edges)
  {
    const auto from = edge.first, to = edge.second;
    if(component[from] != component[to])
      continue;
    result.repair_order.push_back(edge);
    grapht<>::patht path;
    graph.shortest_path(to, from, path);
    std::set<edget> cycle{edge};
    auto previous = to;
    for(auto next : path)
    {
      cycle.emplace(previous, next);
      previous = next;
    }
    if(sampled.insert(cycle).second)
      for(const auto &step : cycle)
        ++score[step];
  }
  std::stable_sort(
    result.repair_order.begin(),
    result.repair_order.end(),
    [&](const edget &a, const edget &b) { return score.at(a) > score.at(b); });
  return result;
}

namespace
{
// Only finite-width scalar orders are admitted. A tuple component must
// never move backwards on the steps tied by every preceding component.
std::optional<exprt> joint_rank(
  const exprt &steps,
  const single_loop_modelt &loop,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  bool lexicographic,
  std::size_t &budget)
{
  std::vector<binary_relation_exprt> terms;
  for(const auto &v : loop.variables)
    if(v.type().id() == ID_signedbv || v.type().id() == ID_unsignedbv)
      for(const auto &order : {ID_lt, ID_gt})
        terms.emplace_back(space.post_value(v), order, v);

  exprt prefix = true_exprt();
  exprt::operandst progress;
  // Preserve the cheap variable-only search. If it stalls, keep its
  // verified prefix and allow arithmetic terms to resolve the remaining ties.
  for(bool arithmetic : {false, true})
  {
    const auto first_new = arithmetic ? terms.size() : 0;
    if(arithmetic)
      for(const auto &term : solver.arithmetic_rank_terms(loop.variables))
        for(const auto &order : {ID_lt, ID_gt})
          terms.emplace_back(space.post_value(term), order, term);

    // Check new scalar ranks on the entire SCC, even with tuples disabled.
    for(std::size_t i = first_new; i < terms.size(); ++i)
    {
      if(!budget)
        return {};
      --budget;
      if(solver.unsatisfiable(and_exprt(steps, not_exprt(terms[i]))))
        return terms[i];
    }
    if(!lexicographic)
      continue;

    // Previous candidates already failed on this set of ties. Revisit
    // them only after another component has narrowed that set.
    auto start = first_new;
    while(start < terms.size())
    {
      const auto tied = conjunction(steps, prefix);
      bool extended = false;
      for(auto it = terms.begin() + start; it != terms.end(); ++it)
      {
        if(budget < 3)
          return {};
        budget -= 3;
        const equal_exprt equal(it->lhs(), it->rhs());
        if(
          !solver.unsatisfiable(
            and_exprt(tied, not_exprt(or_exprt(*it, equal)))) ||
          solver.unsatisfiable(and_exprt(tied, *it)))
          continue;

        progress.push_back(and_exprt(prefix, *it));
        prefix = conjunction(prefix, equal);
        terms.erase(it);
        start = 0;
        extended = true;
        // Check the exact tuple exported in the certificate on the whole
        // union. No witness or graph heuristic discharges this obligation.
        const auto rank = disjunction(progress);
        if(solver.unsatisfiable(and_exprt(steps, not_exprt(rank))))
          return rank;
        break;
      }
      if(!extended)
        break;
    }
  }
  return {};
}
} // namespace

std::optional<std::vector<ranked_loop_relationt>> rank_components(
  const std::vector<ranked_loop_relationt> &family,
  const precedence_cyclest &cycles,
  const single_loop_modelt &loop,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  bool lexicographic)
{
  std::vector<ranked_loop_relationt> merged;
  std::size_t budget = 96;
  for(const auto &component : cycles.components)
  {
    if(component.size() == 1)
    {
      merged.push_back(family.at(component.front()));
      continue;
    }
    exprt::operandst clauses;
    for(auto i : component)
      clauses.push_back(family.at(i).clause);
    const auto steps = disjunction(clauses);
    auto rank = joint_rank(steps, loop, space, solver, lexicographic, budget);
    if(!rank)
      return {};
    merged.push_back({steps, *rank});
  }
  return merged;
}
