#include "symbolic_shortcuts.h"

#include <util/expr_util.h>

#include <set>

std::vector<ranked_loop_relationt> symbolic_shortcuts(
  const single_loop_modelt &loop,
  const loop_relation_spacet &space,
  const affluence_obligationst &solver,
  const std::vector<ranked_loop_relationt> &family,
  const affluence_obligationst::modelt &witness,
  std::size_t limit)
{
  replace_symbolt values;
  for(const auto &entry : witness)
    values.set(entry.first, entry.second);
  const auto holds = [&](exprt condition)
  {
    values(condition);
    return solver.simplify(std::move(condition)).is_true();
  };

  std::vector<ranked_loop_relationt> result;
  std::set<exprt> seen;
  for(const auto &first : loop.paths)
  {
    if(!holds(space.exact_step(first)))
      continue;
    for(const auto &second : loop.paths)
    {
      auto endpoint = space.exact_step(second);
      if(!holds(space.on_middle_and_last(endpoint)))
        continue;

      // Substitute simultaneous first-path updates into the second guard
      // and RHSs. Its post-state symbols now denote the shortcut endpoint.
      first.updates(endpoint);
      endpoint = solver.simplify(and_exprt(first.guard, endpoint));
      if(has_subexpr(endpoint, ID_side_effect))
        continue;

      for(const auto &ranked : family)
      {
        // Require strict progress on every proposed pair by construction,
        // and require the actual failed endpoints to belong to the clause.
        auto clause = solver.simplify(and_exprt(endpoint, ranked.progress));
        if(
          !holds(space.on_first_and_last(clause)) ||
          !seen.insert(clause).second)
          continue;
        result.push_back({std::move(clause), ranked.progress});
        if(result.size() == limit)
          return result;
      }
    }
  }
  return result;
}
