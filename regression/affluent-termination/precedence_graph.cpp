#include <affluent-termination/cycle_synthesis.h>

#include <algorithm>
#include <cstdlib>

int main()
{
  // 0 -> 1 -> 2 -> 0 and 0 -> 1 -> 3 -> 0 share one edge.
  // The outgoing edge into the second SCC is irrelevant to repair.
  const auto graph = analyze_precedence(
    6, {{3, 0}, {2, 0}, {1, 2}, {1, 3}, {0, 1}, {3, 4}, {4, 5}, {5, 4}});
  auto components = graph.components;
  std::sort(components.begin(), components.end());
  if(components != std::vector<std::vector<std::size_t>>{{0, 1, 2, 3}, {4, 5}})
    return EXIT_FAILURE;
  using edget = precedence_cyclest::edget;
  const auto &order = graph.repair_order;
  if(
    order.size() != 7 || order.front() != edget{0, 1} ||
    std::find(order.begin(), order.end(), edget{3, 4}) != order.end())
    return EXIT_FAILURE;

  const auto dag = analyze_precedence(3, {{0, 1}, {1, 2}});
  return dag.components.size() == 3 && dag.repair_order.empty() ? EXIT_SUCCESS
                                                                : EXIT_FAILURE;
}
