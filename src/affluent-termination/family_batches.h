/// \file Lazy enumeration of combinations of append-only candidate lists.

#ifndef CPROVER_AFFLUENT_TERMINATION_FAMILY_BATCHES_H
#define CPROVER_AFFLUENT_TERMINATION_FAMILY_BATCHES_H

#include <algorithm>
#include <cstddef>
#include <deque>
#include <optional>
#include <vector>

class family_batchest
{
  using indicest = std::vector<std::size_t>;

  // Partition the difference of two Cartesian products by the first
  // path using a new candidate. Earlier paths use old candidates only,
  // later paths use any candidate. No product sizes need to be computed.
  struct cursort
  {
    indicest old_sizes, sizes, indices;
    std::size_t first_new = 0;

    bool start_partition()
    {
      while(first_new < sizes.size())
      {
        if(old_sizes[first_new] < sizes[first_new])
        {
          indices[first_new] = old_sizes[first_new];
          return true;
        }
        ++first_new;
      }
      return false;
    }

    bool advance()
    {
      for(std::size_t i = indices.size(); i-- > 0;)
      {
        const auto bound = i < first_new ? old_sizes[i] : sizes[i];
        if(++indices[i] < bound)
          return true;
        indices[i] = i == first_new ? old_sizes[i] : 0;
      }
      indices[first_new] = 0;
      // If this path was previously empty, no later path can be first.
      if(old_sizes[first_new] == 0)
        return false;
      ++first_new;
      return start_partition();
    }
  };

  indicest sizes;
  std::deque<cursort> pending;

public:
  void update(const indicest &current)
  {
    if(
      current == sizes ||
      std::find(current.begin(), current.end(), 0) != current.end())
      return;
    if(sizes.empty())
      sizes.resize(current.size());
    pending.push_back({sizes, current, indicest(current.size())});
    pending.back().start_partition();
    sizes = current;
  }

  // Alternating ends shares work between old and recent candidates.
  std::optional<indicest> next(bool newest)
  {
    if(pending.empty())
      return {};
    auto &cursor = newest ? pending.back() : pending.front();
    auto result = cursor.indices;
    if(!cursor.advance())
    {
      if(newest)
        pending.pop_back();
      else
        pending.pop_front();
    }
    return result;
  }
};

#endif
