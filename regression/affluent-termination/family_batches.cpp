/// Check that growing candidate lists never displace pending combinations.
#include <affluent-termination/family_batches.h>

#include <set>

int main()
{
  using indicest = std::vector<std::size_t>;
  family_batchest batches;
  batches.update({2, 0, 2});
  if(batches.next(false))
    return 1;

  batches.update({2, 2, 2});
  std::set<indicest> seen;
  for(unsigned i = 0; i < 4; ++i)
    seen.insert(batches.next(false).value());

  batches.update({3, 2, 3});
  const auto fresh = batches.next(true).value();
  const auto pending = batches.next(false).value();
  if((fresh[0] < 2 && fresh[2] < 2) || pending != indicest{1, 0, 0})
    return 2;
  seen.insert(fresh);
  seen.insert(pending);

  batches.update({3, 2, 3});
  batches.update({3, 4, 3});
  while(auto indices = batches.next(seen.size() % 2 == 0))
  {
    if(!seen.insert(*indices).second)
      return 3;
  }
  for(unsigned i = 0; i < 3; ++i)
    for(unsigned j = 0; j < 4; ++j)
      for(unsigned k = 0; k < 3; ++k)
        if(!seen.count({i, j, k}))
          return 4;
  return seen.size() == 36 ? 0 : 5;
}
