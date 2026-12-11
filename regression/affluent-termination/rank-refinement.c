// Author: OpenAI Codex
/// \file Check new ranks, path splits, and invariant-guided refinement.

void bit_rank(unsigned x)
{
  while(x & 1u)
    x ^= 3u;
}

void deeper_bit_rank(unsigned x)
{
  while(x & 4u)
    x ^= 12u;
}

void parity_rank(unsigned x)
{
  while(x > 0 && x < 4294967295u)
    if(x & 1u)
      ++x;
    else
      x -= 2u;
}

void split_sign(int x)
{
  while(x != 0)
    x = x < 0 ? x + 1 : x - 1;
}

void guard_distance(int x)
{
  while((x >= 0 ? x : -(x + 1)) != 0)
    x = x >= 0 ? x - 1 : x + 1;
}

void spurious_self_loop(unsigned x)
{
  unsigned y = x;
  while(x > 0)
    if(x == y)
    {
      --x;
      --y;
    }
}

void reachable_self_loop(unsigned x)
{
  unsigned y = x;
  while(x > 0)
    if(x == y)
      --x;
}

// Both cycles are infeasible because flag is nonzero on entry.
void failed_rank(int flag, unsigned x)
{
  if(flag == 0)
    return;
  while(x > 0)
  {
    if(flag == 0)
      x ^= 1u;
    else
      --x;
  }
}

void failed_composition(int flag, unsigned x)
{
  if(flag == 0)
    return;
  while(x > 0)
  {
    if(flag == 0 && x == 2)
      ++x;
    else
      --x;
  }
}
