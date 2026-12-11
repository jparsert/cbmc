// Author: OpenAI Codex
/// \file Verify initiation, preservation and exit facts for inner loops.

#include <limits.h>

void equal_counters(int x, int y)
{
  while(x == y && x > 0)
  {
    while(y > 0)
    {
      --x;
      --y;
    }
  }
}

void entry_bypass(int x, int y, int bypass)
{
  while(x > 0)
  {
    if(!bypass && x != y)
      return;
    if(bypass)
      x = INT_MIN;
    while(y > 0)
    {
      --x;
      --y;
    }
  }
}

void non_inductive(int x, int y)
{
  while(x == y && x > 0)
  {
    while(y > 0)
    {
      x -= 2;
      --y;
    }
  }
}

// A weak bound y >= 0 admits a spurious fixed point at zero.
void double_positive(int x)
{
  while(x >= 0 && x <= INT_MAX / 2)
  {
    int y = 1;
    while(y < x)
      y *= 2;
    --x;
  }
}
