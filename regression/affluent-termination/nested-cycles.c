// Author: OpenAI Codex
/// \file Each function diverges at a different loop depth.

#include <limits.h>

void inner_cycle(unsigned x)
{
  while(x > 0)
  {
    unsigned y = 1;
    while(y > 0)
      y = 3 - y;
    --x;
  }
}

void outer_cycle(unsigned x)
{
  while(x > 0)
  {
    unsigned y = x;
    while(y > 0)
      --y;
    x = y + 1;
  }
}

void invalidated_guard(int x, int y)
{
  while(x > 0)
  {
    x = INT_MIN;
    while(y > 0)
      --y;
    --x;
  }
}

void early_exit_cycle(unsigned x)
{
  while(x > 0)
  {
    unsigned y = x;
    while(y > 0)
    {
      if(y == x)
        break;
      --y;
    }
    if(y == 0)
      --x;
  }
}
