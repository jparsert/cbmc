// Author: OpenAI Codex
/// \file Supporting invariants must hold initially and on every back edge.

void positive_counters(int x, int y)
{
  if(x > 0 && y > 0)
    while(x != y)
      if(x > y)
        x -= y;
      else
        y -= x;
}

void noninductive(int x, int y)
{
  if(x > 0 && y > 0)
    while(x != y)
      if(x > y)
        x -= y + 1;
      else
        y -= x + 1;
}

void becomes_stuck(unsigned x, unsigned y)
{
  if(x > 0 && y > 0)
    while(x > 0)
      if(y > 0)
        y = 0;
}
