// Author: OpenAI Codex
/// \file Inner-loop updates supply all the outer-loop progress.

void run(unsigned x, unsigned chunk)
{
  while(x > 0)
  {
    unsigned y = chunk | 1u;
    while(y > 0 && x > 0)
    {
      --y;
      --x;
    }
  }
}
