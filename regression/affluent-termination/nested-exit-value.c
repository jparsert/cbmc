// Author: OpenAI Codex
/// \file The outer loop uses the value established by the inner exit guard.

void run(unsigned x)
{
  while(x > 0)
  {
    unsigned y = x;
    while(y > 0)
      --y;
    if(y == 0)
      --x;
  }
}
