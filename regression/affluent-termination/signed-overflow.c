#include <limits.h>

void run(int x)
{
  while(x >= 0)
  {
    if(x == INT_MAX)
      x = INT_MAX + (x != 0); // A wraparound exit would require signed overflow.
    else
      ++x;
  }
}
