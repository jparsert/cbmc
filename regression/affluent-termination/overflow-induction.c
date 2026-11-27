#include <limits.h>

// The bad state 3 has predecessor 2, but 2 has no predecessor.
// Starting with x = 0, the loop never reaches either of them.
void run(unsigned n)
{
  int x = 0;
  int y = 0;
  while(n > 0 && y == 0)
  {
    if(x == 3)
      y = INT_MAX + x;
    else if(x == 2)
      x = 3;
    --n;
  }
}
