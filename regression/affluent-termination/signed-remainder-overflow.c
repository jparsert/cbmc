#include <limits.h>

void run(int x, int divisor)
{
  while(x == INT_MIN && divisor == -1)
    x %= divisor;
}
