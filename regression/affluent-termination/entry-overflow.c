#include <limits.h>
void run(int stop)
{
  int x = INT_MAX;
  while(x > 0)
  {
    ++x;
    if(stop)
      break;
  }
}
