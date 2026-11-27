// Swapping 1 and 2 forever must defeat composite rankings.
void run(unsigned x, unsigned y)
{
  unsigned old_x;
  while(x > 0 && x < 100 && y < 100)
  {
    old_x = x;
    x = y;
    y = old_x;
  }
}
