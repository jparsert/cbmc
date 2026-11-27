// Neither coordinate decreases on every step, but their sum falls by one.
void run(unsigned x, unsigned y)
{
  unsigned old_x;
  while(x > 0 && x < 100 && y < 100)
  {
    old_x = x;
    x = y;
    y = old_x - 1;
  }
}
