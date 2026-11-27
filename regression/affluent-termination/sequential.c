void run(unsigned x, unsigned y)
{
  while(x != 0)
  {
    y = x;
    x = y; // Sequential assignments leave x unchanged.
  }
}
