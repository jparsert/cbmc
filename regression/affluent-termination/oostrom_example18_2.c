// Example 18(2), natural-number restriction to machine integers.
// The shift represents 2^x + y only when shift and sum are representable.
void run(unsigned x, unsigned y)
{
  while(x > 0 && y > 0)
  {
    if(x > y)
    {
      unsigned old_x = x;
      x = y;
      y = (1u << old_x) + y;
    }
    else
      --y;
  }
}
