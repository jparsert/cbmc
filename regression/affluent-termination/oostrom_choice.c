// Example 18(1), natural-number transitions represented by unsigned values.
// Each iteration chooses independently between the two branches.
extern unsigned __VERIFIER_nondet_uint(void);
void run(unsigned x, unsigned y)
{
  while(x > 0 && y > 0)
  {
    if(__VERIFIER_nondet_uint())
    {
      y = x;
      --x;
    }
    else
    {
      unsigned old_x = x;
      x = y >= 2 ? y - 2 : 0;
      y = old_x + 1;
    }
  }
}
