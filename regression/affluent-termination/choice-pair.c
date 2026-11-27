// The second branch cycles (3,5) -> (4,4) -> (3,5).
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
      x = y - 1;
      y = old_x + 1;
    }
  }
}
