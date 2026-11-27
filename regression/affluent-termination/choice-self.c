// At (1,1) the first branch can stutter forever.
extern unsigned __VERIFIER_nondet_uint(void);
void run(unsigned x, unsigned y)
{
  while(x > 0 && y > 0)
  {
    if(__VERIFIER_nondet_uint())
    {
      y = x;
      x -= x != 1;
    }
    else
    {
      unsigned old_x = x;
      x = y >= 2 ? y - 2 : 0;
      y = old_x + 1;
    }
  }
}
