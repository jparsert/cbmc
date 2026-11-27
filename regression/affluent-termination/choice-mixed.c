// At (3,4) choose A to reach (2,3), then B to return.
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
      if(old_x == 2 && x == 1) { x = 3; y = 4; }
      else y = old_x + 1;
    }
  }
}
