// Each active bit selects a countdown. Resetting the other counter
// prevents a single counter from ranking the entire loop.
extern unsigned char __VERIFIER_nondet_uchar(void);

void run(unsigned char mask, unsigned char x, unsigned char y)
{
  for(;;)
  {
    if(mask & 4u)
    {
      if(x)
      {
        --x;
        y = __VERIFIER_nondet_uchar();
      }
      else
        mask &= ~4u;
    }
    else if(mask & 32u)
    {
      if(y)
      {
        --y;
        x = __VERIFIER_nondet_uchar();
      }
      else
        mask &= ~32u;
    }
    else
      return;
  }
}
