extern unsigned __VERIFIER_nondet_uint(void);

void run(unsigned x, unsigned y)
{
  while(x > 0 && y > 0)
  {
    y = __VERIFIER_nondet_uint();
    --x;
  }
}
