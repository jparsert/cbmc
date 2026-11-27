// Choosing 1 in the first iteration admits a stuttering second iteration.
extern unsigned __VERIFIER_nondet_uint(void);

void run(void)
{
  unsigned x = 2;
  unsigned choice = 0;
  while(x > 0)
    if(choice == 0)
    {
      choice = __VERIFIER_nondet_uint();
      --x;
    }
}
