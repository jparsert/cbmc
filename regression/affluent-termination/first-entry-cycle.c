// The first step is feasible. A first-entry restriction applied at all
// later visits would lose the reachable self-loop at x == 2.
void run(void)
{
  unsigned x = 1;
  while(x)
    x = 2;
}
