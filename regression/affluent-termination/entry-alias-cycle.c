// A store through the pointer changes the loop variable before first entry.
void run(void)
{
  unsigned x = 0;
  unsigned *p = &x;
  *p = 1;
  while(x)
  {
  }
}
