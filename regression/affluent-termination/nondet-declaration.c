extern unsigned nondet(void);

int main(void)
{
  unsigned x = nondet();
  unsigned y = nondet();
  while(x > 0 && y > 0)
  {
    y = nondet();
    --x;
  }
}
