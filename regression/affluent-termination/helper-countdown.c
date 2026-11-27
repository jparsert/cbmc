static unsigned decrement(unsigned x)
{
  return x - 1;
}

static unsigned step(unsigned x)
{
  return decrement(x);
}

void run(unsigned x)
{
  while(x > 0)
    x = step(x);
}
