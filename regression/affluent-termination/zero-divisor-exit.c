void run(unsigned x, unsigned divisor)
{
  while(x > 0)
  {
    if(x == 1)
    {
      x /= divisor;
      return;
    }
    --x;
  }
}
