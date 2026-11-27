void run(unsigned x, unsigned divisor)
{
  while(x > 0 && divisor > 1)
    x /= divisor;
}
