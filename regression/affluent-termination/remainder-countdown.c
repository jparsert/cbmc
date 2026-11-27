void run(int x, int divisor)
{
  while(divisor > 0 && x >= divisor)
    x %= divisor;
}
