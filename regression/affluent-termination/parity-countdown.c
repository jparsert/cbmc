void run(unsigned x)
{
  while(x > 0 && x < 1000000)
    if(x & 1u)
      ++x;
    else
      x -= 2;
}
