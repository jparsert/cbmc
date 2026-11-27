void run(int x)
{
  while(x != 0 && x >= -10)
    if(x > 10)
      --x;
    else if(x > 0)
      x = -x;
    else
      x = -(x + 1);
}
