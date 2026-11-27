void run(int x)
{
  while(x != 0)
    if(x > 0)
      x = -x;
    else
      x = -(x + 1);
}
