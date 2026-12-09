void run(unsigned x, int distance)
{
  while(x != 0)
  {
    x <<= distance;
    if(x != 0)
      break;
  }
}
