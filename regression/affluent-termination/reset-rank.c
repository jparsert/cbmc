void run(unsigned x, unsigned y)
{
  while(x && y)
    if(x > y) { x = y; y = x + 5; }
    else --y;
}
