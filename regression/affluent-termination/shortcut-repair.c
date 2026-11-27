// The path 1 -> 4 -> 3 needs a shortcut for the selected affluent order.
void run(unsigned x)
{
  while(x > 0 && x < 6)
    if(x & 1u)
      x = x + 3;
    else
      x = x - 1;
}
