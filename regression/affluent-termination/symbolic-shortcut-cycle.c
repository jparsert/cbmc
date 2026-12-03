// At tag zero, 1 -> 2 -> 1 repeats forever.
void run(unsigned x, unsigned tag)
{
  while(x > 0 && x < 6 && tag < 100)
  {
    if(x & 1u)
      ++x;
    else
      --x;
  }
}
