// Changing the even decrement from two to one makes 1 -> 2 -> 1 repeat.
void run(unsigned x)
{
  while(x > 0 && x < 1000000u)
    if(x & 1u)
      ++x;
    else
      --x;
}
