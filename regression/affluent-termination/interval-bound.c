// The reset can only occur once because the target is strictly positive.
void run(int x, int target)
{
  if(target > 0)
    while(x != target)
      if(x > target)
        x = 0;
      else
        ++x;
}
