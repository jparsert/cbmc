// The first loop exits with x = 0, which makes the later loop stutter.
void run(unsigned x)
{
  while(x > 0)
    --x;
  while(x == 0)
  {
  }
}
