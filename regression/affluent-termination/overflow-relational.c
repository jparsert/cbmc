// The initial equality is preserved, so y > 0 whenever x > 0.
void run(int x)
{
  int y = x;
  while(x > 0)
  {
    --x;
    --y;
  }
}
