// The secondary counter may reset when the primary counter increases.
void run(int i, int j, int m, int n)
{
  while(i < n)
    if(j < m)
      ++j;
    else
    {
      j = 0;
      ++i;
    }
}
