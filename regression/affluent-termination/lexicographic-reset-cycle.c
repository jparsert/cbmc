// Starting with i = j = 0 gives (0,0) -> (0,1) -> (1,0) -> (0,0).
void run(unsigned i, unsigned j)
{
  while(i < 2)
    if(i == 1)
      i = 0;
    else if(j == 0)
      ++j;
    else
    {
      j = 0;
      ++i;
    }
}
