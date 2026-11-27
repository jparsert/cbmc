// SV-COMP Sunset loop. Input 25 repeats 25 -> 29 -> 28 -> 27 -> 26 -> 25.
void run(int i)
{
  while(i > 10)
  {
    if(i == 25)
      i = 30;
    if(i <= 30)
      --i;
    else
      i = 20;
  }
}
