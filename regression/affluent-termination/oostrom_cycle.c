// Section 1: a -> b and b -> a. Both individual relations terminate.
void run(unsigned char state)
{
  while(state == 0 || state == 1)
  {
    if(state == 0)
      state = 1;
    else
      state = 0;
  }
}
