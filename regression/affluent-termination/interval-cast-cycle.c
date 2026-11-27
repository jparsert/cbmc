// A narrowed comparison constrains the low byte only. With x == 256
// the cast is zero and the loop stutters.
void run(unsigned x)
{
  if((unsigned char)x == 0)
    while(x)
    {
    }
}
