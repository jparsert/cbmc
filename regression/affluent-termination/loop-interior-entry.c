// Jumping past the guard must not let the extractor assume a head visit.
void run(unsigned x, int enter)
{
  if(enter)
    goto body;
  while(x == 0)
  {
  body:
    if(x)
      return;
  }
}
