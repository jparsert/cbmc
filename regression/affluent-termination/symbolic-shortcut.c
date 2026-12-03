// Every tag below 100 has the same 1 -> 4 -> 3 composition.
// Repairing one concrete pair of full states cannot cover all tags.
void run(unsigned x, unsigned tag)
{
  while(x > 0 && x < 6 && tag < 100)
  {
    if(x & 1u)
      x += 3;
    else
      --x;
  }
}
