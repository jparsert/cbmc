// The transitive closure needs one extra tagged edge, from 1 to 3.
void run(unsigned x, unsigned tag)
{
  while((x == 1 || x == 4) && tag < 100)
  {
    tag ^= 1u; // Both steps flip the tag; their shortcut preserves it.
    if(x == 1)
      x += 3;
    else
      --x;
  }
}
