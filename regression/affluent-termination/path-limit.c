// Five independent choices produce 32 syntactic back-edge paths.
void run(unsigned x, unsigned a, unsigned b, unsigned c, unsigned d, unsigned e)
{
  while(x > 0)
  {
    if(a) x -= 1; else x -= 2;
    if(b) x -= 1; else x -= 2;
    if(c) x -= 1; else x -= 2;
    if(d) x -= 1; else x -= 2;
    if(e) x -= 1; else x -= 2;
  }
}
