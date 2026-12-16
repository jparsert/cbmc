// The first two paths alternate and decrease x. The last path resets x
// and decreases y, so x ranks the component but not the complete loop.
void scalar(unsigned char x, unsigned char y, unsigned char mode)
{
  while(x && y)
  {
    if(mode == 0)
    {
      --x;
      mode = 1;
    }
    else if(mode == 1)
    {
      --x;
      mode = 0;
    }
    else
    {
      x = 20;
      --y;
    }
  }
}

// The first two paths need (x,y). The independent third path can
// increase x, so this pair is not a rank for the whole loop.
void local_lex(unsigned char x, unsigned char y, unsigned char mode)
{
  while(x)
  {
    if(mode == 0)
    {
      if(y)
        --y;
      else
      {
        --x;
        y = 20;
      }
    }
    else if(y)
    {
      --y;
      x = 20;
    }
    else
      return;
  }
}

// Both paths decrease locally in opposite directions, but their union
// contains the cycle 1 -> 2 -> 1. No merged rank can be sound.
void cycle(unsigned char x)
{
  while(x == 1 || x == 2)
    if(x == 1)
      ++x;
    else
      --x;
}

// Two cycles of precedence constraints share the first two paths.
// The mode values do not repeat along the concrete execution.
void shared_edge(unsigned char x)
{
  for(;;)
    if(x == 5 || x == 9 || x == 13)
      x -= 3;
    else if(x == 2 || x == 6 || x == 10)
      ++x;
    else if(x == 3)
      x = 9;
    else if(x == 7)
      x = 13;
    else
      return;
}

// Neither coordinate is monotone. The guard keeps the byte sum in range.
void sum_rank(unsigned char x, unsigned char y)
{
  while(x >= 2 && y >= 2 && x + y <= 200)
  {
    if(x >= y)
    {
      x -= 2;
      ++y;
    }
    else
    {
      ++x;
      y -= 2;
    }
  }
}

// The gap x-y decreases, although both variables can move either way.
void difference(unsigned char x, unsigned char y)
{
  while(y && x > y + 1 && x < 200)
  {
    if(x >= 100)
    {
      x -= 2;
      --y;
    }
    else
    {
      ++x;
      y += 2;
    }
  }
}

// The sum decreases on the first branch and ties on the second, where x increases.
void lex_sum(unsigned char x, unsigned char y)
{
  while((x == 4 && y == 2) || (x == 2 && y == 3) || (x == 3 && y == 2))
  {
    if(x >= y)
    {
      x -= 2;
      ++y;
    }
    else
    {
      ++x;
      --y;
    }
  }
}
