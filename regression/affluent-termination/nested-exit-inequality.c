// The inner exit gives r < y. Copying r into y decreases the outer rank.
void run(unsigned x, unsigned y)
{
  while(y > 0)
  {
    unsigned r = x;
    while(r >= y)
      r -= y;
    x = y;
    y = r;
  }
}

// At x == y == 1 the early break leaves the outer state unchanged.
void early_break(unsigned x, unsigned y)
{
  while(y > 0)
  {
    unsigned r = x;
    while(r >= y)
    {
      if(r == y)
        break;
      r -= y;
    }
    x = y;
    y = r;
  }
}

// The exit bound on r no longer holds after r is overwritten.
void overwritten(unsigned x, unsigned y)
{
  while(y > 0)
  {
    unsigned r = x;
    while(r >= y)
      r -= y;
    r = y;
    y = r;
  }
}

// A non-strict exit fact (r <= y) allows equality and gives no strict rank.
void non_strict(unsigned x, unsigned y)
{
  while(y > 0)
  {
    unsigned r = x;
    while(y < r)
      --r;
    y = r;
  }
}

// Reversed operand order. The verified exit r > x ranks the outer increase.
void ascending(unsigned x, unsigned r)
{
  while(x < 100)
  {
    while(x >= r)
      ++r;
    x = r;
  }
}
