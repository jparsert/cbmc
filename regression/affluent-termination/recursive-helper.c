static void recurse(unsigned x)
{
  if(x)
    recurse(x);
}

void run(unsigned x)
{
  recurse(x);
}
