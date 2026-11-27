void run(volatile unsigned x)
{
  while(x)
    --x;
}
