static void spin(void)
{
  for(;;)
    ;
}

void run(unsigned x)
{
  while(x != 0)
    --x;
  spin();
}
