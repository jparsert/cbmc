// Example 17: a=0, b=1, c=2, d=3. Fresh choice selects a module.
extern unsigned __VERIFIER_nondet_uint(void);
void run(unsigned char state)
{
  while(state <= 3)
  {
    unsigned choice = __VERIFIER_nondet_uint();
    if(choice == 0 && state == 1) state = 3;
    else if(choice == 1 && state == 2) state = 3;
    else if(choice == 1 && state == 3) state = 0;
    else if(choice == 1 && state == 0) state = 1;
    else if(choice == 2 && state == 0) state = 3;
    else if(choice == 2 && state == 1) state = 2;
    else break;
  }
}
