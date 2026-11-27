// Example 11: a=0, b=1, c=2, a'=3; choice selects a rewrite rule.
extern unsigned __VERIFIER_nondet_uint(void);
void run(unsigned char state, unsigned choice)
{
  while(1)
  {
    choice = __VERIFIER_nondet_uint();
    if(state == 0 && choice == 0) state = 1;
    else if(state == 1 && choice == 1) state = 2;
    else if(state == 0 && choice == 1) state = 3;
    else if(state == 3 && choice == 1) state = 3;
    else if(state == 3 && choice == 0) state = 0;
    else break;
  }
}
