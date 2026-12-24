// __VERIFIER_assume(c) excludes the executions where c is 0, without a prototype from the program
extern void abort(void);
void reach_error() { abort(); }
extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_assume(int);

int main(void) {
  int x = __VERIFIER_nondet_int();
  __VERIFIER_assume(x > 5);
  if (x <= 5) reach_error();
  return 0;
}
