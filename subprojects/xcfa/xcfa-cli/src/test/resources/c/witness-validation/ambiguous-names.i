extern void abort(void);
extern int __VERIFIER_nondet_int(void);
void reach_error() { abort(); }
int decrease(int n) {
  if (n > 100) n = 100;
  return n - 1;
}
int main() {
  int n = 5;
  while (__VERIFIER_nondet_int()) {
    int m = decrease(__VERIFIER_nondet_int());
    if (m > n && n < 7) n++;
  }
  {
    int n = 0;
    while (n < 3) {
      n++;
    }
  }
  if (n < 5) reach_error();
  return 0;
}
