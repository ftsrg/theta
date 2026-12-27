extern int __VERIFIER_nondet_int(void);
int decrease(int i) {
  int j = i - 1;
  return j;
}
int main() {
  int i = __VERIFIER_nondet_int();
  while (i > 0) {
    i = decrease(i);
  }
  return 0;
}
