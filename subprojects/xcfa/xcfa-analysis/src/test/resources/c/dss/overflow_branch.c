// overflow_unsafe.c with the addition guarded against overflow
extern int __VERIFIER_nondet_int(void);
int main() {
  int x = __VERIFIER_nondet_int();
  if (x > 2147483640) {
    x = x - 10;
  } else if (x < 0) {
    x = 0;
  }
  if (x < 2147483600) {
    x = x + 10;
  }
  return 0;
}
