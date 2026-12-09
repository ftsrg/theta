extern void abort(void);
void reach_error() {}
void __VERIFIER_assert(int cond) { if (!(cond)) { ERROR: { reach_error(); abort(); } } }

int main() {
  int s = 0;
  int x = 0;
  for (;;) {
    if (x < 2) {
      s = s + 2;
    }
    x = x + 1;
    __VERIFIER_assert(s == 2 * x || s == 0);
  }
  return 0;
}
