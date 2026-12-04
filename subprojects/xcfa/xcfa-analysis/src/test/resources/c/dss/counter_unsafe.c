extern void abort(void);
void reach_error() {}
void __VERIFIER_assert(int cond) { if (!(cond)) { ERROR: { reach_error(); abort(); } } }

int main() {
  int s = 0;
  for (;;) {
    __VERIFIER_assert(s != 3);
    s = s + 1;
  }
  return 0;
}
