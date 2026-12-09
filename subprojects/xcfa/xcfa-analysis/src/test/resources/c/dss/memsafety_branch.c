// memsafety_branch_unsafe.c with every access in bounds
#include <stdlib.h>
extern int __VERIFIER_nondet_int(void);
int main() {
  int *p = (int *)malloc(2 * sizeof(int));
  if (!p) return 0;
  int c = __VERIFIER_nondet_int();
  if (c) {
    p[0] = 1;
  } else {
    p[1] = 2;
  }
  int y = p[c ? 1 : 0];
  free(p);
  return y;
}
