// The out-of-bounds read is after a branch, so only a non-root block can see it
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
  int y = p[c ? 1 : 2]; /* p[2] is past the end when c == 0 */
  free(p);
  return y;
}
