// An allocation on a branch does not return the address a later allocation returns.
#include <pthread.h>
#include <stdlib.h>
extern void reach_error(void);
extern int __VERIFIER_nondet_int(void);

void *worker(void *arg) { return 0; }

int main(void) {
  pthread_t thread;
  pthread_create(&thread, 0, worker, 0);
  int *p = 0;
  if (__VERIFIER_nondet_int()) p = malloc(sizeof(int));
  int *q = malloc(sizeof(int));
  if (p && p == q) reach_error();
  return 0;
}
