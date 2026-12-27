#include <pthread.h>
extern void reach_error(void);
int x, y;
void *writer(void *arg) {
  while (1) {
    __atomic_store_n(&x, 1, 0);
    __atomic_store_n(&y, 1, 3);
  }
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, writer, 0);
  while (1) {
    if (__atomic_load_n(&y, 2) == 1 && __atomic_load_n(&x, 0) != 1)
      reach_error();
  }
  return 0;
}
