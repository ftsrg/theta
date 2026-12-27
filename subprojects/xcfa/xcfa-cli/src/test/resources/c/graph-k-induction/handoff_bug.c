#include <pthread.h>
extern void reach_error(void);
int flag, d0;
void *cons(void *arg) {
  while (1) {
    while (__atomic_load_n(&flag, 2) != 1) {}
    if (__atomic_load_n(&d0, 0) != 1) reach_error();
    __atomic_store_n(&d0, 0, 0);
    __atomic_store_n(&flag, 0, 3);
    __atomic_store_n(&d0, 1, 0);
  }
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, cons, 0);
  while (1) {
    if (__atomic_load_n(&d0, 0) != 0) reach_error();
    __atomic_store_n(&d0, 1, 0);
    __atomic_store_n(&flag, 1, 3);
    while (__atomic_load_n(&flag, 2) != 0) {}
  }
  return 0;
}
