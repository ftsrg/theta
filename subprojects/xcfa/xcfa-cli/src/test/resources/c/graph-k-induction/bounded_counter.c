#include <pthread.h>
extern void reach_error(void);
int c;
void *inc(void *arg) {
  while (1) {
    int v = __atomic_load_n(&c, 0);
    __atomic_store_n(&c, v < 20 ? v + 1 : 0, 0);
  }
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, inc, 0);
  while (1) {
    if (__atomic_load_n(&c, 0) > 30) reach_error();
  }
  return 0;
}
