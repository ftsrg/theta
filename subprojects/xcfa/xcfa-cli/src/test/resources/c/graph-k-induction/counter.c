#include <pthread.h>
extern void reach_error(void);
int c;
void *inc(void *arg) {
  while (1) __atomic_store_n(&c, __atomic_load_n(&c, 0) + 1, 0);
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, inc, 0);
  while (1) {
    if (__atomic_load_n(&c, 0) > 8) reach_error();
  }
  return 0;
}
