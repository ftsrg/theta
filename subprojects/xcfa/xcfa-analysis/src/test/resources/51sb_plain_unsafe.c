// Store buffering: plain stores may be delayed past the later loads.
// The branches on n keep the store and the load in separate atomic units.
extern void reach_error(void);
typedef unsigned long int pthread_t;
union pthread_attr_t { char __size[56]; long int __align; };
typedef union pthread_attr_t pthread_attr_t;
extern int pthread_create(pthread_t *__restrict __newthread, const pthread_attr_t *__restrict __attr,
                          void *(*__start_routine)(void *), void *__restrict __arg);
extern int pthread_join(pthread_t __th, void **__thread_return);
int x, y;
int r1, r2, n, o = 5;
void *t1(void *a) {
  int l;
  x = 1;
  if (n) n = 0;
  l = y;
  if (n) n = 0;
  r1 = l;
  return 0;
}
void *t2(void *a) {
  int l;
  y = 1;
  if (n) n = 0;
  l = x;
  if (n) n = 0;
  r2 = l;
  return 0;
}
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, t1, 0);
  pthread_create(&b, 0, t2, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  if (r1 == 0 && r2 == 0) reach_error();
  return 0;
}
