// Store buffering through pointers whose targets are not known to differ: the reordering is
// kept, but a counterexample may rely on reordering accesses to one address.
extern void reach_error(void);
extern void *malloc(unsigned long size);
typedef unsigned long int pthread_t;
union pthread_attr_t { char __size[56]; long int __align; };
typedef union pthread_attr_t pthread_attr_t;
extern int pthread_create(pthread_t *__restrict __newthread, const pthread_attr_t *__restrict __attr,
                          void *(*__start_routine)(void *), void *__restrict __arg);
extern int pthread_join(pthread_t __th, void **__thread_return);
int *px, *py;
int r1, r2, n;
void *t1(void *a) {
  int l;
  int *p = px;
  int *q = py;
  if (n) n = 0;
  *p = 1;
  if (n) n = 0;
  l = *q;
  if (n) n = 0;
  r1 = l;
  return 0;
}
void *t2(void *a) {
  int l;
  int *p = py;
  int *q = px;
  if (n) n = 0;
  *p = 1;
  if (n) n = 0;
  l = *q;
  if (n) n = 0;
  r2 = l;
  return 0;
}
int main(void) {
  pthread_t a, b;
  px = malloc(sizeof(int));
  py = malloc(sizeof(int));
  *px = 0;
  *py = 0;
  pthread_create(&a, 0, t1, 0);
  pthread_create(&b, 0, t2, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  if (r1 == 0 && r2 == 0) reach_error();
  return 0;
}
