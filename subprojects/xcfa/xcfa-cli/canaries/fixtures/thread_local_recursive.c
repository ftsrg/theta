// a thread-local used in a recursive procedure, which is not inlined
extern void abort(void);
void reach_error() { abort(); }
typedef unsigned long int pthread_t;
union pthread_attr_t {
  char __size[56];
  long int __align;
};
typedef union pthread_attr_t pthread_attr_t;
extern int pthread_create(pthread_t *__restrict __newthread, const pthread_attr_t *__restrict __attr,
                          void *(*__start_routine)(void *), void *__restrict __arg);
extern int pthread_join(pthread_t __th, void **__thread_return);
static __thread int depth;

int rec(int n) {
  depth++;
  return n > 0 ? rec(n - 1) : depth;
}

void *t(void *arg) {
  if (rec(2) != 3) reach_error();
  return 0;
}

int main(void) {
  pthread_t th;
  pthread_create(&th, 0, t, 0);
  if (rec(1) != 2) reach_error();
  pthread_join(th, 0);
  return 0;
}
