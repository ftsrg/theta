// A heap mutex orders the critical sections: a reader that sees y set also sees x.
#include <pthread.h>
#include <stdlib.h>
extern void reach_error(void);

struct cell {
  int x, y;
  pthread_mutex_t mutex;
};
struct cell *c;

void *worker(void *arg) {
  pthread_mutex_lock(&c->mutex);
  if (c->y == 1 && c->x != 1) reach_error();
  pthread_mutex_unlock(&c->mutex);
  return 0;
}

int main(void) {
  c = malloc(sizeof(struct cell));
  if (!c) return 0;
  pthread_mutex_init(&c->mutex, 0);
  c->x = 0;
  c->y = 0;
  pthread_t thread;
  pthread_create(&thread, 0, worker, 0);
  pthread_mutex_lock(&c->mutex);
  c->x = 1;
  c->y = 1;
  pthread_mutex_unlock(&c->mutex);
  return 0;
}
