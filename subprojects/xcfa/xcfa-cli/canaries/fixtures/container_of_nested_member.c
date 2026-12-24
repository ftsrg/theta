// container_of from a struct-typed member back to its enclosing struct, through an integer and
// through void *. Under multi the member is an object of its own, so the frontend falls back to
// flat, where members are laid out inline; pinned to multi, it must refuse.
extern void abort(void);
void reach_error() { abort(); }

typedef unsigned long uptr;
typedef struct qn {
  struct qn *next;
} qn_t;
typedef struct {
  qn_t n;
  unsigned v;
} node_t;

node_t g[2];

int main(void) {
  qn_t *a = &g[0].n;
  node_t *x = (node_t *)((uptr)a - __builtin_offsetof(node_t, n));
  x->v = 7;
  void *b = &g[1].n;
  node_t *y = b;
  y->v = 8;
  if (g[0].v != 7 || g[1].v != 8) reach_error();
  return 0;
}
