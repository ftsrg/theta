// A function's address is never NULL, even when the program never calls through a pointer.
extern void abort(void);
void reach_error() { abort(); }

typedef struct { void (*f)(void *); int x; } lib_t;
static void ff(void *p) {}

int main() {
  void (*p)(void *) = ff;
  lib_t l = {ff, 1};
  if (!p || !l.f) reach_error();
  return 0;
}
