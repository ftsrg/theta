// The address of a by-value struct parameter points at the parameter's own copy: its fields read
// the passed values, and writes through it reach the parameter but not the caller's struct.
extern void abort(void);
void reach_error() { abort(); }

typedef struct { int a; int b; } S;

static void check(S s) {
  S *p = &s;
  if (p->a != 1 || p->b != 2) reach_error();
  p->b = 5;
  if (s.b != 5) reach_error();
}

int main() {
  S s = {1, 2};
  check(s);
  if (s.b != 2) reach_error();
  return 0;
}
