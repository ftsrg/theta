// The companion of struct_param_address_taken.c: a write through the parameter's address is seen.
extern void abort(void);
void reach_error() { abort(); }

typedef struct { int a; int b; } S;

static void check(S s) {
  S *p = &s;
  p->b = 5;
  if (s.b == 5) reach_error();
}

int main() {
  S s = {1, 2};
  check(s);
  return 0;
}
