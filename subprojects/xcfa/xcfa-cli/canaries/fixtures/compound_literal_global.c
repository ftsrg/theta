// a global initialized by a compound literal of its own type
extern void abort(void);
void reach_error() { abort(); }
struct p {
  int a, b;
};
struct p g = (struct p){1, 2};

int main(void) {
  if (g.a != 1 || g.b != 2) reach_error();
  return 0;
}
