// compound literals in a function: an unnamed automatic object, also when its address is taken
extern void abort(void);
void reach_error() { abort(); }
struct p {
  int a, b;
};

int main(void) {
  struct p q = (struct p){1, 2};
  struct p *r = &(struct p){.b = 4, .a = 3};
  int s = ((struct p){5, 6}).b;
  if (q.b != 2 || r->a != 3 || r->b != 4 || s != 6) reach_error();
  return 0;
}
