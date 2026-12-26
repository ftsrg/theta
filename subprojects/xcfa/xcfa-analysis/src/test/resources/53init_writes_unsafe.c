// Two initial writes to one location (the members of two globals): the error is reachable.
extern void reach_error(void);
struct s { long key; } a, b;

int main(void) {
  struct s *p = &b;
  if (b.key == 0) reach_error();
  return 0;
}
