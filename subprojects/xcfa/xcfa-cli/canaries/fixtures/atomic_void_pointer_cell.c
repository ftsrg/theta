// a pointer stored by an atomic builtin into a void * cell and read back as a character pointer:
// the cell models must see the view and fall back to bytes
extern void abort(void);
void reach_error() { abort(); }
void *p;
int x;
int main(void) {
  __atomic_store_n(&p, (void *)&x, __ATOMIC_SEQ_CST); char *c = p;
  c[1] = 1;
  if (x != 256) reach_error();
  return 0;
}
