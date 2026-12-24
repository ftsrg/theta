// a global array whose dimension is a shift, in a program that selects bitvector arithmetic
extern void abort(void);
void reach_error() { abort(); }
extern unsigned __VERIFIER_nondet_uint(void);
unsigned char buf[1U << 2U];

int main(void) {
  unsigned i = __VERIFIER_nondet_uint() & 3U;
  buf[i] = 1;
  if (buf[i] != 1 || sizeof(buf) != 4) reach_error();
  return 0;
}
