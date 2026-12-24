// __builtin_clz/ctz and their l/ll forms, which gcc declares implicitly
extern void abort(void);
void reach_error() { abort(); }
extern unsigned __VERIFIER_nondet_uint(void);

int main(void) {
  unsigned x = __VERIFIER_nondet_uint();
  if (x == 0) return 0;
  if (__builtin_clz(1u) != 31 || __builtin_ctz(8u) != 3) reach_error();
  if (__builtin_clzl(1ul) != 63 || __builtin_ctzll(1ull << 40) != 40) reach_error();
  if (__builtin_ctz(x << 4) < 4 || __builtin_clz(x >> 1) < 1) reach_error();
  return 0;
}
