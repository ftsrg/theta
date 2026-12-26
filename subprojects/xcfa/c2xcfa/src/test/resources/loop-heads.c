extern int __VERIFIER_nondet_int(void);
int g;
int next(int v) {
  g++;
  return v < 5;
}
int main() {
  int n = __VERIFIER_nondet_int();
  int x = 0;
  while (x < n) { // loop g n x
    int inner = x;
    x = inner + 1;
  }
  for (int i = 0; i < n; i++) { // loop g n x i
    g++;
  }
  do { // loop g n x
    x--;
  } while (x > 0);
  for (;;) { // loop g n x
    if (__VERIFIER_nondet_int()) break;
  }
  { // a second declaration of a name leaves it out from here on
    int x = 0;
    while (x < n) { // loop g n
      x = x + 1;
    }
  }
  while (x < n) { // loop g n
    x = x + 1;
  }
  while (n-- > __VERIFIER_nondet_int()) { // loop g n
    g++;
  }
  while (next(n)) { // loop g n
    n++;
  }
unused:
  g = 0;
again:
  ;
last:
  if (__VERIFIER_nondet_int()) goto again; // loop g n
  if (__VERIFIER_nondet_int()) goto last;
statement:
  while (n < g) { // loop g n
    if (__VERIFIER_nondet_int()) goto statement;
    n++;
  }
  return 0;
}
