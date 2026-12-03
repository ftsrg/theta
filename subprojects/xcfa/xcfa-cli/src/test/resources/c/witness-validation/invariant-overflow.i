// The invariants of a correctness witness are checked under no-overflow too, an invariant names
// only what is declared before it, and one that is located nowhere is refused.
int step(int x) {
    return x + 1;
}
int bound = 1;
int main(void) {
    int a[3];
    int x = bound;
    x = step(x);
    return x;
}
