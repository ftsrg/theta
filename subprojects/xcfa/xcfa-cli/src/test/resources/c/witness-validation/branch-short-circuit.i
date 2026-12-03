// A branching waypoint is passed where its statement decides, not at the decisions of `&&` inside
// its condition.
extern int __VERIFIER_nondet_int(void);
void reach_error() {}

int main(void) {
    int x = __VERIFIER_nondet_int();
    if (!(x > 0 && x < 10)) reach_error();
    return 0;
}
