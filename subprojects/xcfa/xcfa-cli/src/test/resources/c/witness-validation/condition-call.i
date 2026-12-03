// A waypoint at a statement holds before the calls in its condition, and a branching waypoint is
// passed where the branch is decided, after them.
extern int __VERIFIER_nondet_int(void); void reach_error() {}
int flag;

int check(void) {
    if (flag == 1) {
        return 1;
    }
    return 0;
}

int main(void) {
    flag = __VERIFIER_nondet_int();
    if (check()) {
        reach_error();
    }
    return 0;
}
