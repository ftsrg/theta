// A witness names the variables visible at its location: here `input` of main, not the parameter
// of the inlined calc.
extern int __VERIFIER_nondet_int(void);
void reach_error() {}

int calc(int input) {
    return input == 3;
}


int main(void) {
    calc(0);
    int input = __VERIFIER_nondet_int();
    if (input > 0) {
        if (calc(input)) {
            reach_error();
        }
    }
    return 0;
}
