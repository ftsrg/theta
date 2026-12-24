// typeof of a call takes the declared return type and does not evaluate the call
extern void abort(void);
void reach_error() { abort(); }
int calls;
long f(int x) {
  calls++;
  return x;
}

int main(void) {
  __typeof__(f(1)) y = 2;
  if (calls != 0 || sizeof(y) != sizeof(long)) reach_error();
  return 0;
}
