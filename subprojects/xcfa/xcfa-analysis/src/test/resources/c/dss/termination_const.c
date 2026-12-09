// A loop the frontend unrolls, as its bound is a constant: the liveness check proves it
int main() {
  int i = 0;
  while (i < 5) {
    i++;
  }
  return i;
}
