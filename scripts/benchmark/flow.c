int step(int a) {
  int temp = a + 1;
  return temp;
}
int run(int flag, int seed) {
  int out = 0;
  int other = 2;
  int *p = &out;
  int *q = p;
  int *r = &other;
  if (flag) {
    *q = step(seed);
  } else {
    *r = step(seed);
  }
  return out + other;
}
