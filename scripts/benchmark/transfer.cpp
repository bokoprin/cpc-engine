int increment(int value) {
    return value + 1;
}
int decrement(int value) {
    return value - 1;
}
int selectValue(int mode, int a, int b) {
    int first = 0;
    int second = 0;
    int *p = &first;
    int *q = p;
    int *copy = q;
    int *other = &second;
    if (mode) {
        *copy = increment(a);
    } else {
        *other = decrement(b);
    }
    return first + second;
}
int main() {
    return selectValue(1, 7, 3) != 8 || selectValue(0, 7, 3) != 2;
}
