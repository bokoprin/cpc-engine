#include <stdio.h>
int first(void) { return 101; } // target 101
int second(void) { return 102; } // target 102
int main(void) {
    int (*call)(void) = first;
    printf("%d %d\n", __LINE__, call());
    call = second;
    printf("%d %d\n", __LINE__, call());
    call = first;
    printf("%d %d\n", __LINE__, call());
    return 0;
}
