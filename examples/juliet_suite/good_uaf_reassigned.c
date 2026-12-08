#include <stdlib.h>
int good_uaf(void) {
    int *p = (int*)malloc(sizeof(int));
    if (!p) return 0;
    free(p);
    p = (int*)malloc(sizeof(int));
    if (!p) return 0;
    *p = 42;
    int v = *p;
    free(p);
    return v;
}
