#include <stdlib.h>
static void wrapper_free(int *q) { free(q); }
int bad_uaf(void) {
    int *p = (int*)malloc(sizeof(int));
    if (!p) return 0;
    *p = 10;
    wrapper_free(p);
    return *p; /* CWE-416-UAF */
}
