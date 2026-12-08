#include <stdlib.h>
static int *alloc_int(void) { return (int*)malloc(sizeof(int)); }
int good_null(void) {
    int *p = alloc_int();
    if (!p) return 0;
    *p = 7;
    return *p;
}
