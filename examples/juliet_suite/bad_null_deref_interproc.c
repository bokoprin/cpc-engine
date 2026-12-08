#include <stdlib.h>
static int *alloc_int(void) { return (int*)malloc(sizeof(int)); }
int bad_null(void) {
    int *p = alloc_int();
    *p = 7; /* CWE-476-NULL-DEREF */
    return *p;
}
