#include <stdlib.h>
static void wrapper_free(int *q) { free(q); }
void bad_df(void) {
    int *p = (int*)malloc(sizeof(int));
    if (!p) return;
    wrapper_free(p);
    free(p); /* CWE-415-DOUBLE-FREE */
}
