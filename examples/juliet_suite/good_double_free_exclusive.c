#include <stdlib.h>
void good_df(int err) {
    int *p = (int*)malloc(sizeof(int));
    if (!p) return;
    if (err) {
        free(p);
        return;
    }
    free(p);
}
