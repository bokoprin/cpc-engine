#include <string.h>
void bad_oob(const char *src) {
    char buf[8];
    memcpy(buf, src, 32); /* CWE-120-OOB */
}
