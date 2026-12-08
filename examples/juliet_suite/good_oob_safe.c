#include <string.h>
void good_oob(const char *src) {
    char buf[32];
    memcpy(buf, src, 16);
}
