#include "parson.h"
#include <stdlib.h>
static void *make_buffer(size_t n) { return malloc(n); }
static void release_buffer(void *ptr) { free(ptr); }
int main(void) {
    json_set_allocation_functions(make_buffer, release_buffer);
    JSON_Value *v = json_parse_string("{\"name\":\"sample\",\"items\":[1,2,3]}");
    if (!v) return 1;
    char *s = json_serialize_to_string(v);
    if (!s) return 2;
    json_free_serialized_string(s);
    json_value_free(v);
    return 0;
}
