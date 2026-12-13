// Built separately, without instrumentation. Only the pinned fixtures are linked.
#include <stdint.h>
#include <stdio.h>
void __sanitizer_cov_trace_pc(void) {}
void __sanitizer_cov_trace_pc_indir(uintptr_t target) {
    uintptr_t site = (uintptr_t)__builtin_return_address(0) - 1;
    fprintf(stderr, "%p %p\n", (void*)site, (void*)target);
}
