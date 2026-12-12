"""Fixed A pairs and the first 17 synthetic diagnostic patterns with 90 variants."""

# Independent finite cases. n is arbitrary int, q is always in [0,3].
pairs = [
    ("literal", "int d=0; return 24/d;", "int d=3; return 24/d;"),
    ("guard", "if(q!=0) return 1; return 24/q;", "if(q==0) return 1; return 24/q;"),
    ("conditional", "return q==0 ? 24/q : 1;", "return q!=0 ? 24/q : 1;"),
    (
        "reassign",
        "int d=2; if(q==1)d=0; return 24/d;",
        "int d=0; if(q==1)d=2; else d=3; return 24/d;",
    ),
    (
        "switch",
        "switch(q){ case 0:return 24/q; default:return 1; }",
        "switch(q){ case 0:return 1; default:return 24/q; }",
    ),
    (
        "shifted",
        "int d=q-2; if(q==1)return 1; return 24/d;",
        "int d=q-2; if(q==2)return 1; return 24/d;",
    ),
    ("range", "int d=q%2; return 24/d;", "int d=1+q%2; return 24/d;"),
    ("loop", "int d=3; while(d>0)--d; return 24/d;", "int d=3; while(d>1)--d; return 24/d;"),
    ("helper_arg", "return ratio(0);", "return ratio(2);"),
    ("helper_return", "int d=twice(q); return 24/d;", "int d=twice(q+1); return 24/d;"),
    (
        "same_condition",
        "int d=q?0:1; if(q) return 24/d; return 1;",
        "int d=q?0:1; if(!q) return 24/d; return 1;",
    ),
    ("field", "struct Box a={q}; return 24/a.d;", "struct Box a={q+1}; return 24/a.d;"),
]

cases = []

# --- 1. CWE-369-DIV-ZERO (30 pairs) ---
for i in range(1, 31):
    k = (i - 1) % 6
    if k == 0:
        # Direct zero init vs nonzero init
        bug = f"int f_dz_{i}(int x) {{\n    int count = 0;\n    return x / count;\n}}\n"
        safe = f"int f_dz_{i}(int x) {{\n    int count = {i + 1};\n    return x / count;\n}}\n"
        bl, sl = 3, 3
    elif k == 1:
        # Guarded vs unguarded branch
        bug = f"int f_dz_{i}(int x, int width) {{\n    if (width == 0) {{\n        return x / width;\n    }}\n    return x / width;\n}}\n"
        safe = f"int f_dz_{i}(int x, int width) {{\n    if (width == 0) {{\n        return 0;\n    }}\n    return x / width;\n}}\n"
        bl, sl = 3, 5
    elif k == 2:
        # Struct init list omitted field (=0) vs nonzero field
        bug = f"struct Cfg_{i} {{ int a; int size; }};\nint f_dz_{i}(int x) {{\n    struct Cfg_{i} c = {{ {i} }};\n    return x / c.size;\n}}\n"
        safe = f"struct Cfg_{i} {{ int a; int size; }};\nint f_dz_{i}(int x) {{\n    struct Cfg_{i} c = {{ {i}, {i + 2} }};\n    return x / c.size;\n}}\n"
        bl, sl = 4, 4
    elif k == 3:
        # Switch default case (zero excluded vs zero included)
        bug = f"int f_dz_{i}(int x, int mode) {{\n    switch (mode) {{\n        case 1: return 1;\n        default: return x / mode;\n    }}\n}}\n"
        safe = f"int f_dz_{i}(int x, int mode) {{\n    switch (mode) {{\n        case 0: return 0;\n        default: return x / mode;\n    }}\n}}\n"
        bl, sl = 4, 4
    elif k == 4:
        # Modulo by zero via ternary / select
        bug = f"int f_dz_{i}(int x, int flag) {{\n    int denom = flag ? 0 : {i + 2};\n    return x % denom;\n}}\n"
        safe = f"int f_dz_{i}(int x, int flag) {{\n    int denom = flag ? {i + 1} : {i + 2};\n    return x % denom;\n}}\n"
        bl, sl = 3, 3
    else:
        # Shifted subtraction d = q - c where q == c vs q != c
        bug = f"int f_dz_{i}(int x, int q) {{\n    int d = q - {i + 3};\n    if (q == {i + 3}) return x / d;\n    return 0;\n}}\n"
        safe = f"int f_dz_{i}(int x, int q) {{\n    int d = q - {i + 3};\n    if (q == {i + 3}) return 0;\n    return x / d;\n}}\n"
        bl, sl = 3, 4
    cases.append(("CWE-369-DIV-ZERO", f"dz_{i:02d}", bug, bl, safe, sl))

# --- 2. CWE-476-NULL-DEREF (30 pairs) ---
for i in range(1, 31):
    k = (i - 1) % 6
    if k == 0:
        # Explicit NULL deref vs guarded
        bug = f"#include <stddef.h>\nint f_nd_{i}(void) {{\n    int *ptr = NULL;\n    return *ptr;\n}}\n"
        safe = f"#include <stddef.h>\nint f_nd_{i}(int *ptr) {{\n    if (ptr == NULL) return 0;\n    return *ptr;\n}}\n"
        bl, sl = 4, 4
    elif k == 1:
        # Unchecked malloc deref vs null-checked malloc
        bug = f"#include <stdlib.h>\nint f_nd_{i}(void) {{\n    int *buf = (int*)malloc(sizeof(int));\n    *buf = {i};\n    int r = *buf;\n    free(buf);\n    return r;\n}}\n"
        safe = f"#include <stdlib.h>\nint f_nd_{i}(void) {{\n    int *buf = (int*)malloc(sizeof(int));\n    if (!buf) return -1;\n    *buf = {i};\n    int r = *buf;\n    free(buf);\n    return r;\n}}\n"
        bl, sl = 4, 5
    elif k == 2:
        # Struct arrow deref on NULL vs guarded
        bug = f"#include <stddef.h>\nstruct Node_{i} {{ int val; }};\nint f_nd_{i}(void) {{\n    struct Node_{i} *n = NULL;\n    return n->val;\n}}\n"
        safe = f"#include <stddef.h>\nstruct Node_{i} {{ int val; }};\nint f_nd_{i}(struct Node_{i} *n) {{\n    if (!n) return 0;\n    return n->val;\n}}\n"
        bl, sl = 5, 5
    elif k == 3:
        # Deref inside null branch vs non-null branch
        bug = f"#include <stddef.h>\nint f_nd_{i}(int *p) {{\n    if (p == NULL) {{\n        return *p;\n    }}\n    return 0;\n}}\n"
        safe = f"#include <stddef.h>\nint f_nd_{i}(int *p) {{\n    if (p != NULL) {{\n        return *p;\n    }}\n    return 0;\n}}\n"
        bl, sl = 4, 4
    elif k == 4:
        # calloc unchecked vs checked
        bug = f"#include <stdlib.h>\nint f_nd_{i}(void) {{\n    int *arr = (int*)calloc(4, sizeof(int));\n    arr[0] = {i};\n    int v = arr[0];\n    free(arr);\n    return v;\n}}\n"
        safe = f"#include <stdlib.h>\nint f_nd_{i}(void) {{\n    int *arr = (int*)calloc(4, sizeof(int));\n    if (arr == NULL) return 0;\n    arr[0] = {i};\n    int v = arr[0];\n    free(arr);\n    return v;\n}}\n"
        bl, sl = 4, 5
    else:
        # Pointer assigned NULL on branch then dereferenced vs early return
        bug = f"#include <stddef.h>\nint f_nd_{i}(int cond, int *src) {{\n    int *p = src;\n    if (cond) p = NULL;\n    return *p;\n}}\n"
        safe = f"#include <stddef.h>\nint f_nd_{i}(int cond, int *src) {{\n    int *p = src;\n    if (cond || !p) return 0;\n    return *p;\n}}\n"
        bl, sl = 5, 5
    cases.append(("CWE-476-NULL-DEREF", f"nd_{i:02d}", bug, bl, safe, sl))

# --- 3. CWE-416-UAF (30 pairs) ---
for i in range(1, 31):
    k = (i - 1) % 5
    if k == 0:
        # Direct use after free vs use before free
        bug = f"#include <stdlib.h>\nint f_uaf_{i}(void) {{\n    int *p = (int*)malloc(sizeof(int));\n    if (!p) return 0;\n    *p = {i};\n    free(p);\n    return *p;\n}}\n"
        safe = f"#include <stdlib.h>\nint f_uaf_{i}(void) {{\n    int *p = (int*)malloc(sizeof(int));\n    if (!p) return 0;\n    *p = {i};\n    int r = *p;\n    free(p);\n    return r;\n}}\n"
        bl, sl = 7, 6
    elif k == 1:
        # Double free vs single free with NULL reset
        bug = f"#include <stdlib.h>\nvoid f_uaf_{i}(void) {{\n    int *p = (int*)malloc(sizeof(int));\n    if (!p) return;\n    free(p);\n    free(p);\n}}\n"
        safe = f"#include <stdlib.h>\nvoid f_uaf_{i}(void) {{\n    int *p = (int*)malloc(sizeof(int));\n    if (!p) return;\n    free(p);\n    p = NULL;\n}}\n"
        bl, sl = 6, 5
    elif k == 2:
        # Struct member write after free vs before free
        bug = f"#include <stdlib.h>\nstruct Obj_{i} {{ int x; }};\nvoid f_uaf_{i}(void) {{\n    struct Obj_{i} *o = (struct Obj_{i}*)malloc(sizeof(struct Obj_{i}));\n    if (!o) return;\n    free(o);\n    o->x = {i};\n}}\n"
        safe = f"#include <stdlib.h>\nstruct Obj_{i} {{ int x; }};\nvoid f_uaf_{i}(void) {{\n    struct Obj_{i} *o = (struct Obj_{i}*)malloc(sizeof(struct Obj_{i}));\n    if (!o) return;\n    o->x = {i};\n    free(o);\n}}\n"
        bl, sl = 7, 6
    elif k == 3:
        # Conditional branch free then unconditional use vs early return after free
        bug = f"#include <stdlib.h>\nint f_uaf_{i}(int flag) {{\n    int *p = (int*)malloc(sizeof(int));\n    if (!p) return 0;\n    *p = {i};\n    if (flag) free(p);\n    int v = *p;\n    if (!flag) free(p);\n    return v;\n}}\n"
        safe = f"#include <stdlib.h>\nint f_uaf_{i}(int flag) {{\n    int *p = (int*)malloc(sizeof(int));\n    if (!p) return 0;\n    *p = {i};\n    if (flag) {{ free(p); return 0; }}\n    int v = *p;\n    free(p);\n    return v;\n}}\n"
        bl, sl = 7, 7
    else:
        # Array access before vs after release
        bug = f"#include <stdlib.h>\nint f_uaf_{i}(void) {{\n    int *buf = (int*)malloc(4 * sizeof(int));\n    if (!buf) return 0;\n    buf[0] = {i};\n    free(buf);\n    return buf[0];\n}}\n"
        safe = f"#include <stdlib.h>\nint f_uaf_{i}(void) {{\n    int *buf = (int*)malloc(4 * sizeof(int));\n    if (!buf) return 0;\n    buf[0] = {i};\n    int r = buf[0];\n    free(buf);\n    return r;\n}}\n"
        bl, sl = 7, 6
    cases.append(
        ("CWE-415-DOUBLE-FREE" if k == 1 else "CWE-416-UAF", f"uaf_{i:02d}", bug, bl, safe, sl)
    )
