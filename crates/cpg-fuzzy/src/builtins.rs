//! Built-in C / C++ / POSIX / STL / RTOS type, function-signature, and macro stubs
//! for compiler-free analysis (`cpg-fuzzy`) when system headers are not present.

use crate::preproc::{FieldInfo, FuncMacro, ProjectKnowledge, RecordInfo};

/// Seeds `pk` with standard C/C++/POSIX/RTOS typedefs, function return types,
/// common STL/RAII record layouts, and portability/attribute macros.
/// Project-scanned definitions always take precedence over built-in defaults.
pub fn seed_builtins(pk: &mut ProjectKnowledge) {
    // 1. Standard C99/C11 / POSIX / Embedded typedefs
    let typedefs = [
        ("size_t", "unsigned long"),
        ("ssize_t", "long"),
        ("ptrdiff_t", "long"),
        ("intptr_t", "long"),
        ("uintptr_t", "unsigned long"),
        ("off_t", "long"),
        ("time_t", "long"),
        ("clock_t", "long"),
        ("pid_t", "int"),
        ("uid_t", "unsigned int"),
        ("gid_t", "unsigned int"),
        ("mode_t", "unsigned int"),
        ("socklen_t", "unsigned int"),
        ("int8_t", "signed char"),
        ("uint8_t", "unsigned char"),
        ("int16_t", "short"),
        ("uint16_t", "unsigned short"),
        ("int32_t", "int"),
        ("uint32_t", "unsigned int"),
        ("int64_t", "long long"),
        ("uint64_t", "unsigned long long"),
        ("u_char", "unsigned char"),
        ("u_short", "unsigned short"),
        ("u_int", "unsigned int"),
        ("u_long", "unsigned long"),
        ("uchar", "unsigned char"),
        ("ushort", "unsigned short"),
        ("uint", "unsigned int"),
        ("ulong", "unsigned long"),
        ("BYTE", "unsigned char"),
        ("WORD", "unsigned short"),
        ("DWORD", "unsigned int"),
        ("BOOL", "int"),
        // FreeRTOS / common RTOS typedefs
        ("BaseType_t", "long"),
        ("UBaseType_t", "unsigned long"),
        ("TickType_t", "unsigned int"),
        ("TaskHandle_t", "void*"),
        ("QueueHandle_t", "void*"),
        ("SemaphoreHandle_t", "void*"),
        ("TimerHandle_t", "void*"),
        ("EventGroupHandle_t", "void*"),
    ];
    for (alias, target) in typedefs {
        pk.typedef_map
            .entry(alias.to_string())
            .or_insert_with(|| target.to_string());
    }

    // 1b. Standard C / POSIX non-zero integer macro constants
    let int_consts: [(&str, i64); 10] = [
        ("_NFDBITS", 64),
        ("NFDBITS", 64),
        ("FD_SETSIZE", 1024),
        ("RAND_MAX", 2147483647),
        ("CHAR_BIT", 8),
        ("BUFSIZ", 8192),
        ("PATH_MAX", 4096),
        ("CLOCKS_PER_SEC", 1000000),
        ("INT_MAX", 2147483647),
        ("UINT_MAX", 4294967295),
    ];
    for (name, val) in int_consts {
        pk.int_consts.entry(name.to_string()).or_insert(val);
    }

    // 2. Standard C / POSIX function return types
    let func_rets = [
        ("malloc", "void*"),
        ("calloc", "void*"),
        ("realloc", "void*"),
        ("aligned_alloc", "void*"),
        ("strdup", "char*"),
        ("strndup", "char*"),
        ("memcpy", "void*"),
        ("memmove", "void*"),
        ("memset", "void*"),
        ("memchr", "void*"),
        ("strcpy", "char*"),
        ("strncpy", "char*"),
        ("strcat", "char*"),
        ("strncat", "char*"),
        ("strchr", "char*"),
        ("strrchr", "char*"),
        ("strstr", "char*"),
        ("strtok", "char*"),
        ("strtok_r", "char*"),
        ("strerror", "char*"),
        ("strlen", "size_t"),
        ("strnlen", "size_t"),
        ("strcmp", "int"),
        ("strncmp", "int"),
        ("memcmp", "int"),
        ("fopen", "FILE*"),
        ("fdopen", "FILE*"),
        ("freopen", "FILE*"),
        ("tmpfile", "FILE*"),
        ("fread", "size_t"),
        ("fwrite", "size_t"),
        ("fgets", "char*"),
        ("snprintf", "int"),
        ("vsnprintf", "int"),
        ("sprintf", "int"),
        ("printf", "int"),
        ("fprintf", "int"),
        ("getenv", "char*"),
        ("atoi", "int"),
        ("atol", "long"),
        ("atoll", "long long"),
        ("strtol", "long"),
        ("strtoul", "unsigned long"),
        ("strtoll", "long long"),
        ("strtoull", "unsigned long long"),
        ("strtod", "double"),
        ("read", "ssize_t"),
        ("write", "ssize_t"),
        ("recv", "ssize_t"),
        ("send", "ssize_t"),
        ("recvfrom", "ssize_t"),
        ("sendto", "ssize_t"),
        ("socket", "int"),
        ("accept", "int"),
        ("open", "int"),
        ("close", "int"),
    ];
    for (fname, rty) in func_rets {
        pk.func_return_types
            .entry(fname.to_string())
            .or_insert_with(|| rty.to_string());
        pk.known_funcs.insert(fname.to_string());
    }
    for void_fn in ["free", "qsort", "bsearch", "exit", "abort", "perror"] {
        pk.known_funcs.insert(void_fn.to_string());
    }

    // 3. Common standard / STL opaque & RAII records
    let records = [
        ("FILE", 216u64, 8u32, false),
        ("pthread_mutex_t", 40, 8, false),
        ("pthread_cond_t", 48, 8, false),
        ("pthread_rwlock_t", 56, 8, false),
        ("std::string", 32, 8, true),
        ("std::vector", 24, 8, true),
        ("std::unique_ptr", 8, 8, true),
        ("std::shared_ptr", 16, 8, true),
        ("std::mutex", 40, 8, true),
        ("std::recursive_mutex", 40, 8, true),
        ("std::lock_guard", 8, 8, true),
        ("std::unique_lock", 16, 8, true),
        ("std::scoped_lock", 8, 8, true),
        ("std::thread", 8, 8, true),
    ];
    for (name, size_bytes, align_bytes, has_dtor) in records {
        pk.record_layouts
            .entry(name.to_string())
            .or_insert_with(|| RecordInfo {
                name: name.to_string(),
                base_class: None,
                base_classes: Vec::new(),
                size_bytes,
                align_bytes,
                has_dtor,
                is_union: false,
                fields: Vec::new(),
            });
    }

    // Common `struct iovec` / `struct sockaddr` fields
    pk.record_layouts
        .entry("iovec".to_string())
        .or_insert_with(|| RecordInfo {
            name: "iovec".to_string(),
            base_class: None,
            base_classes: Vec::new(),
            size_bytes: 16,
            align_bytes: 8,
            has_dtor: false,
            is_union: false,
            fields: vec![
                FieldInfo {
                    name: "iov_base".to_string(),
                    ty: "void*".to_string(),
                    offset_bytes: 0,
                    size_bytes: 8,
                },
                FieldInfo {
                    name: "iov_len".to_string(),
                    ty: "size_t".to_string(),
                    offset_bytes: 8,
                    size_bytes: 8,
                },
            ],
        });

    // 4. Portability / calling-convention / attribute macros that commonly break raw tree-sitter
    let empty_macros = [
        "__extension__",
        "__restrict",
        "__restrict__",
        "__inline",
        "__inline__",
        "__forceinline",
        "__cdecl",
        "__stdcall",
        "__fastcall",
        "__thiscall",
        "WINAPI",
        "APIENTRY",
        "CALLBACK",
        "FAR",
        "NEAR",
        "ZEXPORT",
        "ZEXPORTVA",
        "Z_ARG",
        "CJSON_CDECL",
        "CJSON_STDCALL",
        "TINYXML2_LIB",
        "MG_IRAM",
        "NORETURN",
        "UNUSED",
    ];
    for m in empty_macros {
        pk.macros.entry(m.to_string()).or_default();
    }
    pk.macros
        .entry("ZEXTERN".to_string())
        .or_insert_with(|| "extern".to_string());
    pk.macros
        .entry("local".to_string())
        .or_insert_with(|| "static".to_string());

    let func_macros: &[(&str, &[&str], &str)] = &[
        ("OF", &["args"], "args"),
        ("Z_ARG", &["args"], "args"),
        ("CJSON_PUBLIC", &["type"], "type"),
        ("LIKELY", &["x"], "(x)"),
        ("UNLIKELY", &["x"], "(x)"),
        ("__builtin_expect", &["x", "v"], "(x)"),
    ];
    for &(name, params, body) in func_macros {
        pk.func_macros
            .entry(name.to_string())
            .or_insert_with(|| FuncMacro {
                params: params.iter().map(|s| s.to_string()).collect(),
                body: body.to_string(),
                is_variadic: false,
            });
    }
}
