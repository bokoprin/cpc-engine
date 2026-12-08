//! Declarative External Library Model Database (`LibraryModelDb`).
//! Models libc, POSIX, STL, Win32, FreeRTOS, libuv, OpenSSL, and cJSON semantics
//! (allocation, deallocation, buffer writes, taint transfers, sanitizers, locks, and non-null deref args).

use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AllocModel {
    pub func_name: String,
    /// `None` = return value; `Some(idx)` = out-pointer argument index (`alloc(&p)`).
    pub out_arg: Option<usize>,
    pub size_arg: Option<usize>,
    pub nullable: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FreeModel {
    pub func_name: String,
    pub ptr_arg: usize,
    /// If true (e.g. `realloc`), original pointer stays alive when call returns NULL.
    pub conditional: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BufferWriteModel {
    pub func_name: String,
    pub dst_arg: usize,
    pub src_arg: Option<usize>,
    pub size_arg: Option<usize>,
    pub is_unbounded_str: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TaintTransferModel {
    pub func_name: String,
    pub src_args: Vec<usize>,
    /// `None` = flows to return value; `Some(idx)` = flows into `dst_arg`.
    pub dst_arg: Option<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LockApiModel {
    pub func_name: String,
    pub lock_arg: usize,
    pub is_unlock: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DerefArgModel {
    pub func_name: String,
    pub nonnull_args: Vec<usize>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct LibraryModelsToml {
    #[serde(default)]
    pub allocs: Vec<AllocModel>,
    #[serde(default)]
    pub frees: Vec<FreeModel>,
    #[serde(default)]
    pub buffer_writes: Vec<BufferWriteModel>,
    #[serde(default)]
    pub taint_transfers: Vec<TaintTransferModel>,
    #[serde(default)]
    pub sanitizers: Vec<String>,
    #[serde(default)]
    pub locks: Vec<LockApiModel>,
    #[serde(default)]
    pub deref_args: Vec<DerefArgModel>,
}

#[derive(Debug, Clone)]
pub struct LibraryModelDb {
    pub allocs: FxHashMap<String, AllocModel>,
    pub frees: FxHashMap<String, FreeModel>,
    pub buffer_writes: FxHashMap<String, BufferWriteModel>,
    pub taint_transfers: FxHashMap<String, Vec<TaintTransferModel>>,
    pub sanitizers: rustc_hash::FxHashSet<String>,
    pub locks: FxHashMap<String, LockApiModel>,
    pub deref_args: FxHashMap<String, DerefArgModel>,
}

impl Default for LibraryModelDb {
    fn default() -> Self {
        Self::builtin()
    }
}

impl LibraryModelDb {
    pub fn builtin() -> Self {
        let mut db = Self {
            allocs: FxHashMap::default(),
            frees: FxHashMap::default(),
            buffer_writes: FxHashMap::default(),
            taint_transfers: FxHashMap::default(),
            sanitizers: rustc_hash::FxHashSet::default(),
            locks: FxHashMap::default(),
            deref_args: FxHashMap::default(),
        };

        for (name, size_arg, nullable) in [
            ("malloc", Some(0), true),
            ("calloc", Some(1), true),
            ("realloc", Some(1), true),
            ("aligned_alloc", Some(1), true),
            ("strdup", None, true),
            ("strndup", Some(1), true),
            ("wcsdup", None, true),
            ("cJSON_malloc", Some(0), true),
            ("cJSON_CreateObject", None, true),
            ("cJSON_CreateArray", None, true),
            ("cJSON_CreateString", None, true),
            ("cJSON_Parse", None, true),
            ("cJSON_Print", None, true),
            ("fopen", None, true),
            ("fdopen", None, true),
            ("tmpfile", None, true),
            ("pvPortMalloc", Some(0), true),
            ("uv_malloc", Some(0), true),
            ("operator new", Some(0), false),
            ("operator new[]", Some(0), false),
        ] {
            db.allocs.insert(
                name.to_string(),
                AllocModel {
                    func_name: name.to_string(),
                    out_arg: None,
                    size_arg,
                    nullable,
                },
            );
        }

        for (name, ptr_arg, conditional) in [
            ("free", 0, false),
            ("cJSON_free", 0, false),
            ("cJSON_Delete", 0, false),
            ("fclose", 0, false),
            ("closedir", 0, false),
            ("uv_close", 0, false),
            ("vPortFree", 0, false),
            ("operator delete", 0, false),
            ("operator delete[]", 0, false),
            ("BIO_free", 0, false),
            ("EVP_MD_CTX_free", 0, false),
            ("SSL_free", 0, false),
            ("realloc", 0, true),
        ] {
            db.frees.insert(
                name.to_string(),
                FreeModel {
                    func_name: name.to_string(),
                    ptr_arg,
                    conditional,
                },
            );
        }

        for (name, dst, src, sz, unbounded) in [
            ("memcpy", 0, Some(1), Some(2), false),
            ("memmove", 0, Some(1), Some(2), false),
            ("memset", 0, None, Some(2), false),
            ("strncpy", 0, Some(1), Some(2), false),
            ("strncat", 0, Some(1), Some(2), false),
            ("snprintf", 0, Some(2), Some(1), false),
            ("vsnprintf", 0, Some(2), Some(1), false),
            ("read", 1, None, Some(2), false),
            ("recv", 1, None, Some(2), false),
            ("recvfrom", 1, None, Some(2), false),
            ("fread", 0, None, Some(1), false),
            ("fgets", 0, None, Some(1), false),
            ("strcpy", 0, Some(1), None, true),
            ("strcat", 0, Some(1), None, true),
            ("sprintf", 0, Some(1), None, true),
            ("vsprintf", 0, Some(1), None, true),
            ("gets", 0, None, None, true),
        ] {
            db.buffer_writes.insert(
                name.to_string(),
                BufferWriteModel {
                    func_name: name.to_string(),
                    dst_arg: dst,
                    src_arg: src,
                    size_arg: sz,
                    is_unbounded_str: unbounded,
                },
            );
        }

        for (name, srcs, dst) in [
            ("memcpy", vec![1], Some(0)),
            ("memmove", vec![1], Some(0)),
            ("strcpy", vec![1], Some(0)),
            ("strncpy", vec![1], Some(0)),
            ("strcat", vec![1], Some(0)),
            ("strncat", vec![1], Some(0)),
            ("sprintf", vec![1, 2], Some(0)),
            ("snprintf", vec![2, 3], Some(0)),
            ("strdup", vec![0], None),
            ("strndup", vec![0], None),
            ("atoi", vec![0], None),
            ("atol", vec![0], None),
            ("strtol", vec![0], None),
            ("cJSON_GetObjectItemCaseSensitive", vec![0], None),
            ("cJSON_Print", vec![0], None),
            ("uv_buf_init", vec![0], None),
        ] {
            db.taint_transfers
                .entry(name.to_string())
                .or_default()
                .push(TaintTransferModel {
                    func_name: name.to_string(),
                    src_args: srcs,
                    dst_arg: dst,
                });
        }

        for san in [
            "strnlen",
            "isalnum",
            "isdigit",
            "isalpha",
            "isprint",
            "htons",
            "htonl",
            "ntohs",
            "ntohl",
            "validate_input",
            "sanitize_input",
        ] {
            db.sanitizers.insert(san.to_string());
        }

        for (name, lock_arg, is_unlock) in [
            ("pthread_mutex_lock", 0, false),
            ("pthread_mutex_trylock", 0, false),
            ("pthread_mutex_unlock", 0, true),
            ("uv_mutex_lock", 0, false),
            ("uv_mutex_unlock", 0, true),
            ("xSemaphoreTake", 0, false),
            ("xSemaphoreGive", 0, true),
            ("spin_lock", 0, false),
            ("spin_unlock", 0, true),
            ("mtx_lock", 0, false),
            ("mtx_unlock", 0, true),
            ("EnterCriticalSection", 0, false),
            ("LeaveCriticalSection", 0, true),
            ("uv_rwlock_wrlock", 0, false),
            ("uv_rwlock_wrunlock", 0, true),
        ] {
            db.locks.insert(
                name.to_string(),
                LockApiModel {
                    func_name: name.to_string(),
                    lock_arg,
                    is_unlock,
                },
            );
        }

        for (name, args) in [
            ("strlen", vec![0]),
            ("strcmp", vec![0, 1]),
            ("strncmp", vec![0, 1]),
            ("strchr", vec![0]),
            ("strstr", vec![0, 1]),
            ("memcpy", vec![0, 1]),
            ("memmove", vec![0, 1]),
            ("memset", vec![0]),
            ("strcpy", vec![0, 1]),
            ("strncpy", vec![0, 1]),
            ("fprintf", vec![0]),
            ("fread", vec![0, 3]),
            ("fwrite", vec![0, 3]),
            ("fclose", vec![0]),
        ] {
            db.deref_args.insert(
                name.to_string(),
                DerefArgModel {
                    func_name: name.to_string(),
                    nonnull_args: args,
                },
            );
        }

        db
    }

    pub fn merge_toml(&mut self, ext: LibraryModelsToml) {
        for a in ext.allocs {
            self.allocs.insert(a.func_name.clone(), a);
        }
        for f in ext.frees {
            self.frees.insert(f.func_name.clone(), f);
        }
        for b in ext.buffer_writes {
            self.buffer_writes.insert(b.func_name.clone(), b);
        }
        for t in ext.taint_transfers {
            self.taint_transfers
                .entry(t.func_name.clone())
                .or_default()
                .push(t);
        }
        for s in ext.sanitizers {
            self.sanitizers.insert(s);
        }
        for l in ext.locks {
            self.locks.insert(l.func_name.clone(), l);
        }
        for d in ext.deref_args {
            self.deref_args.insert(d.func_name.clone(), d);
        }
    }
}
