//! Fast dense `u32` String Interner shared across `linker`, `svfg`, and `points_to`.
//! Eliminates `String` cloning and hashing in large-scale (multi-million-node) graph passes.

use rustc_hash::FxHashMap;

#[derive(Debug, Clone, Default)]
pub struct FastInterner {
    map: FxHashMap<String, u32>,
    rev: Vec<String>,
}

impl FastInterner {
    pub fn with_capacity(cap: usize) -> Self {
        Self {
            map: FxHashMap::with_capacity_and_hasher(cap, Default::default()),
            rev: Vec::with_capacity(cap),
        }
    }

    #[inline]
    pub fn intern(&mut self, s: &str) -> u32 {
        if let Some(&id) = self.map.get(s) {
            return id;
        }
        let id = self.rev.len() as u32;
        self.map.insert(s.to_string(), id);
        self.rev.push(s.to_string());
        id
    }

    #[inline]
    pub fn get(&self, s: &str) -> Option<u32> {
        self.map.get(s).copied()
    }

    #[inline]
    pub fn resolve(&self, id: u32) -> &str {
        self.rev.get(id as usize).map(|s| s.as_str()).unwrap_or("")
    }

    pub fn len(&self) -> usize {
        self.rev.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rev.is_empty()
    }
}
