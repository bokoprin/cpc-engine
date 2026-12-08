use crate::format::{EdgeLayer, NodeId, NodeKind};
use crate::reader::{CsrView, MmapGraph};
use crate::simd;
use rayon::prelude::*;
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};

/// Compact flat bitset for O(1) cache-friendly visited tracking (single-threaded).
pub struct BitSet {
    words: Vec<u64>,
}

impl BitSet {
    pub fn new(num_bits: usize) -> Self {
        Self {
            words: vec![0u64; (num_bits + 63) / 64],
        }
    }

    #[inline(always)]
    pub fn test_and_set(&mut self, idx: usize) -> bool {
        let w = idx >> 6;
        let mask = 1u64 << (idx & 63);
        let prev = self.words[w] & mask;
        self.words[w] |= mask;
        prev != 0
    }

    #[inline(always)]
    pub fn contains(&self, idx: usize) -> bool {
        (self.words[idx >> 6] & (1u64 << (idx & 63))) != 0
    }

    pub fn count_ones(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }
}

/// Lock-free atomic bitset for parallel multi-threaded BFS / reachability.
pub struct AtomicBitSet {
    words: Vec<AtomicU64>,
}

impl AtomicBitSet {
    pub fn new(num_bits: usize) -> Self {
        let len = (num_bits + 63) / 64;
        Self {
            words: (0..len).map(|_| AtomicU64::new(0)).collect(),
        }
    }

    #[inline(always)]
    pub fn test_and_set(&self, idx: usize) -> bool {
        let w = idx >> 6;
        let mask = 1u64 << (idx & 63);
        if (self.words[w].load(Ordering::Relaxed) & mask) != 0 {
            return true;
        }
        (self.words[w].fetch_or(mask, Ordering::Relaxed) & mask) != 0
    }
}

/// Owned CSR structure (e.g. for reverse-edge graphs built in memory).
pub struct OwnedCsr {
    pub offsets: Vec<u32>,
    pub targets: Vec<NodeId>,
}

impl OwnedCsr {
    pub fn as_view(&self) -> CsrView<'_> {
        CsrView {
            offsets: &self.offsets,
            targets: &self.targets,
        }
    }
}

/// Parallel SIMD filter over the contiguous `node_kinds` SoA column.
pub fn filter_nodes_by_kind(graph: &MmapGraph, target: NodeKind) -> Vec<NodeId> {
    let kinds = graph.node_kinds();
    let needle = target.as_u8();
    const CHUNK: usize = 131_072;

    let parts: Vec<Vec<NodeId>> = kinds
        .par_chunks(CHUNK)
        .enumerate()
        .map(|(chunk_idx, slice)| {
            let base = (chunk_idx * CHUNK) as u32;
            let mut local = Vec::with_capacity(slice.len() / 8);
            simd::filter_u8_indices(slice, needle, base, &mut local);
            local
        })
        .collect();

    let total: usize = parts.iter().map(|p| p.len()).sum();
    let mut out = Vec::with_capacity(total);
    for p in parts {
        out.extend_from_slice(&p);
    }
    out
}

/// Parallel SIMD count over the contiguous `node_kinds` SoA column.
pub fn count_nodes_by_kind(graph: &MmapGraph, target: NodeKind) -> usize {
    let kinds = graph.node_kinds();
    let needle = target.as_u8();
    kinds
        .par_chunks(262_144)
        .map(|chunk| simd::count_u8(chunk, needle))
        .sum()
}

/// Fast single-threaded BFS reachability over a CSR edge layer using a flat BitSet.
pub fn bfs_reachable(csr: CsrView<'_>, seeds: &[NodeId]) -> (usize, usize) {
    let n = csr.num_nodes();
    let mut visited = BitSet::new(n);
    let mut queue = Vec::with_capacity(seeds.len().max(1024));

    for &s in seeds {
        if (s.0 as usize) < n && !visited.test_and_set(s.0 as usize) {
            queue.push(s);
        }
    }

    let mut head = 0usize;
    let mut edges_traversed = 0usize;

    while head < queue.len() {
        let u = queue[head];
        head += 1;
        let nbrs = csr.neighbors(u);
        edges_traversed += nbrs.len();
        for &v in nbrs {
            if (v.0 as usize) < n && !visited.test_and_set(v.0 as usize) {
                queue.push(v);
            }
        }
    }

    (queue.len(), edges_traversed)
}

/// Multi-layer forward slice (impact analysis / taint reachability across combined CSR layers).
pub fn forward_slice(
    graph: &MmapGraph,
    layers: &[EdgeLayer],
    seeds: &[NodeId],
    max_depth: usize,
) -> Vec<NodeId> {
    let n = graph.num_nodes();
    let csrs: Vec<CsrView<'_>> = layers
        .iter()
        .filter_map(|&l| graph.edge_layer(l))
        .collect();
    if csrs.is_empty() {
        return Vec::new();
    }

    let mut visited = BitSet::new(n);
    let mut frontier = Vec::new();
    let mut result = Vec::new();

    for &s in seeds {
        if (s.0 as usize) < n && !visited.test_and_set(s.0 as usize) {
            frontier.push(s);
            result.push(s);
        }
    }

    for _ in 0..max_depth {
        if frontier.is_empty() {
            break;
        }
        let mut next = Vec::new();
        for &u in &frontier {
            for csr in &csrs {
                for &v in csr.neighbors(u) {
                    if (v.0 as usize) < n && !visited.test_and_set(v.0 as usize) {
                        next.push(v);
                        result.push(v);
                    }
                }
            }
        }
        frontier = next;
    }

    result
}

/// Multi-layer backward slice using pre-built reverse CSRs.
pub fn backward_slice(
    rev_csrs: &[CsrView<'_>],
    num_nodes: usize,
    seeds: &[NodeId],
    max_depth: usize,
) -> Vec<NodeId> {
    if rev_csrs.is_empty() {
        return Vec::new();
    }
    let mut visited = BitSet::new(num_nodes);
    let mut frontier = Vec::new();
    let mut result = Vec::new();

    for &s in seeds {
        if (s.0 as usize) < num_nodes && !visited.test_and_set(s.0 as usize) {
            frontier.push(s);
            result.push(s);
        }
    }

    for _ in 0..max_depth {
        if frontier.is_empty() {
            break;
        }
        let mut next = Vec::new();
        for &u in &frontier {
            for csr in rev_csrs {
                for &v in csr.neighbors(u) {
                    if (v.0 as usize) < num_nodes && !visited.test_and_set(v.0 as usize) {
                        next.push(v);
                        result.push(v);
                    }
                }
            }
        }
        frontier = next;
    }

    result
}

/// Parallel level-synchronous frontier BFS using an `AtomicBitSet`.
pub fn bfs_reachable_parallel(csr: CsrView<'_>, seeds: &[NodeId]) -> (usize, usize) {
    let n = csr.num_nodes();
    let visited = AtomicBitSet::new(n);
    let mut frontier = Vec::with_capacity(seeds.len());

    for &s in seeds {
        if (s.0 as usize) < n && !visited.test_and_set(s.0 as usize) {
            frontier.push(s);
        }
    }

    let mut total_visited = frontier.len();
    let total_edges = AtomicUsize::new(0);

    while !frontier.is_empty() {
        if frontier.len() < 4096 {
            let mut next = Vec::new();
            let mut local_edges = 0usize;
            for &u in &frontier {
                let nbrs = csr.neighbors(u);
                local_edges += nbrs.len();
                for &v in nbrs {
                    if (v.0 as usize) < n && !visited.test_and_set(v.0 as usize) {
                        next.push(v);
                    }
                }
            }
            total_edges.fetch_add(local_edges, Ordering::Relaxed);
            total_visited += next.len();
            frontier = next;
        } else {
            let chunks: Vec<Vec<NodeId>> = frontier
                .par_chunks(2048)
                .map(|chunk| {
                    let mut local_next = Vec::with_capacity(chunk.len() * 2);
                    let mut local_edges = 0usize;
                    for &u in chunk {
                        let nbrs = csr.neighbors(u);
                        local_edges += nbrs.len();
                        for &v in nbrs {
                            if (v.0 as usize) < n && !visited.test_and_set(v.0 as usize) {
                                local_next.push(v);
                            }
                        }
                    }
                    total_edges.fetch_add(local_edges, Ordering::Relaxed);
                    local_next
                })
                .collect();

            let next_len: usize = chunks.iter().map(|c| c.len()).sum();
            total_visited += next_len;
            let mut next = Vec::with_capacity(next_len);
            for c in chunks {
                next.extend_from_slice(&c);
            }
            frontier = next;
        }
    }

    (total_visited, total_edges.into_inner())
}

/// Builds the transpose (reverse-edge) CSR in parallel for backward slicing / reverse call graphs.
pub fn build_reverse_csr(csr: CsrView<'_>) -> OwnedCsr {
    let n = csr.num_nodes();
    let m = csr.num_edges();
    let in_deg: Vec<AtomicU32> = (0..n).map(|_| AtomicU32::new(0)).collect();

    csr.targets.par_chunks(131_072).for_each(|chunk| {
        for &dst in chunk {
            if (dst.0 as usize) < n {
                in_deg[dst.0 as usize].fetch_add(1, Ordering::Relaxed);
            }
        }
    });

    let mut offsets = Vec::with_capacity(n + 1);
    let mut acc = 0u32;
    offsets.push(0);
    for d in &in_deg {
        acc += d.load(Ordering::Relaxed);
        offsets.push(acc);
    }

    let cursors: Vec<AtomicU32> = offsets[..n].iter().map(|&o| AtomicU32::new(o)).collect();
    let targets_atomic: Vec<AtomicU32> = (0..m).map(|_| AtomicU32::new(0)).collect();

    (0..n).into_par_iter().for_each(|src| {
        let start = csr.offsets[src] as usize;
        let end = csr.offsets[src + 1] as usize;
        for &dst in &csr.targets[start..end] {
            if (dst.0 as usize) < n {
                let slot = cursors[dst.0 as usize].fetch_add(1, Ordering::Relaxed) as usize;
                targets_atomic[slot].store(src as u32, Ordering::Relaxed);
            }
        }
    });

    let targets: Vec<NodeId> = targets_atomic
        .into_par_iter()
        .map(|a| NodeId(a.into_inner()))
        .collect();

    OwnedCsr { offsets, targets }
}

pub fn reachable_from(
    graph: &MmapGraph,
    layer: EdgeLayer,
    seeds: &[NodeId],
) -> Option<(usize, usize)> {
    let csr = graph.edge_layer(layer)?;
    Some(bfs_reachable(csr, seeds))
}

pub fn reachable_from_parallel(
    graph: &MmapGraph,
    layer: EdgeLayer,
    seeds: &[NodeId],
) -> Option<(usize, usize)> {
    let csr = graph.edge_layer(layer)?;
    Some(bfs_reachable_parallel(csr, seeds))
}
