use crate::shard::TuShard;
use anyhow::{ensure, Context, Result};
use cpg_core::{
    align_up, FileHeader, NodeId, NodeKind, SectionEntry, SectionTag, Span, SymbolId, ALIGN,
    FORMAT_VERSION, MAGIC,
};
use memmap2::MmapMut;
use rayon::prelude::*;
use std::collections::BTreeSet;
use std::fs::{self, OpenOptions};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

static SLAB_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone)]
pub struct MergeStats {
    pub num_nodes: usize,
    pub num_edges: usize,
    pub num_symbols: usize,
    pub slab_bytes: usize,
    pub string_merge_time: Duration,
    pub csr_prefix_time: Duration,
    pub direct_mmap_write_time: Duration,
    pub total_time: Duration,
}

/// Synthetic global node synthesized by whole-program passes (e.g., `State`, `Event`, `StmTransition`, `MsgChannel`).
#[derive(Debug, Clone)]
pub struct SyntheticNode {
    pub kind: NodeKind,
    pub flags: u8,
    pub sym: String,
    pub ty: String,
    pub span: Span,
}

/// Cross-TU or synthetic edge `(global_src, global_dst)` for a specific `EdgeLayer`.
#[derive(Debug, Clone)]
pub struct GlobalEdgeList {
    pub layer_id: u32,
    pub edges: Vec<(u32, u32)>,
}

struct LayerPlan {
    layer_id: u32,
    offsets: Vec<u32>,
    num_edges: usize,
}

/// Convenience wrapper merging TU shards without extra synthetic nodes/edges.
pub fn merge_and_write_slab(shards: &[TuShard], out_path: impl AsRef<Path>) -> Result<MergeStats> {
    merge_and_write_slab_with_extras(shards, &[], &[], out_path)
}

/// Zero-intermediate-copy, parallel merger supporting both per-TU shards and whole-program
/// synthesized nodes (STM States/Events/Transitions, MsgChannels) and cross-TU edges
/// (Cross-TU Call, IndirectCall, StateTransition, MsgFlow, PointsTo, Interprocedural DataFlow).
pub fn merge_and_write_slab_with_extras(
    shards: &[TuShard],
    extra_nodes: &[SyntheticNode],
    extra_edges: &[GlobalEdgeList],
    out_path: impl AsRef<Path>,
) -> Result<MergeStats> {
    let t_total = Instant::now();
    let out_path = out_path.as_ref();

    // 1. Prefix sum node offsets per shard + synthetic tail.
    let mut node_bases = Vec::with_capacity(shards.len() + 2);
    let mut total_tu_nodes = 0usize;
    for s in shards {
        node_bases.push(
            u32::try_from(total_tu_nodes).context("total_tu_nodes exceeds u32::MAX")?,
        );
        total_tu_nodes = total_tu_nodes
            .checked_add(s.num_nodes())
            .context("total_tu_nodes overflow")?;
    }
    node_bases.push(u32::try_from(total_tu_nodes).context("total_tu_nodes exceeds u32::MAX")?);
    let total_nodes = total_tu_nodes
        .checked_add(extra_nodes.len())
        .context("total_nodes overflow")?;
    ensure!(
        total_nodes <= u32::MAX as usize,
        "total_nodes {} exceeds u32::MAX",
        total_nodes
    );

    // 2. Parallel global string table merge & deduplication (TU shards + extra synthetic nodes).
    let t_str = Instant::now();
    let total_local_syms: usize = shards.iter().map(|s| s.num_symbols()).sum();
    let mut entries: Vec<(&[u8], u32, u32)> =
        Vec::with_capacity(total_local_syms + extra_nodes.len() * 2);
    for (shard_idx, s) in shards.iter().enumerate() {
        for local_id in 0..s.num_symbols() as u32 {
            entries.push((s.symbol_bytes(local_id), shard_idx as u32, local_id));
        }
    }
    let extra_tag = u32::MAX;
    for (idx, n) in extra_nodes.iter().enumerate() {
        if !n.sym.is_empty() {
            entries.push((n.sym.as_bytes(), extra_tag, (idx as u32) * 2));
        }
        if !n.ty.is_empty() {
            entries.push((n.ty.as_bytes(), extra_tag, (idx as u32) * 2 + 1));
        }
    }
    entries.par_sort_unstable_by(|a, b| a.0.cmp(b.0));

    let mut sym_remap: Vec<Vec<SymbolId>> = shards
        .iter()
        .map(|s| vec![SymbolId::NONE; s.num_symbols()])
        .collect();
    let mut extra_sym_ids = vec![SymbolId::NONE; extra_nodes.len()];
    let mut extra_ty_ids = vec![SymbolId::NONE; extra_nodes.len()];

    let mut global_str_offsets = Vec::with_capacity(entries.len() / 2 + 1);
    let mut global_str_bytes = Vec::with_capacity(entries.len() * 12);
    global_str_offsets.push(0u32);

    let mut current_global_id: Option<u32> = None;
    let mut prev_bytes: Option<&[u8]> = None;

    for (bytes, shard_idx, local_id) in entries {
        let gid = if prev_bytes == Some(bytes) {
            current_global_id.unwrap()
        } else {
            let new_gid = u32::try_from(global_str_offsets.len() - 1)
                .context("global symbol count exceeds u32::MAX")?;
            global_str_bytes.extend_from_slice(bytes);
            let new_off = u32::try_from(global_str_bytes.len())
                .context("global string pool exceeds 4GiB (u32::MAX)")?;
            global_str_offsets.push(new_off);
            prev_bytes = Some(bytes);
            current_global_id = Some(new_gid);
            new_gid
        };
        if shard_idx == extra_tag {
            let n_idx = (local_id / 2) as usize;
            if (local_id & 1) == 0 {
                extra_sym_ids[n_idx] = SymbolId(gid);
            } else {
                extra_ty_ids[n_idx] = SymbolId(gid);
            }
        } else {
            sym_remap[shard_idx as usize][local_id as usize] = SymbolId(gid);
        }
    }
    let num_symbols = global_str_offsets.len() - 1;
    let string_merge_time = t_str.elapsed();

    // 3. Degree count + prefix-sum CSR offsets per edge layer (TU edges + cross-TU extra edges).
    let t_csr = Instant::now();
    let mut layer_ids = BTreeSet::new();
    for s in shards {
        for (lid, _) in &s.edges {
            layer_ids.insert(*lid);
        }
    }
    for ex in extra_edges {
        if !ex.edges.is_empty() {
            layer_ids.insert(ex.layer_id);
        }
    }

    let mut total_edges = 0usize;
    let mut layer_plans = Vec::with_capacity(layer_ids.len());

    for layer_id in layer_ids {
        let mut degrees = vec![0u32; total_nodes];

        // Zero-atomic parallel degree count for intra-TU edges
        {
            let tu_deg_slice = &mut degrees[..total_tu_nodes];
            let deg_slices = split_disjoint_mut_by_nodes(tu_deg_slice, shards);
            shards
                .par_iter()
                .zip(deg_slices.into_par_iter())
                .for_each(|(s, local_deg)| {
                    let n_local = local_deg.len();
                    if let Ok(pos) = s.edges.binary_search_by_key(&layer_id, |(lid, _)| *lid) {
                        for &(src, dst) in &s.edges[pos].1 {
                            if (src as usize) < n_local && (dst as usize) < n_local {
                                local_deg[src as usize] += 1;
                            }
                        }
                    }
                });
        }

        // Add cross-TU / synthetic edges for this layer
        for ex in extra_edges {
            if ex.layer_id == layer_id {
                for &(src, dst) in &ex.edges {
                    if (src as usize) < total_nodes && (dst as usize) < total_nodes {
                        degrees[src as usize] += 1;
                    }
                }
            }
        }

        let mut offsets = Vec::with_capacity(total_nodes + 1);
        let mut acc = 0u32;
        offsets.push(0);
        for d in degrees {
            acc = acc.checked_add(d).context("edge count overflowed u32")?;
            offsets.push(acc);
        }
        let num_edges = acc as usize;
        total_edges += num_edges;
        layer_plans.push(LayerPlan {
            layer_id,
            offsets,
            num_edges,
        });
    }
    let csr_prefix_time = t_csr.elapsed();

    // 4. Layout 64B-aligned sections & Direct-to-MmapMut parallel write.
    let t_mmap = Instant::now();
    let mut section_specs: Vec<(SectionTag, u32, u64, usize)> = Vec::new();
    section_specs.push((
        SectionTag::StrOffsets,
        0,
        global_str_offsets.len() as u64,
        global_str_offsets.len() * std::mem::size_of::<u32>(),
    ));
    section_specs.push((
        SectionTag::StrBytes,
        0,
        global_str_bytes.len() as u64,
        global_str_bytes.len(),
    ));
    section_specs.push((SectionTag::NodeKind, 0, total_nodes as u64, total_nodes));
    section_specs.push((SectionTag::NodeFlags, 0, total_nodes as u64, total_nodes));
    section_specs.push((
        SectionTag::NodeSym,
        0,
        total_nodes as u64,
        total_nodes * std::mem::size_of::<SymbolId>(),
    ));
    section_specs.push((
        SectionTag::NodeType,
        0,
        total_nodes as u64,
        total_nodes * std::mem::size_of::<SymbolId>(),
    ));
    section_specs.push((
        SectionTag::NodeSpan,
        0,
        total_nodes as u64,
        total_nodes * std::mem::size_of::<Span>(),
    ));
    for plan in &layer_plans {
        section_specs.push((
            SectionTag::CsrOffsets,
            plan.layer_id,
            plan.offsets.len() as u64,
            plan.offsets.len() * std::mem::size_of::<u32>(),
        ));
        section_specs.push((
            SectionTag::CsrTargets,
            plan.layer_id,
            plan.num_edges as u64,
            plan.num_edges * std::mem::size_of::<NodeId>(),
        ));
    }

    let num_sections = section_specs.len();
    let section_table_offset = align_up(std::mem::size_of::<FileHeader>(), ALIGN);
    let section_table_bytes = num_sections * std::mem::size_of::<SectionEntry>();
    let mut cursor = align_up(section_table_offset + section_table_bytes, ALIGN);

    let mut section_entries = Vec::with_capacity(num_sections);
    for &(tag, layer_id, count, byte_len) in &section_specs {
        section_entries.push(SectionEntry {
            tag: tag as u32,
            layer_id,
            count,
            offset: cursor as u64,
            byte_len: byte_len as u64,
        });
        cursor = align_up(cursor + byte_len, ALIGN);
    }
    let total_size = cursor;

    let header = FileHeader {
        magic: MAGIC,
        version: FORMAT_VERSION,
        flags: 0,
        num_nodes: total_nodes as u32,
        num_symbols: num_symbols as u32,
        num_sections: num_sections as u32,
        _pad: 0,
        section_table_offset: section_table_offset as u64,
        total_size: total_size as u64,
        _reserved: [0u8; 16],
    };

    if let Some(parent) = out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)?;
        }
    }
    let seq = SLAB_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let fname = out_path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("cpg");
    let tmp_path = out_path.with_file_name(format!(
        "{}.{}.{}.slab.tmp",
        fname,
        std::process::id(),
        seq
    ));

    let write_res = (|| -> Result<()> {
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(true)
            .open(&tmp_path)?;
        file.set_len(total_size as u64)?;

        let mut mmap = unsafe { MmapMut::map_mut(&file)? };

        mmap[..std::mem::size_of::<FileHeader>()].copy_from_slice(bytemuck::bytes_of(&header));
        mmap[section_table_offset..section_table_offset + section_table_bytes]
            .copy_from_slice(bytemuck::cast_slice(&section_entries));

        let data_start = section_entries
            .first()
            .map(|s| s.offset as usize)
            .unwrap_or(total_size);
        let mut rest = &mut mmap[data_start..];
        let mut cur_pos = data_start;
        let mut section_bufs: Vec<&mut [u8]> = Vec::with_capacity(num_sections);

        for entry in &section_entries {
            let gap = (entry.offset as usize) - cur_pos;
            let (_, after_gap) = rest.split_at_mut(gap);
            let (dst, remaining) = after_gap.split_at_mut(entry.byte_len as usize);
            section_bufs.push(dst);
            rest = remaining;
            cur_pos = (entry.offset as usize) + (entry.byte_len as usize);
        }

        let mut iter = section_bufs.into_iter();
        let dst_str_offsets = iter.next().unwrap();
        let dst_str_bytes = iter.next().unwrap();
        let dst_node_kind = iter.next().unwrap();
        let dst_node_flags = iter.next().unwrap();
        let dst_node_sym: &mut [SymbolId] = bytemuck::cast_slice_mut(iter.next().unwrap());
        let dst_node_type: &mut [SymbolId] = bytemuck::cast_slice_mut(iter.next().unwrap());
        let dst_node_span: &mut [Span] = bytemuck::cast_slice_mut(iter.next().unwrap());

        let mut csr_dsts: Vec<(&LayerPlan, &mut [u8], &mut [NodeId])> =
            Vec::with_capacity(layer_plans.len());
        for plan in &layer_plans {
            let dst_off = iter.next().unwrap();
            let dst_tgt: &mut [NodeId] = bytemuck::cast_slice_mut(iter.next().unwrap());
            csr_dsts.push((plan, dst_off, dst_tgt));
        }

        let node_bases_ref = &node_bases;

        rayon::scope(|scope| {
            scope.spawn(|_| {
                dst_str_offsets.copy_from_slice(bytemuck::cast_slice(&global_str_offsets));
                dst_str_bytes.copy_from_slice(&global_str_bytes);
            });

            scope.spawn(|_| {
                let (tu_k, ex_k) = dst_node_kind.split_at_mut(total_tu_nodes);
                let (tu_f, ex_f) = dst_node_flags.split_at_mut(total_tu_nodes);
                let (tu_s, ex_s) = dst_node_sym.split_at_mut(total_tu_nodes);
                let (tu_t, ex_t) = dst_node_type.split_at_mut(total_tu_nodes);
                let (tu_p, ex_p) = dst_node_span.split_at_mut(total_tu_nodes);

                let kind_slices = split_disjoint_mut_by_nodes(tu_k, shards);
                let flags_slices = split_disjoint_mut_by_nodes(tu_f, shards);
                let sym_slices = split_disjoint_mut_by_nodes(tu_s, shards);
                let type_slices = split_disjoint_mut_by_nodes(tu_t, shards);
                let span_slices = split_disjoint_mut_by_nodes(tu_p, shards);

                (
                    shards.par_iter(),
                    sym_remap.par_iter(),
                    kind_slices.into_par_iter(),
                    flags_slices.into_par_iter(),
                    sym_slices.into_par_iter(),
                    type_slices.into_par_iter(),
                    span_slices.into_par_iter(),
                )
                    .into_par_iter()
                    .for_each(|(s, remap, dk, df, dsym, dty, dsp)| {
                        dk.copy_from_slice(&s.node_kind);
                        df.copy_from_slice(&s.node_flags);
                        dsp.copy_from_slice(&s.node_span);
                        for (d, &src_id) in dsym.iter_mut().zip(s.node_sym.iter()) {
                            *d = if src_id == SymbolId::NONE {
                                SymbolId::NONE
                            } else {
                                remap[src_id.0 as usize]
                            };
                        }
                        for (d, &ty_id) in dty.iter_mut().zip(s.node_type.iter()) {
                            *d = if ty_id == SymbolId::NONE {
                                SymbolId::NONE
                            } else {
                                remap[ty_id.0 as usize]
                            };
                        }
                    });

                // Write synthetic nodes tail
                for (i, n) in extra_nodes.iter().enumerate() {
                    ex_k[i] = n.kind.as_u8();
                    ex_f[i] = n.flags;
                    ex_s[i] = extra_sym_ids[i];
                    ex_t[i] = extra_ty_ids[i];
                    ex_p[i] = n.span;
                }
            });

            // Scatter CSR targets per edge layer straight into MmapMut
            for (plan, dst_off, dst_tgt) in csr_dsts {
                scope.spawn(move |_| {
                    dst_off.copy_from_slice(bytemuck::cast_slice(&plan.offsets));
                    let has_extras = extra_edges
                        .iter()
                        .any(|ex| ex.layer_id == plan.layer_id && !ex.edges.is_empty());

                    if !has_extras {
                        // Fast path: 100% zero-atomic disjoint per-shard scatter straight into MmapMut
                        let mut shard_tgt_slices: Vec<&mut [NodeId]> =
                            Vec::with_capacity(shards.len());
                        let mut rem = dst_tgt;
                        for t in 0..shards.len() {
                            let e_start = plan.offsets[node_bases_ref[t] as usize] as usize;
                            let e_end = plan.offsets[node_bases_ref[t + 1] as usize] as usize;
                            let (head, tail) = rem.split_at_mut(e_end - e_start);
                            shard_tgt_slices.push(head);
                            rem = tail;
                        }
                        shards
                            .par_iter()
                            .enumerate()
                            .zip(shard_tgt_slices.into_par_iter())
                            .for_each(|((t, s), local_targets)| {
                                if let Ok(pos) = s
                                    .edges
                                    .binary_search_by_key(&plan.layer_id, |(lid, _)| *lid)
                                {
                                    let n_local = s.num_nodes();
                                    let n_base = node_bases_ref[t] as usize;
                                    let e_base = plan.offsets[n_base];
                                    let mut local_cur: Vec<u32> = plan.offsets
                                        [n_base..n_base + n_local]
                                        .iter()
                                        .map(|&off| off - e_base)
                                        .collect();
                                    let n_base_u32 = node_bases_ref[t];
                                    for &(src, dst) in &s.edges[pos].1 {
                                        if (src as usize) < n_local && (dst as usize) < n_local {
                                            let slot = local_cur[src as usize] as usize;
                                            local_cur[src as usize] = (slot + 1) as u32;
                                            local_targets[slot] = NodeId(n_base_u32 + dst);
                                        }
                                    }
                                }
                            });
                    } else {
                        // General path: intra-TU + cross-TU extra edges using flat cursor
                        let mut cur = plan.offsets[..total_nodes].to_vec();
                        for (t, s) in shards.iter().enumerate() {
                            let base = node_bases_ref[t];
                            let n_local = s.num_nodes();
                            if let Ok(pos) = s
                                .edges
                                .binary_search_by_key(&plan.layer_id, |(lid, _)| *lid)
                            {
                                for &(src, dst) in &s.edges[pos].1 {
                                    if (src as usize) < n_local && (dst as usize) < n_local {
                                        let g_src = (base + src) as usize;
                                        let slot = cur[g_src] as usize;
                                        cur[g_src] = (slot + 1) as u32;
                                        dst_tgt[slot] = NodeId(base + dst);
                                    }
                                }
                            }
                        }
                        for ex in extra_edges {
                            if ex.layer_id == plan.layer_id {
                                for &(src, dst) in &ex.edges {
                                    if (src as usize) < total_nodes && (dst as usize) < total_nodes
                                    {
                                        let slot = cur[src as usize] as usize;
                                        cur[src as usize] = (slot + 1) as u32;
                                        dst_tgt[slot] = NodeId(dst);
                                    }
                                }
                            }
                        }
                    }
                });
            }
        });

        mmap.flush()?;
        Ok(())
    })();
    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(e);
    }
    if let Err(e) = fs::rename(&tmp_path, out_path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(e.into());
    }
    let direct_mmap_write_time = t_mmap.elapsed();

    Ok(MergeStats {
        num_nodes: total_nodes,
        num_edges: total_edges,
        num_symbols,
        slab_bytes: total_size,
        string_merge_time,
        csr_prefix_time,
        direct_mmap_write_time,
        total_time: t_total.elapsed(),
    })
}

fn split_disjoint_mut_by_nodes<'a, T>(mut buf: &'a mut [T], shards: &[TuShard]) -> Vec<&'a mut [T]> {
    let mut out = Vec::with_capacity(shards.len());
    for s in shards {
        let (head, tail) = buf.split_at_mut(s.num_nodes());
        out.push(head);
        buf = tail;
    }
    out
}
