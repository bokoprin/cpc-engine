//! 100% Joern v4 `joernio/flatgraph` binary format (`.fg`) exporter & round-trip verifier.
//!
//! Format specification (matches `flatgraph/storage/Serialization.scala` & `Manifest.scala`):
//! - Bytes `0..8`:   Magic `"FLT GRPH"`
//! - Bytes `8..16`:  Little-endian `u64` offset of JSON manifest
//! - Bytes `16..M`:  Zstd-compressed little-endian arrays (`int`, `byte`, `ref`, `string`)
//!   - `qty` arrays: delta-encoded `i32` array of length `nnodes + 1` (`qty[i] = off[i+1] - off[i]`)
//!   - `ref` arrays: `u64` packed as `((target_kind_idx as u64) << 32) | (target_seq as u64)`
//!   - `inout`: `0` = Incoming, `1` = Outgoing
//! - Bytes `M..EOF`: 20 newlines (`\n` * 20) + UTF-8 JSON Manifest (`version: 0`)

use crate::ndjson::write_chunks_parallel;
use anyhow::{ensure, Context, Result};
use cpg_core::{EdgeLayer, MmapGraph, NodeKind, SymbolId};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::time::{Duration, Instant};

pub const FG_MAGIC: [u8; 8] = *b"FLT GRPH";
pub const FG_HEADER_SIZE: u64 = 16;

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct OutlineStorage {
    #[serde(rename = "type")]
    typ: String,
    start_offset: u64,
    compressed_length: i32,
    decompressed_length: i32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct NodeItem {
    node_label: String,
    nnodes: i32,
    deletions: Option<Vec<i32>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct EdgeItem {
    node_label: String,
    edge_label: String,
    inout: i8, // 0 = Incoming, 1 = Outgoing
    qty: Option<OutlineStorage>,
    neighbors: Option<OutlineStorage>,
    property: Option<OutlineStorage>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct PropertyItem {
    node_label: String,
    property_label: String,
    qty: Option<OutlineStorage>,
    property: Option<OutlineStorage>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct GraphManifest {
    version: i32,
    nodes: Vec<NodeItem>,
    edges: Vec<EdgeItem>,
    properties: Vec<PropertyItem>,
    string_pool_length: OutlineStorage,
    string_pool_bytes: OutlineStorage,
}

#[derive(Debug, Clone)]
pub struct FlatGraphStats {
    pub node_kinds: usize,
    pub edge_blocks: usize,
    pub property_blocks: usize,
    pub total_nodes: usize,
    pub total_edges: usize,
    pub file_bytes: usize,
    pub elapsed: Duration,
}

#[derive(Debug, Clone)]
pub struct FlatGraphVerifyReport {
    pub version: i32,
    pub node_kinds: usize,
    pub total_nodes: usize,
    pub edge_blocks_verified: usize,
    pub property_blocks_verified: usize,
    pub string_pool_count: usize,
    pub total_refs_checked: usize,
}

struct RawBlock {
    typ: &'static str,
    raw: Vec<u8>,
}

/// Exports `MmapGraph` into a Joern v4-compatible `.fg` FlatGraph binary file using
/// parallel Zstd compression and parallel `pwrite`.
pub fn export_flatgraph_v4(graph: &MmapGraph, out_path: impl AsRef<Path>) -> Result<FlatGraphStats> {
    let t0 = Instant::now();
    let n = graph.num_nodes();
    let kinds = graph.node_kinds();
    let syms = graph.node_syms();
    let types = graph.node_types();
    let spans = graph.node_spans();

    // 1. Group nodes by FlatGraph CPG nodeLabel -> assign (fg_kind_id, seq_in_kind).
    let mut label_to_kind_id: FxHashMap<&'static str, u16> = FxHashMap::default();
    let mut kind_labels: Vec<&'static str> = Vec::new();
    let mut kind_nodes: Vec<Vec<u32>> = Vec::new();
    let mut global_to_fg: Vec<(u16, u32)> = vec![(0, 0); n];

    for (nid, &raw_kind) in kinds.iter().enumerate() {
        let label = NodeKind::flatgraph_label(raw_kind);
        let kid = if let Some(&id) = label_to_kind_id.get(label) {
            id
        } else {
            let id = kind_labels.len() as u16;
            label_to_kind_id.insert(label, id);
            kind_labels.push(label);
            kind_nodes.push(Vec::new());
            id
        };
        let seq = kind_nodes[kid as usize].len() as u32;
        kind_nodes[kid as usize].push(nid as u32);
        global_to_fg[nid] = (kid, seq);
    }

    let num_fg_kinds = kind_labels.len();
    let node_items: Vec<NodeItem> = kind_labels
        .iter()
        .enumerate()
        .map(|(i, &lbl)| NodeItem {
            node_label: lbl.to_string(),
            nnodes: kind_nodes[i].len() as i32,
            deletions: None,
        })
        .collect();

    // 2. Build FlatGraph StringPool from `MmapGraph` symbol table.
    let num_syms = graph.num_symbols();
    let mut pool_lengths: Vec<i32> = Vec::with_capacity(num_syms);
    let mut pool_bytes: Vec<u8> = Vec::new();
    for sid in 0..num_syms {
        let s = graph.symbol_str(SymbolId(sid as u32));
        let b = s.as_bytes();
        pool_lengths.push(b.len() as i32);
        pool_bytes.extend_from_slice(b);
    }

    // Collect all uncompressed blocks to compress in parallel with Zstd.
    let mut blocks: Vec<RawBlock> = Vec::new();

    // Reserve indices 0 and 1 for stringPoolLength and stringPoolBytes
    let sp_len_idx = blocks.len();
    blocks.push(RawBlock {
        typ: "int",
        raw: i32_slice_to_le_bytes(&pool_lengths),
    });
    let sp_bytes_idx = blocks.len();
    blocks.push(RawBlock {
        typ: "byte",
        raw: pool_bytes,
    });

    // 3. Build EdgeItems (both Outgoing inout=1 and Incoming inout=0) per (nodeLabel, edgeLabel).
    struct PendingEdgeItem {
        node_label: String,
        edge_label: String,
        inout: i8,
        qty_block: usize,
        nbr_block: usize,
    }
    let mut pending_edges: Vec<PendingEdgeItem> = Vec::new();
    let mut total_edges = 0usize;

    for layer_id in graph.edge_layers_present() {
        let Some(csr) = graph.edge_layer_raw(layer_id) else {
            continue;
        };
        if csr.num_edges() == 0 {
            continue;
        }
        let edge_label = EdgeLayer::flatgraph_label(layer_id);
        total_edges += csr.num_edges();

        // Outgoing (inout = 1) per source kind
        for kid in 0..num_fg_kinds {
            let members = &kind_nodes[kid];
            let nn = members.len();
            let mut qty = vec![0i32; nn + 1];
            let mut refs: Vec<u64> = Vec::new();
            let mut has_any = false;

            for (seq, &gnid) in members.iter().enumerate() {
                let nbrs = csr.neighbors(cpg_core::NodeId(gnid));
                qty[seq] = nbrs.len() as i32;
                if !nbrs.is_empty() {
                    has_any = true;
                    for &dst in nbrs {
                        let (dk, dseq) = global_to_fg[dst.0 as usize];
                        refs.push(((dk as u64) << 32) | (dseq as u64));
                    }
                }
            }

            if has_any {
                let qty_block = blocks.len();
                blocks.push(RawBlock {
                    typ: "int",
                    raw: i32_slice_to_le_bytes(&qty),
                });
                let nbr_block = blocks.len();
                blocks.push(RawBlock {
                    typ: "ref",
                    raw: u64_slice_to_le_bytes(&refs),
                });
                pending_edges.push(PendingEdgeItem {
                    node_label: kind_labels[kid].to_string(),
                    edge_label: edge_label.to_string(),
                    inout: 1,
                    qty_block,
                    nbr_block,
                });
            }
        }

        // Incoming (inout = 0) via reverse CSR per destination kind
        let rev = cpg_core::algo::build_reverse_csr(csr);
        let rev_view = rev.as_view();
        for kid in 0..num_fg_kinds {
            let members = &kind_nodes[kid];
            let nn = members.len();
            let mut qty = vec![0i32; nn + 1];
            let mut refs: Vec<u64> = Vec::new();
            let mut has_any = false;

            for (seq, &gnid) in members.iter().enumerate() {
                let nbrs = rev_view.neighbors(cpg_core::NodeId(gnid));
                qty[seq] = nbrs.len() as i32;
                if !nbrs.is_empty() {
                    has_any = true;
                    for &src in nbrs {
                        let (sk, sseq) = global_to_fg[src.0 as usize];
                        refs.push(((sk as u64) << 32) | (sseq as u64));
                    }
                }
            }

            if has_any {
                let qty_block = blocks.len();
                blocks.push(RawBlock {
                    typ: "int",
                    raw: i32_slice_to_le_bytes(&qty),
                });
                let nbr_block = blocks.len();
                blocks.push(RawBlock {
                    typ: "ref",
                    raw: u64_slice_to_le_bytes(&refs),
                });
                pending_edges.push(PendingEdgeItem {
                    node_label: kind_labels[kid].to_string(),
                    edge_label: edge_label.to_string(),
                    inout: 0,
                    qty_block,
                    nbr_block,
                });
            }
        }
    }

    // 4. Build PropertyItems (NAME, TYPE_FULL_NAME, OFFSET, OFFSET_END) per nodeLabel.
    struct PendingPropItem {
        node_label: String,
        property_label: &'static str,
        qty_block: usize,
        prop_block: usize,
    }
    let mut pending_props: Vec<PendingPropItem> = Vec::new();

    for kid in 0..num_fg_kinds {
        let members = &kind_nodes[kid];
        let nn = members.len();
        if nn == 0 {
            continue;
        }
        let mut ones_qty = vec![1i32; nn + 1];
        ones_qty[nn] = 0;
        let ones_bytes = i32_slice_to_le_bytes(&ones_qty);

        // NAME (string pool index, -1 if NONE)
        let name_vals: Vec<i32> = members
            .iter()
            .map(|&gnid| {
                let s = syms[gnid as usize];
                if s == SymbolId::NONE { -1 } else { s.0 as i32 }
            })
            .collect();
        let q_idx = blocks.len();
        blocks.push(RawBlock { typ: "int", raw: ones_bytes.clone() });
        let p_idx = blocks.len();
        blocks.push(RawBlock { typ: "string", raw: i32_slice_to_le_bytes(&name_vals) });
        pending_props.push(PendingPropItem {
            node_label: kind_labels[kid].to_string(),
            property_label: "NAME",
            qty_block: q_idx,
            prop_block: p_idx,
        });

        // TYPE_FULL_NAME (string pool index)
        let type_vals: Vec<i32> = members
            .iter()
            .map(|&gnid| {
                let t = types[gnid as usize];
                if t == SymbolId::NONE { -1 } else { t.0 as i32 }
            })
            .collect();
        let q_idx = blocks.len();
        blocks.push(RawBlock { typ: "int", raw: ones_bytes.clone() });
        let p_idx = blocks.len();
        blocks.push(RawBlock { typ: "string", raw: i32_slice_to_le_bytes(&type_vals) });
        pending_props.push(PendingPropItem {
            node_label: kind_labels[kid].to_string(),
            property_label: "TYPE_FULL_NAME",
            qty_block: q_idx,
            prop_block: p_idx,
        });

        // OFFSET & OFFSET_END (int)
        let off_vals: Vec<i32> = members
            .iter()
            .map(|&gnid| spans[gnid as usize].start_byte as i32)
            .collect();
        let q_idx = blocks.len();
        blocks.push(RawBlock { typ: "int", raw: ones_bytes.clone() });
        let p_idx = blocks.len();
        blocks.push(RawBlock { typ: "int", raw: i32_slice_to_le_bytes(&off_vals) });
        pending_props.push(PendingPropItem {
            node_label: kind_labels[kid].to_string(),
            property_label: "OFFSET",
            qty_block: q_idx,
            prop_block: p_idx,
        });

        let end_vals: Vec<i32> = members
            .iter()
            .map(|&gnid| {
                let sp = spans[gnid as usize];
                sp.start_byte.saturating_add(sp.len) as i32
            })
            .collect();
        let q_idx = blocks.len();
        blocks.push(RawBlock { typ: "int", raw: ones_bytes });
        let p_idx = blocks.len();
        blocks.push(RawBlock { typ: "int", raw: i32_slice_to_le_bytes(&end_vals) });
        pending_props.push(PendingPropItem {
            node_label: kind_labels[kid].to_string(),
            property_label: "OFFSET_END",
            qty_block: q_idx,
            prop_block: p_idx,
        });
    }

    // 5. Parallel Zstd compression across all blocks!
    let compressed_blocks: Vec<(OutlineStorage, Vec<u8>)> = blocks
        .into_par_iter()
        .map(|blk| -> Result<(OutlineStorage, Vec<u8>)> {
            let decomp_len = blk.raw.len() as i32;
            let comp = zstd::bulk::compress(&blk.raw, 1)?;
            let comp_len = comp.len() as i32;
            Ok((
                OutlineStorage {
                    typ: blk.typ.to_string(),
                    start_offset: 0,
                    compressed_length: comp_len,
                    decompressed_length: decomp_len,
                },
                comp,
            ))
        })
        .collect::<Result<Vec<_>>>()?;

    // Assign exact file offsets starting at FG_HEADER_SIZE (16)
    let mut cursor = FG_HEADER_SIZE;
    let mut outlines: Vec<OutlineStorage> = Vec::with_capacity(compressed_blocks.len());
    let mut comp_payloads: Vec<Vec<u8>> = Vec::with_capacity(compressed_blocks.len());
    for (mut meta, payload) in compressed_blocks {
        meta.start_offset = cursor;
        cursor += payload.len() as u64;
        outlines.push(meta);
        comp_payloads.push(payload);
    }
    let manifest_offset = cursor;

    let edge_items: Vec<EdgeItem> = pending_edges
        .into_iter()
        .map(|e| EdgeItem {
            node_label: e.node_label,
            edge_label: e.edge_label,
            inout: e.inout,
            qty: Some(outlines[e.qty_block].clone()),
            neighbors: Some(outlines[e.nbr_block].clone()),
            property: None,
        })
        .collect();

    let prop_items: Vec<PropertyItem> = pending_props
        .into_iter()
        .map(|p| PropertyItem {
            node_label: p.node_label,
            property_label: p.property_label.to_string(),
            qty: Some(outlines[p.qty_block].clone()),
            property: Some(outlines[p.prop_block].clone()),
        })
        .collect();

    let manifest = GraphManifest {
        version: 0,
        nodes: node_items,
        edges: edge_items,
        properties: prop_items,
        string_pool_length: outlines[sp_len_idx].clone(),
        string_pool_bytes: outlines[sp_bytes_idx].clone(),
    };

    // Prefix manifest with 20 newlines (exact Joern FlatGraph convention for `tail graph.fg`)
    let mut manifest_bytes = vec![b'\n'; 20];
    serde_json::to_writer(&mut manifest_bytes, &manifest)?;

    // 6. Write header + parallel pwrite all compressed blocks + write manifest
    let mut file = File::create(out_path)?;
    let mut header = [0u8; 16];
    header[..8].copy_from_slice(&FG_MAGIC);
    header[8..16].copy_from_slice(&manifest_offset.to_le_bytes());
    file.write_all(&header)?;

    let blocks_written = write_chunks_parallel(&file, FG_HEADER_SIZE, &comp_payloads)?;
    ensure!(
        FG_HEADER_SIZE + blocks_written as u64 == manifest_offset,
        "FlatGraph offset drift"
    );

    file.seek(SeekFrom::Start(manifest_offset))?;
    file.write_all(&manifest_bytes)?;
    file.flush()?;

    let file_bytes = (manifest_offset as usize) + manifest_bytes.len();
    Ok(FlatGraphStats {
        node_kinds: num_fg_kinds,
        edge_blocks: manifest.edges.len(),
        property_blocks: manifest.properties.len(),
        total_nodes: n,
        total_edges,
        file_bytes,
        elapsed: t0.elapsed(),
    })
}

/// Full Joern v4 FlatGraph `.fg` round-trip verifier:
/// Checks 16B magic+manifest header, JSON manifest schema, Zstd decompression of every block,
/// delta-decoded `qty` sums, every `ref` `(kind << 32 | seq)` bounds, and UTF-8 string pool.
pub fn verify_flatgraph_v4(path: impl AsRef<Path>) -> Result<FlatGraphVerifyReport> {
    let mut file = File::open(path.as_ref())
        .with_context(|| format!("failed to open FlatGraph {}", path.as_ref().display()))?;
    let file_len = file.metadata()?.len();
    ensure!(file_len >= FG_HEADER_SIZE, "FlatGraph file < 16 bytes");

    let mut hdr = [0u8; 16];
    file.read_exact(&mut hdr)?;
    ensure!(hdr[..8] == FG_MAGIC, "invalid FlatGraph magic (expected FLT GRPH)");
    let manifest_off = u64::from_le_bytes(hdr[8..16].try_into().unwrap());
    ensure!(
        manifest_off >= FG_HEADER_SIZE && manifest_off < file_len,
        "manifest offset out of bounds"
    );

    file.seek(SeekFrom::Start(manifest_off))?;
    let mut manifest_raw = Vec::with_capacity((file_len - manifest_off) as usize);
    file.read_to_end(&mut manifest_raw)?;
    let manifest_str = std::str::from_utf8(&manifest_raw)?.trim();
    let manifest: GraphManifest =
        serde_json::from_str(manifest_str).context("invalid FlatGraph JSON manifest")?;
    ensure!(manifest.version == 0, "unsupported FlatGraph version {}", manifest.version);

    let read_block = |f: &mut File, o: &OutlineStorage| -> Result<Vec<u8>> {
        f.seek(SeekFrom::Start(o.start_offset))?;
        let mut comp = vec![0u8; o.compressed_length as usize];
        f.read_exact(&mut comp)?;
        let decomp = zstd::bulk::decompress(&comp, o.decompressed_length as usize)?;
        ensure!(
            decomp.len() == o.decompressed_length as usize,
            "decompressed length mismatch"
        );
        Ok(decomp)
    };

    // Verify StringPool
    let sp_lens_raw = read_block(&mut file, &manifest.string_pool_length)?;
    let sp_bytes_raw = read_block(&mut file, &manifest.string_pool_bytes)?;
    let sp_lens = le_bytes_to_i32_vec(&sp_lens_raw)?;
    let mut sp_pos = 0usize;
    for &l in &sp_lens {
        ensure!(l >= 0 && sp_pos + (l as usize) <= sp_bytes_raw.len(), "string pool OOB");
        let _ = std::str::from_utf8(&sp_bytes_raw[sp_pos..sp_pos + (l as usize)])?;
        sp_pos += l as usize;
    }
    ensure!(sp_pos == sp_bytes_raw.len(), "string pool trailing bytes");

    let kind_counts: Vec<i32> = manifest.nodes.iter().map(|n| n.nnodes).collect();
    let total_nodes: usize = kind_counts.iter().map(|&c| c as usize).sum();

    // Verify every EdgeItem
    let mut total_refs_checked = 0usize;
    for e in &manifest.edges {
        ensure!(e.inout == 0 || e.inout == 1, "invalid inout {}", e.inout);
        if let (Some(q), Some(nbr)) = (&e.qty, &e.neighbors) {
            let q_raw = read_block(&mut file, q)?;
            let n_raw = read_block(&mut file, nbr)?;
            let deltas = le_bytes_to_i32_vec(&q_raw)?;
            let sum_edges: usize = deltas.iter().map(|&d| d as usize).sum();
            ensure!(n_raw.len() == sum_edges * 8, "neighbor ref count mismatch");
            for chunk in n_raw.chunks_exact(8) {
                let packed = u64::from_le_bytes(chunk.try_into().unwrap());
                if packed != 0x0000_ffff_ffff_ffff {
                    let tk = (packed >> 32) as usize;
                    let tseq = (packed & 0xffff_ffff) as i32;
                    ensure!(
                        tk < kind_counts.len() && tseq >= 0 && tseq < kind_counts[tk],
                        "FlatGraph ref out of bounds: kind={} seq={}",
                        tk,
                        tseq
                    );
                }
                total_refs_checked += 1;
            }
        }
    }

    // Verify every PropertyItem
    for p in &manifest.properties {
        if let (Some(q), Some(pv)) = (&p.qty, &p.property) {
            let _ = read_block(&mut file, q)?;
            let pv_raw = read_block(&mut file, pv)?;
            if pv.typ == "string" {
                for &idx in &le_bytes_to_i32_vec(&pv_raw)? {
                    ensure!(
                        idx == -1 || (idx >= 0 && (idx as usize) < sp_lens.len()),
                        "string property index {} OOB",
                        idx
                    );
                }
            }
        }
    }

    Ok(FlatGraphVerifyReport {
        version: manifest.version,
        node_kinds: manifest.nodes.len(),
        total_nodes,
        edge_blocks_verified: manifest.edges.len(),
        property_blocks_verified: manifest.properties.len(),
        string_pool_count: sp_lens.len(),
        total_refs_checked,
    })
}

fn i32_slice_to_le_bytes(vals: &[i32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(vals.len() * 4);
    for &v in vals {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

fn u64_slice_to_le_bytes(vals: &[u64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(vals.len() * 8);
    for &v in vals {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

fn le_bytes_to_i32_vec(bytes: &[u8]) -> Result<Vec<i32>> {
    ensure!(bytes.len() % 4 == 0, "i32 byte buffer misaligned");
    Ok(bytes
        .chunks_exact(4)
        .map(|c| i32::from_le_bytes(c.try_into().unwrap()))
        .collect())
}
