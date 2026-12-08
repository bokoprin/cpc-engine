use crate::format::{
    EdgeLayer, FileHeader, NodeId, SectionEntry, SectionTag, Span, SymbolId, ALIGN, FORMAT_VERSION,
    MAGIC,
};
use anyhow::{bail, ensure, Context, Result};
use memmap2::Mmap;
use std::fs::File;
use std::path::Path;

#[derive(Copy, Clone)]
pub struct CsrView<'a> {
    pub offsets: &'a [u32],
    pub targets: &'a [NodeId],
}

impl<'a> CsrView<'a> {
    #[inline(always)]
    pub fn num_nodes(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    #[inline(always)]
    pub fn num_edges(&self) -> usize {
        self.targets.len()
    }

    #[inline(always)]
    pub fn neighbors(&self, n: NodeId) -> &'a [NodeId] {
        let i = n.0 as usize;
        let start = self.offsets[i] as usize;
        let end = self.offsets[i + 1] as usize;
        &self.targets[start..end]
    }
}

pub struct MmapGraph {
    mmap: Mmap,
    header: FileHeader,
    sections: Vec<SectionEntry>,
}

impl MmapGraph {
    pub fn open(path: impl AsRef<Path>) -> Result<Self> {
        let path_ref = path.as_ref();
        let file = File::open(path_ref)
            .with_context(|| format!("failed to open CPG slab: {}", path_ref.display()))?;
        // SAFETY: Slabs are written to a temp file and atomically renamed into place,
        // and opened read-only thereafter.
        let mmap = unsafe { Mmap::map(&file)? };

        let hdr_size = std::mem::size_of::<FileHeader>();
        ensure!(mmap.len() >= hdr_size, "slab file smaller than header");

        let header: FileHeader = *bytemuck::from_bytes(&mmap[..hdr_size]);
        ensure!(header.magic == MAGIC, "invalid CPG slab magic");
        ensure!(
            header.version == FORMAT_VERSION,
            "unsupported CPG slab version {}",
            header.version
        );
        ensure!(
            header.total_size as usize == mmap.len(),
            "slab size mismatch: header={} actual={}",
            header.total_size,
            mmap.len()
        );

        let st_off = header.section_table_offset as usize;
        let st_bytes = header.num_sections as usize * std::mem::size_of::<SectionEntry>();
        ensure!(
            st_off % ALIGN == 0 && st_off + st_bytes <= mmap.len(),
            "section table out of bounds or unaligned"
        );
        let sections: Vec<SectionEntry> =
            bytemuck::cast_slice(&mmap[st_off..st_off + st_bytes]).to_vec();

        for s in &sections {
            ensure!(
                (s.offset as usize) % ALIGN == 0,
                "section tag={} layer={} not 64B aligned",
                s.tag,
                s.layer_id
            );
            let end = s
                .offset
                .checked_add(s.byte_len)
                .context("section offset overflow")? as usize;
            ensure!(end <= mmap.len(), "section tag={} out of bounds", s.tag);
        }

        let graph = Self {
            mmap,
            header,
            sections,
        };
        graph.validate_required_sections()?;
        Ok(graph)
    }

    fn validate_required_sections(&self) -> Result<()> {
        let n = self.header.num_nodes as usize;
        let syms = self.header.num_symbols as usize;

        if self.slice::<u8>(SectionTag::NodeKind, 0).map(|s| s.len()) != Some(n) {
            bail!("missing or invalid NodeKind section");
        }
        if self.slice::<u8>(SectionTag::NodeFlags, 0).map(|s| s.len()) != Some(n) {
            bail!("missing or invalid NodeFlags section");
        }
        if self.slice::<SymbolId>(SectionTag::NodeSym, 0).map(|s| s.len()) != Some(n) {
            bail!("missing or invalid NodeSym section");
        }
        if self.slice::<SymbolId>(SectionTag::NodeType, 0).map(|s| s.len()) != Some(n) {
            bail!("missing or invalid NodeType section");
        }
        if self.slice::<Span>(SectionTag::NodeSpan, 0).map(|s| s.len()) != Some(n) {
            bail!("missing or invalid NodeSpan section");
        }
        if self.slice::<u32>(SectionTag::StrOffsets, 0).map(|s| s.len()) != Some(syms + 1) {
            bail!("missing or invalid StrOffsets section");
        }
        if self.slice::<u8>(SectionTag::StrBytes, 0).is_none() {
            bail!("missing StrBytes section");
        }
        Ok(())
    }

    #[inline(always)]
    pub fn header(&self) -> &FileHeader {
        &self.header
    }

    #[inline(always)]
    pub fn num_nodes(&self) -> usize {
        self.header.num_nodes as usize
    }

    #[inline(always)]
    pub fn num_symbols(&self) -> usize {
        self.header.num_symbols as usize
    }

    #[inline(always)]
    pub fn file_size_bytes(&self) -> usize {
        self.mmap.len()
    }

    fn slice<T: bytemuck::Pod>(&self, tag: SectionTag, layer_id: u32) -> Option<&[T]> {
        let entry = self
            .sections
            .iter()
            .find(|s| s.tag == tag as u32 && s.layer_id == layer_id)?;
        let start = entry.offset as usize;
        let end = start + entry.byte_len as usize;
        Some(bytemuck::cast_slice(&self.mmap[start..end]))
    }

    #[inline(always)]
    pub fn node_kinds(&self) -> &[u8] {
        self.slice(SectionTag::NodeKind, 0).unwrap()
    }

    #[inline(always)]
    pub fn node_flags(&self) -> &[u8] {
        self.slice(SectionTag::NodeFlags, 0).unwrap()
    }

    #[inline(always)]
    pub fn node_syms(&self) -> &[SymbolId] {
        self.slice(SectionTag::NodeSym, 0).unwrap()
    }

    #[inline(always)]
    pub fn node_types(&self) -> &[SymbolId] {
        self.slice(SectionTag::NodeType, 0).unwrap()
    }

    #[inline(always)]
    pub fn node_spans(&self) -> &[Span] {
        self.slice(SectionTag::NodeSpan, 0).unwrap()
    }

    pub fn edge_layer(&self, layer: EdgeLayer) -> Option<CsrView<'_>> {
        self.edge_layer_raw(layer.as_u32())
    }

    pub fn edge_layer_raw(&self, layer_id: u32) -> Option<CsrView<'_>> {
        Some(CsrView {
            offsets: self.slice(SectionTag::CsrOffsets, layer_id)?,
            targets: self.slice(SectionTag::CsrTargets, layer_id)?,
        })
    }

    #[inline(always)]
    pub fn symbol_str(&self, id: SymbolId) -> &str {
        if id == SymbolId::NONE {
            return "";
        }
        let offs = self.slice::<u32>(SectionTag::StrOffsets, 0).unwrap();
        let bytes = self.slice::<u8>(SectionTag::StrBytes, 0).unwrap();
        let i = id.0 as usize;
        let slice = &bytes[offs[i] as usize..offs[i + 1] as usize];
        // SAFETY: StringPool is validated UTF-8 on write.
        unsafe { std::str::from_utf8_unchecked(slice) }
    }

    /// Hints the OS page cache to prefetch the entire mapped slab asynchronously.
    #[cfg(unix)]
    pub fn advise_willneed(&self) {
        let _ = self.mmap.advise(memmap2::Advice::WillNeed);
    }

    /// Hints sequential access for full-column linear scans.
    #[cfg(unix)]
    pub fn advise_sequential(&self) {
        let _ = self.mmap.advise(memmap2::Advice::Sequential);
    }

    /// Lists all CSR edge layer IDs present in this slab.
    pub fn edge_layers_present(&self) -> Vec<u32> {
        let mut ids: Vec<u32> = self
            .sections
            .iter()
            .filter(|s| s.tag == SectionTag::CsrOffsets as u32)
            .map(|s| s.layer_id)
            .collect();
        ids.sort_unstable();
        ids.dedup();
        ids
    }
}
