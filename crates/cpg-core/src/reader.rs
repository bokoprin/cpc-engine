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

        let st_off = usize::try_from(header.section_table_offset)
            .context("section table offset overflow")?;
        let st_bytes = (header.num_sections as usize)
            .checked_mul(std::mem::size_of::<SectionEntry>())
            .context("section table size overflow")?;
        let st_end = st_off
            .checked_add(st_bytes)
            .context("section table end overflow")?;
        ensure!(
            st_off % ALIGN == 0 && st_end <= mmap.len(),
            "section table out of bounds or unaligned"
        );
        let sections: Vec<SectionEntry> =
            bytemuck::cast_slice(&mmap[st_off..st_end]).to_vec();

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
        let Some(str_offs) = self.slice::<u32>(SectionTag::StrOffsets, 0) else {
            bail!("missing StrOffsets section");
        };
        if str_offs.len() != syms + 1 {
            bail!("invalid StrOffsets section length");
        }
        let Some(str_bytes) = self.slice::<u8>(SectionTag::StrBytes, 0) else {
            bail!("missing StrBytes section");
        };
        // Validate StrOffsets monotonicity, bounds, and UTF-8 so symbol_str's
        // unchecked conversion is sound even for untrusted/corrupted slabs.
        let full_str =
            std::str::from_utf8(str_bytes).context("StrBytes section contains invalid UTF-8")?;
        let mut prev_off = 0usize;
        for (i, &off_u32) in str_offs.iter().enumerate() {
            let off = off_u32 as usize;
            ensure!(
                off >= prev_off && off <= str_bytes.len(),
                "StrOffsets[{}]={} out of bounds or non-monotonic (prev={}, len={})",
                i,
                off,
                prev_off,
                str_bytes.len()
            );
            ensure!(
                full_str.is_char_boundary(off),
                "StrOffsets[{}]={} is not a valid UTF-8 char boundary",
                i,
                off
            );
            prev_off = off;
        }

        // Validate every present CSR layer's offsets and target bounds.
        for layer_id in self.edge_layers_present() {
            let Some(csr) = self.edge_layer_raw(layer_id) else {
                bail!("CSR layer {} missing targets section", layer_id);
            };
            ensure!(
                csr.offsets.len() == n + 1,
                "CSR layer {} offsets length {} != num_nodes + 1 ({})",
                layer_id,
                csr.offsets.len(),
                n + 1
            );
            let mut prev = 0usize;
            for (i, &off_u32) in csr.offsets.iter().enumerate() {
                let off = off_u32 as usize;
                ensure!(
                    off >= prev && off <= csr.targets.len(),
                    "CSR layer {} offsets[{}]={} invalid (prev={}, targets={})",
                    layer_id,
                    i,
                    off,
                    prev,
                    csr.targets.len()
                );
                prev = off;
            }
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
        let raw = &self.mmap[start..end];
        bytemuck::try_cast_slice(raw).ok()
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
        if i + 1 >= offs.len() {
            return "";
        }
        let slice = &bytes[offs[i] as usize..offs[i + 1] as usize];
        // SAFETY: StrBytes UTF-8 validity and StrOffsets char boundaries are validated in open().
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
