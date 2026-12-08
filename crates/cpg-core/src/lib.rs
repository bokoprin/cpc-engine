pub mod algo;
pub mod format;
pub mod reader;
pub mod simd;

pub use format::{
    align_up, EdgeLayer, FileHeader, NodeFlags, NodeId, NodeKind, SectionEntry, SectionTag, Span,
    SymbolId, ALIGN, FORMAT_VERSION, MAGIC,
};
pub use reader::{CsrView, MmapGraph};
pub use simd::SimdLevel;
