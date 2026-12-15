use bytemuck::{Pod, Zeroable};

pub const MAGIC: [u8; 8] = *b"CPGSLAB2";
pub const FORMAT_VERSION: u32 = 2;
/// 64-byte alignment (cache line / AVX-512 width).
pub const ALIGN: usize = 64;

#[inline(always)]
pub const fn align_up(value: usize, align: usize) -> usize {
    (value + align - 1) & !(align - 1)
}

#[repr(transparent)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash, Ord, PartialOrd, Pod, Zeroable)]
pub struct NodeId(pub u32);

#[repr(transparent)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash, Ord, PartialOrd, Pod, Zeroable)]
pub struct SymbolId(pub u32);

impl SymbolId {
    pub const NONE: Self = Self(u32::MAX);
}

#[repr(u8)]
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum NodeKind {
    Unknown = 0,
    TranslationUnit = 1,
    Namespace = 2,
    RecordDecl = 3,      // struct / class / union
    FunctionDecl = 4,
    MethodDecl = 5,
    ParamDecl = 6,
    VarDecl = 7,
    FieldDecl = 8,
    BlockStmt = 9,
    IfStmt = 10,
    SwitchStmt = 11,
    CaseStmt = 12,
    LoopStmt = 13,
    ReturnStmt = 14,
    CallExpr = 15,
    MemberExpr = 16,
    ArraySubscript = 17,
    BinaryOp = 18,
    UnaryOp = 19,
    Literal = 20,
    Identifier = 21,
    CastExpr = 22,
    InitListExpr = 23,
    MacroExpansion = 24,
    // Domain / Embedded / Async Architecture Nodes
    State = 25,
    Event = 26,
    StmTransition = 27,
    MsgChannel = 28,
}

impl NodeKind {
    pub const COUNT: usize = 29;

    #[inline(always)]
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    pub const fn name(raw: u8) -> &'static str {
        match raw {
            1 => "TranslationUnit",
            2 => "Namespace",
            3 => "RecordDecl",
            4 => "FunctionDecl",
            5 => "MethodDecl",
            6 => "ParamDecl",
            7 => "VarDecl",
            8 => "FieldDecl",
            9 => "BlockStmt",
            10 => "IfStmt",
            11 => "SwitchStmt",
            12 => "CaseStmt",
            13 => "LoopStmt",
            14 => "ReturnStmt",
            15 => "CallExpr",
            16 => "MemberExpr",
            17 => "ArraySubscript",
            18 => "BinaryOp",
            19 => "UnaryOp",
            20 => "Literal",
            21 => "Identifier",
            22 => "CastExpr",
            23 => "InitListExpr",
            24 => "MacroExpansion",
            25 => "State",
            26 => "Event",
            27 => "StmTransition",
            28 => "MsgChannel",
            _ => "Unknown",
        }
    }

    /// Maps internal `NodeKind` to standard Joern v4 FlatGraph / CPG node labels.
    pub const fn flatgraph_label(raw: u8) -> &'static str {
        match raw {
            1 => "FILE",
            2 => "NAMESPACE_BLOCK",
            3 => "TYPE_DECL",
            4 | 5 => "METHOD",
            6 => "METHOD_PARAMETER_IN",
            7 => "LOCAL",
            8 => "MEMBER",
            9 => "BLOCK",
            10 | 11 | 13 => "CONTROL_STRUCTURE",
            12 => "JUMP_TARGET",
            14 => "RETURN",
            15 | 16 | 17 | 18 | 19 | 22 | 23 => "CALL",
            20 => "LITERAL",
            21 => "IDENTIFIER",
            24 => "MACRO_EXPANSION",
            25 => "STATE",
            26 => "EVENT",
            27 => "STM_TRANSITION",
            28 => "MSG_CHANNEL",
            _ => "UNKNOWN",
        }
    }
}

pub struct NodeFlags;
impl NodeFlags {
    pub const NONE: u8 = 0;
    pub const IS_DEFINITION: u8 = 1 << 0;
    pub const IS_VIRTUAL: u8 = 1 << 1;
    pub const IS_GLOBAL: u8 = 1 << 2;
    pub const IS_STATIC: u8 = 1 << 3;
    pub const IS_CONST: u8 = 1 << 4;
    pub const IS_IMPLICIT: u8 = 1 << 5;
    pub const IS_MACRO_EXPANDED: u8 = 1 << 6;
    pub const IS_INDIRECT: u8 = 1 << 7;
}

#[repr(u32)]
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum EdgeLayer {
    Ast = 0,
    Cfg = 1,
    Call = 2,
    DataFlow = 3,
    PointsTo = 4,
    IndirectCall = 5,
    StateTransition = 6,
    MsgFlow = 7,
    Cdg = 8,
    /// CALL -> the object a member function is called on (Joern `RECEIVER`, argument 0).
    Receiver = 9,
}

impl EdgeLayer {
    pub const ALL: [EdgeLayer; 10] = [
        EdgeLayer::Ast,
        EdgeLayer::Cfg,
        EdgeLayer::Call,
        EdgeLayer::DataFlow,
        EdgeLayer::PointsTo,
        EdgeLayer::IndirectCall,
        EdgeLayer::StateTransition,
        EdgeLayer::MsgFlow,
        EdgeLayer::Cdg,
        EdgeLayer::Receiver,
    ];

    #[inline(always)]
    pub const fn as_u32(self) -> u32 {
        self as u32
    }

    pub const fn flatgraph_label(layer_id: u32) -> &'static str {
        match layer_id {
            0 => "AST",
            1 => "CFG",
            2 => "CALL",
            3 => "REACHING_DEF",
            4 => "POINTS_TO",
            5 => "INDIRECT_CALL",
            6 => "STATE_TRANSITION",
            7 => "MSG_FLOW",
            8 => "CDG",
            9 => "RECEIVER",
            _ => "UNKNOWN_EDGE",
        }
    }
}

/// 12 bytes, 4-byte aligned, zero implicit padding.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Pod, Zeroable)]
pub struct Span {
    pub file_id: u32,
    pub start_byte: u32,
    pub len: u32,
}

/// 64 bytes exact, zero implicit padding.
#[repr(C)]
#[derive(Copy, Clone, Debug, Pod, Zeroable)]
pub struct FileHeader {
    pub magic: [u8; 8],
    pub version: u32,
    pub flags: u32,
    pub num_nodes: u32,
    pub num_symbols: u32,
    pub num_sections: u32,
    pub _pad: u32,
    pub section_table_offset: u64,
    pub total_size: u64,
    pub _reserved: [u8; 16],
}

/// 32 bytes exact, zero implicit padding.
#[repr(C)]
#[derive(Copy, Clone, Debug, Pod, Zeroable)]
pub struct SectionEntry {
    pub tag: u32,
    pub layer_id: u32,
    pub count: u64,
    pub offset: u64,
    pub byte_len: u64,
}

#[repr(u32)]
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum SectionTag {
    StrOffsets = 1,
    StrBytes = 2,
    NodeKind = 10,
    NodeFlags = 11,
    NodeSym = 12,
    NodeType = 13,
    NodeSpan = 14,
    CsrOffsets = 20,
    CsrTargets = 21,
}

const _: () = {
    assert!(std::mem::size_of::<FileHeader>() == 64);
    assert!(std::mem::size_of::<SectionEntry>() == 32);
    assert!(std::mem::size_of::<Span>() == 12);
    assert!(std::mem::size_of::<NodeId>() == 4);
    assert!(std::mem::size_of::<SymbolId>() == 4);
};
