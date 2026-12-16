use bumpalo::Bump;
use bytemuck::{Pod, Zeroable};
use cpg_core::{EdgeLayer, NodeId, NodeKind, Span, SymbolId};
use rustc_hash::FxHashMap;

pub const NO_INT_VAL: i64 = i64::MIN;

/// Static initializer binding extracted from C/C++ `InitListExpr` / `DesignatedInitExpr`.
/// 48 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct InitBinding {
    pub row_idx: i64,
    pub col_idx: i64,
    pub val_int: i64,
    pub table_sym: u32,
    pub field_sym: u32,
    pub val_sym: u32,
    pub node_id: u32,
    pub is_func_ptr: u8,
    pub _pad: [u8; 7],
}

/// Semantic metadata for every direct or indirect `CallExpr` / `CXXMemberCallExpr`.
/// 56 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct CallSiteMeta {
    pub arg0_int: i64,
    pub arg1_int: i64,
    pub arg2_int: i64,
    pub call_node: u32,
    pub enclosing_fn: u32,
    pub callee_sym: u32,
    pub arg0_sym: u32,
    pub arg1_sym: u32,
    pub arg2_sym: u32,
    /// 0 direct, 1 indirect, 2 virtual through a pure base, 3 exact virtual target.
    pub is_indirect: u8,
    pub _pad: [u8; 7],
}

impl CallSiteMeta {
    /// Low nibble of byte 49 for a statically qualified member call (p->Base::f()).
    pub const QUALIFIED_DIRECT: u8 = 9;

    /// TUSHARD6 bytes 50..53 and SymbolUsrMeta bytes 13..16 encode the
    /// first 12 C parameters, two bits each. Unspecified types, old shards
    /// and C++ producers provide zeros. Only integer vs pointer conflicts
    /// are conclusive; matching kinds do not prove compatible signatures.
    pub fn conflicts_with(&self, params: &[u8; 3]) -> bool {
        self._pad[1..4].iter().zip(params).any(|(&a, &b)| {
            (0..4).any(|i| matches!(((a >> (i*2)) & 3, (b >> (i*2)) & 3), (1, 2) | (2, 1)))
        })
    }

    /// TUSHARD6 bytes 53..56. Group ids are local to one translation unit.
    /// Bit 23 distinguishes an instantiation from its pattern. Zero is unknown.
    pub fn template_origin(&self) -> Option<(u32, bool)> {
        let [lo, mid, hi] = [self._pad[4], self._pad[5], self._pad[6]];
        let id = u32::from_le_bytes([lo, mid, hi & 0x7f, 0]);
        (id != 0).then_some((id, hi & 0x80 != 0))
    }

    /// High nibble of byte 49 describes what Clang saw in this TU.
    /// A declaration alone does not prove an implementation is external.
    pub fn callee_origin(&self) -> &'static str {
        match self._pad[0] >> 4 {
            1 => "system_header",
            2 => "implicit_destructor",
            3 => "definition_in_tu",
            4 => "declaration_only",
            5 => "pseudo_destructor",
            _ if self.is_indirect != 0 => "indirect",
            _ => "unknown",
        }
    }

    /// TUSHARD6 byte 49, formerly reserved. Zero from old or fuzzy
    /// producers means unavailable, never a concrete dispatch prediction.
    pub fn dispatch_kind(&self) -> &'static str {
        match self._pad[0] & 15 {
            1 => "dependent",
            2 => "virtual",
            3 => "parameter",
            4 => "static_storage",
            5 => "local",
            6 => "member",
            7 => "index",
            8 => "expression",
            Self::QUALIFIED_DIRECT => "qualified_direct",
            _ => "unknown",
        }
    }
}

/// Semantic metadata for every `CaseStmt` inside a `SwitchStmt`.
/// 24 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct SwitchCaseMeta {
    pub case_int: i64,
    pub case_node: u32,
    pub enclosing_fn: u32,
    pub cond_sym: u32,
    pub case_sym: u32,
}

/// Global / field access metadata (concurrency shared-state + dynamic callback assignment).
/// 24 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct GlobalAccessMeta {
    pub access_node: u32,
    pub enclosing_fn: u32,
    pub var_sym: u32,
    pub rhs_fn_sym: u32,
    pub is_write: u8,
    pub is_global: u8,
    pub _pad: [u8; 6],
}

/// Pointer constraint for Field-Sensitive Andersen Points-To analysis.
/// `kind`: 0 = AddrOf (`lhs = &rhs`), 1 = Copy (`lhs = rhs`), 2 = Load (`lhs = *rhs`),
///         3 = Store (`*lhs = rhs`), 4 = Alloc (`lhs = malloc(size)`), 5 = Field (`lhs = rhs.field`).
/// 24 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct PtrConstraint {
    pub node_id: u32,
    pub enclosing_fn: u32,
    pub lhs_sym: u32,
    pub rhs_sym: u32,
    pub field_sym: u32,
    pub kind: u8,
    pub _pad: [u8; 3],
}

/// Path-sensitive guard / arithmetic / memory-safety metadata extracted from Clang AST.
/// `kind`: 0 = NullGuard (`if (x != NULL)` / `if (!x)`), 1 = BoundsGuard (`if (x < N)`),
///         2 = Deref (`*x` / `x->f`), 3 = DivOp (`a / x`), 4 = FreeCall (`free(x)`),
///         5 = FixedArrayDecl (`T x[N]`), 6 = MemCopySize (`memcpy(dst, src, N)`).
/// 32 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct GuardMeta {
    pub const_val: i64,
    pub node_id: u32,
    pub enclosing_fn: u32,
    pub var_sym: u32,
    pub aux_sym: u32,
    pub kind: u8,
    pub is_guarded: u8,
    pub _pad: [u8; 6],
}

/// Lock acquisition / release event inside a function (for Lockset & AB-BA Deadlock detection).
/// `is_unlock`: 0 = lock acquire, 1 = lock release.
/// 24 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct LockEventMeta {
    pub node_id: u32,
    pub enclosing_fn: u32,
    pub lock_sym: u32,
    pub api_sym: u32,
    pub seq_order: u32,
    pub is_unlock: u8,
    pub _pad: [u8; 3],
}

/// Struct / Class / Union layout metadata for type-aware OOB, CHA, and RAII analysis.
/// `flags`: bit 0 = has_dtor, bit 1 = is_raii_lock, bit 2 = is_smart_ptr, bit 3 = is_union.
/// 24 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct TypeLayoutMeta {
    pub size_bytes: u64,
    pub type_sym: u32,
    pub base_sym: u32,
    pub align_bytes: u32,
    pub flags: u8,
    pub _pad: [u8; 3],
}

/// Field offset and size metadata within a record type.
/// 24 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct FieldLayoutMeta {
    pub offset_bytes: u64,
    pub size_bytes: u32,
    pub owner_type_sym: u32,
    pub field_sym: u32,
    pub field_type_sym: u32,
}

/// Implicit RAII destructor / scope-exit cleanup event.
/// `dtor_kind`: 0 = generic_dtor, 1 = smart_ptr_free, 2 = lock_guard_unlock, 3 = file_close.
/// 24 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct RaiiDtorMeta {
    pub node_id: u32,
    pub enclosing_fn: u32,
    pub var_sym: u32,
    pub type_sym: u32,
    pub dtor_kind: u8,
    pub _pad: [u8; 7],
}

/// Positional call argument metadata supporting arbitrary argument counts.
/// 24 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct CallArgMeta {
    pub arg_int: i64,
    pub call_node: u32,
    pub arg_node: u32,
    pub arg_sym: u32,
    pub arg_index: u16,
    pub _pad: [u8; 2],
}

/// CFG branch path condition (`op`: 0=Lt, 1=Le, 2=Gt, 3=Ge, 4=Eq, 5=Ne, 6=NonNull, 7=IsNull).
/// 32 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct PathCondMeta {
    pub const_val: i64,
    pub branch_node: u32,
    pub target_node: u32,
    pub enclosing_fn: u32,
    pub lhs_sym: u32,
    pub rhs_sym: u32,
    pub op: u8,
    pub is_true_branch: u8,
    pub _pad: [u8; 2],
}

/// USR / scope-qualified symbol identity (`TU::static_fn`, `fn::local_var`, C++ signature).
/// 16 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct SymbolUsrMeta {
    pub node_id: u32,
    pub usr_sym: u32,
    pub scoped_sym: u32,
    pub is_static: u8,
    pub _pad: [u8; 3],
}


/// V2 Unified SSA IR opcode (3-address compiler IR lowered directly from `clang::CFG::buildCFG`).
#[repr(u8)]
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum SsaOp {
    Nop = 0,
    ConstInt = 1,
    ConstNull = 2,
    Param = 3,
    Alloca = 4,
    AddrOf = 5,
    Load = 6,
    Store = 7,
    FieldAddr = 8,
    FieldLoad = 9,
    FieldStore = 10,
    Deref = 11,
    Copy = 12,
    Add = 13,
    Sub = 14,
    Mul = 15,
    Div = 16,
    Rem = 17,
    BitAnd = 18,
    BitOr = 19,
    BitXor = 20,
    Shl = 21,
    Shr = 22,
    Neg = 23,
    LogNot = 24,
    CmpLt = 25,
    CmpLe = 26,
    CmpGt = 27,
    CmpGe = 28,
    CmpEq = 29,
    CmpNe = 30,
    LogAnd = 31,
    LogOr = 32,
    Select = 33,
    Call = 34,
    CallArg = 35,
    Branch = 36,
    Return = 37,
    Assume = 38,
    Sizeof = 39,
    Switch = 40,
}

pub struct SsaFlags;
impl SsaFlags {
    pub const NONE: u8 = 0;
    pub const IS_UNSIGNED: u8 = 1 << 0;
    pub const IS_POINTER: u8 = 1 << 1;
    pub const IS_NULLABLE_ALLOC: u8 = 1 << 2;
    pub const IS_NONNULL_ALLOC: u8 = 1 << 3;
    pub const IS_NORETURN: u8 = 1 << 4;
    pub const HAS_CONST_VAL: u8 = 1 << 5;
    pub const IS_GLOBAL: u8 = 1 << 6;
    pub const IS_STATIC_CONST: u8 = 1 << 7;
}

/// V2 Unified SSA CFG basic block header.
/// 24 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct SsaBlockMeta {
    pub enclosing_fn: u32,
    pub block_id: u32,
    pub inst_start: u32,
    pub inst_count: u32,
    pub is_entry: u8,
    pub is_exit: u8,
    pub _pad: [u8; 6],
}

/// V2 Unified SSA CFG edge (`edge_kind`: 0=Uncond, 1=True, 2=False, 3=SwitchCase, 4=SwitchDefault).
/// 24 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct SsaEdgeMeta {
    pub case_val: i64,
    pub enclosing_fn: u32,
    pub src_block: u32,
    pub dst_block: u32,
    pub edge_kind: u8,
    pub _pad: [u8; 3],
}

/// V2 Unified 3-address SSA IR instruction lowered from `clang::CFG::buildCFG`.
/// 48 bytes exact.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Pod, Zeroable)]
pub struct SsaInstMeta {
    pub const_val: i64,
    pub enclosing_fn: u32,
    pub block_id: u32,
    pub cpg_node: u32,
    pub dst_val: u32,
    pub src1_val: u32,
    pub src2_val: u32,
    pub sym_id: u32,
    pub type_sym: u32,
    pub op: u8,
    pub flags: u8,
    pub _pad: [u8; 6],
}

const _: () = {
    assert!(std::mem::size_of::<InitBinding>() == 48);
    assert!(std::mem::size_of::<CallSiteMeta>() == 56);
    assert!(std::mem::size_of::<SwitchCaseMeta>() == 24);
    assert!(std::mem::size_of::<GlobalAccessMeta>() == 24);
    assert!(std::mem::size_of::<PtrConstraint>() == 24);
    assert!(std::mem::size_of::<GuardMeta>() == 32);
    assert!(std::mem::size_of::<LockEventMeta>() == 24);
    assert!(std::mem::size_of::<TypeLayoutMeta>() == 24);
    assert!(std::mem::size_of::<FieldLayoutMeta>() == 24);
    assert!(std::mem::size_of::<RaiiDtorMeta>() == 24);
    assert!(std::mem::size_of::<CallArgMeta>() == 24);
    assert!(std::mem::size_of::<PathCondMeta>() == 32);
    assert!(std::mem::size_of::<SymbolUsrMeta>() == 16);
    assert!(std::mem::size_of::<SsaBlockMeta>() == 24);
    assert!(std::mem::size_of::<SsaEdgeMeta>() == 24);
    assert!(std::mem::size_of::<SsaInstMeta>() == 48);
};

/// Immutable per-TU binary shard ready to be sent across threads or cached on disk.
#[derive(Debug)]
pub struct TuShard {
    pub tu_name: String,
    pub str_offsets: Vec<u32>,
    pub str_bytes: Vec<u8>,
    pub node_kind: Vec<u8>,
    pub node_flags: Vec<u8>,
    pub node_sym: Vec<SymbolId>,
    pub node_type: Vec<SymbolId>,
    pub node_span: Vec<Span>,
    pub edges: Vec<(u32, Vec<(u32, u32)>)>,
    pub init_bindings: Vec<InitBinding>,
    pub call_sites: Vec<CallSiteMeta>,
    pub switch_cases: Vec<SwitchCaseMeta>,
    pub global_accesses: Vec<GlobalAccessMeta>,
    pub ptr_constraints: Vec<PtrConstraint>,
    pub guard_metas: Vec<GuardMeta>,
    pub lock_events: Vec<LockEventMeta>,
    pub type_layouts: Vec<TypeLayoutMeta>,
    pub field_layouts: Vec<FieldLayoutMeta>,
    pub raii_dtors: Vec<RaiiDtorMeta>,
    pub call_args: Vec<CallArgMeta>,
    pub path_conds: Vec<PathCondMeta>,
    pub symbol_usrs: Vec<SymbolUsrMeta>,
    pub ssa_blocks: Vec<SsaBlockMeta>,
    pub ssa_edges: Vec<SsaEdgeMeta>,
    pub ssa_insts: Vec<SsaInstMeta>,
    /// Per-TU local file table: index 0 is the main TU source file, indices >= 1 are included project headers.
    pub file_table: Vec<String>,
}

impl TuShard {
    #[inline(always)]
    pub fn num_nodes(&self) -> usize {
        self.node_kind.len()
    }

    #[inline(always)]
    pub fn num_symbols(&self) -> usize {
        self.str_offsets.len().saturating_sub(1)
    }

    #[inline(always)]
    pub fn symbol_bytes(&self, local_id: u32) -> &[u8] {
        let i = local_id as usize;
        &self.str_bytes[self.str_offsets[i] as usize..self.str_offsets[i + 1] as usize]
    }

    #[inline(always)]
    pub fn symbol_str(&self, local_id: u32) -> &str {
        if local_id == u32::MAX || (local_id as usize) >= self.num_symbols() {
            return "";
        }
        std::str::from_utf8(self.symbol_bytes(local_id)).unwrap_or("")
    }

    /// Drops heavy AST/CFG/DF/PointsTo columns immediately after `.cpgslab` merge,
    /// retaining only lightweight metadata needed by post-merge concurrency checks.
    pub fn release_merged_columns(&mut self) {
        self.node_kind = Vec::new();
        self.node_flags = Vec::new();
        self.node_sym = Vec::new();
        self.node_type = Vec::new();
        self.edges = Vec::new();
        self.init_bindings = Vec::new();
        self.switch_cases = Vec::new();
        self.ptr_constraints = Vec::new();
        self.guard_metas = Vec::new();
        self.type_layouts = Vec::new();
        self.field_layouts = Vec::new();
        self.call_args = Vec::new();
        self.path_conds = Vec::new();
        self.symbol_usrs = Vec::new();
        self.ssa_blocks = Vec::new();
        self.ssa_edges = Vec::new();
        self.ssa_insts = Vec::new();
    }
}

/// Lock-free, thread-local builder for a single Translation Unit (TU).
pub struct TuShardBuilder {
    tu_name: String,
    arena: Bump,
    intern_map: FxHashMap<&'static str, u32>,
    str_offsets: Vec<u32>,
    str_bytes: Vec<u8>,

    node_kind: Vec<u8>,
    node_flags: Vec<u8>,
    node_sym: Vec<SymbolId>,
    node_type: Vec<SymbolId>,
    node_span: Vec<Span>,

    edges: FxHashMap<u32, Vec<(u32, u32)>>,
    init_bindings: Vec<InitBinding>,
    call_sites: Vec<CallSiteMeta>,
    switch_cases: Vec<SwitchCaseMeta>,
    global_accesses: Vec<GlobalAccessMeta>,
    ptr_constraints: Vec<PtrConstraint>,
    guard_metas: Vec<GuardMeta>,
    lock_events: Vec<LockEventMeta>,
    type_layouts: Vec<TypeLayoutMeta>,
    field_layouts: Vec<FieldLayoutMeta>,
    raii_dtors: Vec<RaiiDtorMeta>,
    call_args: Vec<CallArgMeta>,
    path_conds: Vec<PathCondMeta>,
    symbol_usrs: Vec<SymbolUsrMeta>,
    ssa_blocks: Vec<SsaBlockMeta>,
    ssa_edges: Vec<SsaEdgeMeta>,
    ssa_insts: Vec<SsaInstMeta>,
    file_table: Vec<String>,
}

impl TuShardBuilder {
    pub fn with_capacity(tu_name: impl Into<String>, est_nodes: usize, est_edges: usize) -> Self {
        let mut str_offsets = Vec::with_capacity(est_nodes / 4 + 16);
        str_offsets.push(0);

        let mut edges = FxHashMap::default();
        edges.insert(EdgeLayer::Ast.as_u32(), Vec::with_capacity(est_edges / 2));
        edges.insert(EdgeLayer::Cfg.as_u32(), Vec::with_capacity(est_edges / 2));

        Self {
            tu_name: tu_name.into(),
            arena: Bump::with_capacity(est_nodes * 8),
            intern_map: FxHashMap::with_capacity_and_hasher(est_nodes / 4 + 16, Default::default()),
            str_offsets,
            str_bytes: Vec::with_capacity(est_nodes * 8),
            node_kind: Vec::with_capacity(est_nodes),
            node_flags: Vec::with_capacity(est_nodes),
            node_sym: Vec::with_capacity(est_nodes),
            node_type: Vec::with_capacity(est_nodes),
            node_span: Vec::with_capacity(est_nodes),
            edges,
            init_bindings: Vec::new(),
            call_sites: Vec::new(),
            switch_cases: Vec::new(),
            global_accesses: Vec::new(),
            ptr_constraints: Vec::new(),
            guard_metas: Vec::new(),
            lock_events: Vec::new(),
            type_layouts: Vec::new(),
            field_layouts: Vec::new(),
            raii_dtors: Vec::new(),
            call_args: Vec::new(),
            path_conds: Vec::new(),
            symbol_usrs: Vec::new(),
            ssa_blocks: Vec::new(),
            ssa_edges: Vec::new(),
            ssa_insts: Vec::new(),
            file_table: Vec::new(),
        }
    }

    #[inline]
    pub fn intern(&mut self, s: &str) -> SymbolId {
        if let Some(&id) = self.intern_map.get(s) {
            return SymbolId(id);
        }
        let id = (self.str_offsets.len() - 1) as u32;
        let allocated: &str = self.arena.alloc_str(s);
        let static_ref: &'static str =
            unsafe { std::mem::transmute::<&str, &'static str>(allocated) };
        self.intern_map.insert(static_ref, id);
        self.str_bytes.extend_from_slice(s.as_bytes());
        self.str_offsets.push(self.str_bytes.len() as u32);
        SymbolId(id)
    }

    #[inline]
    pub fn num_nodes(&self) -> usize {
        self.node_kind.len()
    }

    pub fn add_node(
        &mut self,
        kind: NodeKind,
        flags: u8,
        sym: SymbolId,
        ty: SymbolId,
        span: Span,
    ) -> NodeId {
        let id = self.node_kind.len() as u32;
        self.node_kind.push(kind.as_u8());
        self.node_flags.push(flags);
        self.node_sym.push(sym);
        self.node_type.push(ty);
        self.node_span.push(span);
        NodeId(id)
    }

    #[inline]
    pub fn add_edge(&mut self, layer: EdgeLayer, src: NodeId, dst: NodeId) {
        self.add_edge_raw(layer.as_u32(), src, dst);
    }

    #[inline]
    pub fn add_edge_raw(&mut self, layer_id: u32, src: NodeId, dst: NodeId) {
        self.edges.entry(layer_id).or_default().push((src.0, dst.0));
    }

    pub fn add_init_binding(&mut self, b: InitBinding) {
        self.init_bindings.push(b);
    }

    pub fn add_call_site(&mut self, c: CallSiteMeta) {
        self.call_sites.push(c);
    }

    pub fn add_switch_case(&mut self, c: SwitchCaseMeta) {
        self.switch_cases.push(c);
    }

    pub fn add_global_access(&mut self, g: GlobalAccessMeta) {
        self.global_accesses.push(g);
    }

    pub fn add_ptr_constraint(&mut self, p: PtrConstraint) {
        self.ptr_constraints.push(p);
    }

    pub fn add_guard_meta(&mut self, g: GuardMeta) {
        self.guard_metas.push(g);
    }

    pub fn add_lock_event(&mut self, l: LockEventMeta) {
        self.lock_events.push(l);
    }

    pub fn add_type_layout(&mut self, t: TypeLayoutMeta) {
        self.type_layouts.push(t);
    }

    pub fn add_field_layout(&mut self, f: FieldLayoutMeta) {
        self.field_layouts.push(f);
    }

    pub fn add_raii_dtor(&mut self, r: RaiiDtorMeta) {
        self.raii_dtors.push(r);
    }

    pub fn add_call_arg(&mut self, a: CallArgMeta) {
        self.call_args.push(a);
    }

    pub fn add_path_cond(&mut self, p: PathCondMeta) {
        self.path_conds.push(p);
    }

    pub fn add_symbol_usr(&mut self, u: SymbolUsrMeta) {
        self.symbol_usrs.push(u);
    }

    pub fn add_ssa_block(&mut self, b: SsaBlockMeta) {
        self.ssa_blocks.push(b);
    }

    pub fn add_ssa_edge(&mut self, e: SsaEdgeMeta) {
        self.ssa_edges.push(e);
    }

    pub fn add_ssa_inst(&mut self, i: SsaInstMeta) {
        self.ssa_insts.push(i);
    }

    pub fn finish(self) -> TuShard {
        let mut edges_vec: Vec<(u32, Vec<(u32, u32)>)> = self
            .edges
            .into_iter()
            .filter(|(_, v)| !v.is_empty())
            .collect();
        edges_vec.sort_unstable_by_key(|(layer_id, _)| *layer_id);

        drop(self.intern_map);
        drop(self.arena);

        TuShard {
            tu_name: self.tu_name,
            str_offsets: self.str_offsets,
            str_bytes: self.str_bytes,
            node_kind: self.node_kind,
            node_flags: self.node_flags,
            node_sym: self.node_sym,
            node_type: self.node_type,
            node_span: self.node_span,
            edges: edges_vec,
            init_bindings: self.init_bindings,
            call_sites: self.call_sites,
            switch_cases: self.switch_cases,
            global_accesses: self.global_accesses,
            ptr_constraints: self.ptr_constraints,
            guard_metas: self.guard_metas,
            lock_events: self.lock_events,
            type_layouts: self.type_layouts,
            field_layouts: self.field_layouts,
            raii_dtors: self.raii_dtors,
            call_args: self.call_args,
            path_conds: self.path_conds,
            symbol_usrs: self.symbol_usrs,
            ssa_blocks: self.ssa_blocks,
            ssa_edges: self.ssa_edges,
            ssa_insts: self.ssa_insts,
            file_table: self.file_table,
        }
    }
}
