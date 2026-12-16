// Native C++17 Clang LibTooling Direct Binary TUSHARD4 Extractor (v0.4 — High-Precision).
// Extracts:
// - Full AST, multi-exit CFG (return-aware), CDG, Call, and complete Def-Use / RHS->LHS / Arg->Call DataFlow
// - Canonical StructType::field normalization for Field-Sensitive Andersen Points-To & Indirect Calls
// - True CFG-dominated Null/Bounds guard tracking (including early-exit `if (!p) return;`)
// - Reassignment (`p = ...`) tracking for zero-FP CFG-based UAF/Double-Free analysis
// - Ordered Lock/Unlock events for Lockset & AB-BA Deadlock detection
// - Static InitListExpr / DesignatedInitExpr bindings for FnPtr tables, Ops structs, and 1D/2D STM tables

#include <clang/AST/ASTConsumer.h>
#include <clang/Analysis/CFG.h>
#include <clang/AST/ASTContext.h>
#include <clang/AST/Attr.h>
#include <clang/AST/DeclFriend.h>
#include <clang/AST/Expr.h>
#include <clang/AST/ExprCXX.h>
#include <clang/AST/RecordLayout.h>
#include <clang/AST/Stmt.h>
#include <clang/AST/StmtCXX.h>
#include <clang/Basic/SourceManager.h>
#include <clang/Basic/Version.h>
#include <clang/Frontend/CompilerInstance.h>
#include <clang/Frontend/FrontendAction.h>
#include <clang/Index/USRGeneration.h>
#include <clang/Tooling/Tooling.h>
#include <llvm/ADT/SmallString.h>
#include <llvm/Support/Path.h>

#include <cerrno>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <limits>
#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <map>
#include <set>
#include <utility>
#include <queue>
#include <vector>

using namespace clang;

static inline int64_t safeSExt64(const llvm::APInt &ap) {
    if (ap.isSignedIntN(64)) return ap.getSExtValue();
    return ap.isNegative() ? INT64_MIN : INT64_MAX;
}
static inline uint64_t safeZExt64(const llvm::APInt &ap) {
    return ap.getActiveBits() <= 64 ? ap.getZExtValue() : UINT64_MAX;
}
static inline int64_t safeLit64(const llvm::APInt &ap) {
    if (ap.getActiveBits() <= 64) return static_cast<int64_t>(ap.getZExtValue());
    return INT64_MAX;
}


namespace {

static constexpr char SHARD_MAGIC[8] = {'T','U','S','H','A','R','D','6'};
static constexpr uint32_t SYM_NONE = 0xFFFFFFFFu;
static constexpr int64_t NO_INT_VAL = std::numeric_limits<int64_t>::min();

enum NodeKind : uint8_t {
    NK_Unknown = 0,
    NK_TranslationUnit = 1,
    NK_Namespace = 2,
    NK_RecordDecl = 3,
    NK_FunctionDecl = 4,
    NK_MethodDecl = 5,
    NK_ParamDecl = 6,
    NK_VarDecl = 7,
    NK_FieldDecl = 8,
    NK_BlockStmt = 9,
    NK_IfStmt = 10,
    NK_SwitchStmt = 11,
    NK_CaseStmt = 12,
    NK_LoopStmt = 13,
    NK_ReturnStmt = 14,
    NK_CallExpr = 15,
    NK_MemberExpr = 16,
    NK_ArraySubscript = 17,
    NK_BinaryOp = 18,
    NK_UnaryOp = 19,
    NK_Literal = 20,
    NK_Identifier = 21,
    NK_CastExpr = 22,
    NK_InitListExpr = 23,
    NK_MacroExpansion = 24,
};

enum NodeFlags : uint8_t {
    NF_NONE = 0,
    NF_IS_DEFINITION = 1 << 0,
    NF_IS_VIRTUAL = 1 << 1,
    NF_IS_GLOBAL = 1 << 2,
    NF_IS_STATIC = 1 << 3,
    NF_IS_CONST = 1 << 4,
    NF_IS_IMPLICIT = 1 << 5,
    NF_IS_MACRO_EXPANDED = 1 << 6,
    NF_IS_INDIRECT = 1 << 7,
};

enum EdgeLayer : uint32_t {
    EL_Ast = 0,
    EL_Cfg = 1,
    EL_Call = 2,
    EL_DataFlow = 3,
    EL_PointsTo = 4,
    EL_IndirectCall = 5,
    EL_StateTransition = 6,
    EL_MsgFlow = 7,
    EL_Cdg = 8,
    EL_Receiver = 9,
};

struct Span {
    uint32_t file_id;
    uint32_t start_byte;
    uint32_t len;
};
static_assert(sizeof(Span) == 12, "Span must be 12 bytes");

struct InitBinding {
    int64_t row_idx;
    int64_t col_idx;
    int64_t val_int;
    uint32_t table_sym;
    uint32_t field_sym;
    uint32_t val_sym;
    uint32_t node_id;
    uint8_t is_func_ptr;
    uint8_t _pad[7];
};
static_assert(sizeof(InitBinding) == 48, "InitBinding must be 48 bytes");

// TUSHARD6, byte 49. Low nibble for kind, high nibble for source classification.
enum DispatchKind : uint8_t {
    DK_Dependent = 1, DK_Virtual, DK_Parameter, DK_StaticStorage,
    DK_Local, DK_Member, DK_Index, DK_Expression
};

static DispatchKind indirect_kind(const CallExpr* call, const CXXMethodDecl* method) {
    if (method) return DK_Virtual;
    const Expr* callee = call->getCallee()->IgnoreParenImpCasts();
    if (call->isTypeDependent() || callee->isTypeDependent() ||
        isa<OverloadExpr>(callee) || isa<CXXDependentScopeMemberExpr>(callee) ||
        isa<DependentScopeDeclRefExpr>(callee))
        return DK_Dependent;
    if (const auto* op = dyn_cast<UnaryOperator>(callee); op && op->getOpcode() == UO_Deref)
        callee = op->getSubExpr()->IgnoreParenImpCasts();
    if (const auto* ref = dyn_cast<DeclRefExpr>(callee)) {
        if (isa<ParmVarDecl>(ref->getDecl())) return DK_Parameter;
        if (const auto* var = dyn_cast<VarDecl>(ref->getDecl()))
            return var->hasGlobalStorage() ? DK_StaticStorage : DK_Local;
    }
    if (isa<MemberExpr>(callee)) return DK_Member;
    if (isa<ArraySubscriptExpr>(callee)) return DK_Index;
    return DK_Expression;
}

struct CallSiteMeta {
    int64_t arg0_int;
    int64_t arg1_int;
    int64_t arg2_int;
    uint32_t call_node;
    uint32_t enclosing_fn;
    uint32_t callee_sym;
    uint32_t arg0_sym;
    uint32_t arg1_sym;
    uint32_t arg2_sym;
    uint8_t is_indirect;
    uint8_t dispatch_kind;
    uint8_t parameter_kinds[3];
    uint8_t template_origin[3];
};
static_assert(sizeof(CallSiteMeta) == 56, "CallSiteMeta must be 56 bytes");

struct SwitchCaseMeta {
    int64_t case_int;
    uint32_t case_node;
    uint32_t enclosing_fn;
    uint32_t cond_sym;
    uint32_t case_sym;
};
static_assert(sizeof(SwitchCaseMeta) == 24, "SwitchCaseMeta must be 24 bytes");

struct GlobalAccessMeta {
    uint32_t access_node;
    uint32_t enclosing_fn;
    uint32_t var_sym;
    uint32_t rhs_fn_sym;
    uint8_t is_write;
    uint8_t is_global;
    uint8_t _pad[6];
};
static_assert(sizeof(GlobalAccessMeta) == 24, "GlobalAccessMeta must be 24 bytes");

struct PtrConstraint {
    uint32_t node_id;
    uint32_t enclosing_fn;
    uint32_t lhs_sym;
    uint32_t rhs_sym;
    uint32_t field_sym;
    uint8_t kind; // 0=AddrOf, 1=Copy, 2=Load, 3=Store, 4=Alloc, 5=Field, 6=FieldStore, 7=UnknownCallback
    uint8_t _pad[3];
};
static_assert(sizeof(PtrConstraint) == 24, "PtrConstraint must be 24 bytes");

struct GuardMeta {
    int64_t const_val;
    uint32_t node_id;
    uint32_t enclosing_fn;
    uint32_t var_sym;
    uint32_t aux_sym;
    uint8_t kind; // 0=NullGuard, 1=BoundsGuard, 2=Deref, 3=DivOp, 4=FreeCall, 5=FixedArrayDecl, 6=MemCopySize, 7=Reassign
    uint8_t is_guarded; // 1 if CFG-dominated by a Null/Bounds guard for `var_sym`
    uint8_t _pad[6];
};
static_assert(sizeof(GuardMeta) == 32, "GuardMeta must be 32 bytes");

struct LockEventMeta {
    uint32_t node_id;
    uint32_t enclosing_fn;
    uint32_t lock_sym;
    uint32_t api_sym;
    uint32_t seq_order;
    uint8_t is_unlock;
    uint8_t _pad[3];
};
static_assert(sizeof(LockEventMeta) == 24, "LockEventMeta must be 24 bytes");

struct TypeLayoutMeta {
    uint64_t size_bytes;
    uint32_t type_sym;
    uint32_t base_sym;
    uint32_t align_bytes;
    uint8_t flags;
    uint8_t _pad[3];
};
static_assert(sizeof(TypeLayoutMeta) == 24, "TypeLayoutMeta must be 24 bytes");

struct FieldLayoutMeta {
    uint64_t offset_bytes;
    uint32_t size_bytes;
    uint32_t owner_type_sym;
    uint32_t field_sym;
    uint32_t field_type_sym;
};
static_assert(sizeof(FieldLayoutMeta) == 24, "FieldLayoutMeta must be 24 bytes");

struct RaiiDtorMeta {
    uint32_t node_id;
    uint32_t enclosing_fn;
    uint32_t var_sym;
    uint32_t type_sym;
    uint8_t dtor_kind;
    uint8_t _pad[7];
};
static_assert(sizeof(RaiiDtorMeta) == 24, "RaiiDtorMeta must be 24 bytes");

struct CallArgMeta {
    int64_t arg_int;
    uint32_t call_node;
    uint32_t arg_node;
    uint32_t arg_sym;
    uint16_t arg_index;
    uint8_t _pad[2];
};
static_assert(sizeof(CallArgMeta) == 24, "CallArgMeta must be 24 bytes");

struct PathCondMeta {
    int64_t const_val;
    uint32_t branch_node;
    uint32_t target_node;
    uint32_t enclosing_fn;
    uint32_t lhs_sym;
    uint32_t rhs_sym;
    uint8_t op;
    uint8_t is_true_branch;
    uint8_t _pad[2];
};
static_assert(sizeof(PathCondMeta) == 32, "PathCondMeta must be 32 bytes");

struct SymbolUsrMeta {
    uint32_t node_id;
    uint32_t usr_sym;
    uint32_t scoped_sym;
    uint8_t is_static;
    uint8_t _pad[3];
};
static_assert(sizeof(SymbolUsrMeta) == 16, "SymbolUsrMeta must be 16 bytes");

enum SsaOp : uint8_t {
    SSA_Nop = 0,
    SSA_ConstInt = 1,
    SSA_ConstNull = 2,
    SSA_Param = 3,
    SSA_Alloca = 4,
    SSA_AddrOf = 5,
    SSA_Load = 6,
    SSA_Store = 7,
    SSA_FieldAddr = 8,
    SSA_FieldLoad = 9,
    SSA_FieldStore = 10,
    SSA_Deref = 11,
    SSA_Copy = 12,
    SSA_Add = 13,
    SSA_Sub = 14,
    SSA_Mul = 15,
    SSA_Div = 16,
    SSA_Rem = 17,
    SSA_BitAnd = 18,
    SSA_BitOr = 19,
    SSA_BitXor = 20,
    SSA_Shl = 21,
    SSA_Shr = 22,
    SSA_Neg = 23,
    SSA_LogNot = 24,
    SSA_CmpLt = 25,
    SSA_CmpLe = 26,
    SSA_CmpGt = 27,
    SSA_CmpGe = 28,
    SSA_CmpEq = 29,
    SSA_CmpNe = 30,
    SSA_LogAnd = 31,
    SSA_LogOr = 32,
    SSA_Select = 33,
    SSA_Call = 34,
    SSA_CallArg = 35,
    SSA_Branch = 36,
    SSA_Return = 37,
    SSA_Assume = 38,
    SSA_Sizeof = 39,
    SSA_Switch = 40,
};

enum SsaFlags : uint8_t {
    SSAF_None = 0,
    SSAF_IsUnsigned = 1 << 0,
    SSAF_IsPointer = 1 << 1,
    SSAF_IsNullableAlloc = 1 << 2,
    SSAF_IsNonnullAlloc = 1 << 3,
    SSAF_IsNoreturn = 1 << 4,
    SSAF_HasConstVal = 1 << 5,
    SSAF_IsGlobal = 1 << 6,
    SSAF_IsStaticConst = 1 << 7,
};

struct SsaBlockMeta {
    uint32_t enclosing_fn;
    uint32_t block_id;
    uint32_t inst_start;
    uint32_t inst_count;
    uint8_t is_entry;
    uint8_t is_exit;
    uint8_t _pad[6];
};
static_assert(sizeof(SsaBlockMeta) == 24, "SsaBlockMeta must be 24 bytes");

struct SsaEdgeMeta {
    int64_t case_val;
    uint32_t enclosing_fn;
    uint32_t src_block;
    uint32_t dst_block;
    uint8_t edge_kind; // 0=Uncond, 1=True, 2=False, 3=SwitchCase, 4=SwitchDefault
    uint8_t _pad[3];
};
static_assert(sizeof(SsaEdgeMeta) == 24, "SsaEdgeMeta must be 24 bytes");

struct SsaInstMeta {
    int64_t const_val;
    uint32_t enclosing_fn;
    uint32_t block_id;
    uint32_t cpg_node;
    uint32_t dst_val;
    uint32_t src1_val;
    uint32_t src2_val;
    uint32_t sym_id;
    uint32_t type_sym;
    uint8_t op;
    uint8_t flags;
    uint8_t _pad[6];
};
static_assert(sizeof(SsaInstMeta) == 48, "SsaInstMeta must be 48 bytes");


struct ShardData {
    std::string tu_name;
    uint32_t tu_file_id = 0;

    std::unordered_map<std::string, uint32_t> sym_map;
    std::vector<uint32_t> str_offsets{0};
    std::vector<uint8_t> str_bytes;

    std::vector<uint8_t> node_kind;
    std::vector<uint8_t> node_flags;
    std::vector<uint32_t> node_sym;
    std::vector<uint32_t> node_type;
    std::vector<Span> node_span;

    std::vector<std::pair<uint32_t, uint32_t>> edges_ast;
    std::vector<std::pair<uint32_t, uint32_t>> edges_cfg;
    std::vector<std::pair<uint32_t, uint32_t>> edges_call;
    std::vector<std::pair<uint32_t, uint32_t>> edges_df;
    std::vector<std::pair<uint32_t, uint32_t>> edges_cdg;
    // CALL -> the object a member function is called on (Joern RECEIVER, argument 0).
    std::vector<std::pair<uint32_t, uint32_t>> edges_receiver;

    std::vector<InitBinding> init_bindings;
    std::vector<CallSiteMeta> call_sites;
    std::vector<SwitchCaseMeta> switch_cases;
    std::vector<GlobalAccessMeta> global_accesses;
    std::vector<PtrConstraint> ptr_constraints;
    std::vector<GuardMeta> guard_metas;
    std::vector<LockEventMeta> lock_events;
    std::vector<TypeLayoutMeta> type_layouts;
    std::vector<FieldLayoutMeta> field_layouts;
    std::vector<RaiiDtorMeta> raii_dtors;
    std::vector<CallArgMeta> call_args;
    std::vector<PathCondMeta> path_conds;
    std::vector<SymbolUsrMeta> symbol_usrs;
    std::vector<SsaBlockMeta> ssa_blocks;
    std::vector<SsaEdgeMeta> ssa_edges;
    std::vector<SsaInstMeta> ssa_insts;
    std::vector<std::string> file_table;
    std::unordered_map<std::string, uint32_t> file_table_map;

    uint32_t intern_file(const std::string& raw_path) {
        if (raw_path.empty()) return 0;
        llvm::SmallString<256> buf(raw_path);
        llvm::sys::path::remove_dots(buf, /*remove_dot_dot=*/true);
        std::string path(buf.str());
        for (char& c : path) {
            if (c == '\\') c = '/';
        }
        auto it = file_table_map.find(path);
        if (it != file_table_map.end()) return it->second;
        uint32_t id = static_cast<uint32_t>(file_table.size());
        file_table_map.emplace(path, id);
        file_table.push_back(path);
        return id;
    }

    static std::string sanitize_utf8(const std::string& raw) {
        bool clean = true;
        for (unsigned char c : raw) {
            if (c < 0x20 || c >= 0x7f) { clean = false; break; }
        }
        if (clean) return raw;
        std::string out;
        out.reserve(raw.size());
        for (size_t i = 0; i < raw.size(); ++i) {
            unsigned char c = static_cast<unsigned char>(raw[i]);
            if (c >= 0x20 && c < 0x7f) {
                out.push_back(static_cast<char>(c));
            } else if (c == '\n' || c == '\r' || c == '\t') {
                out.push_back(' ');
            } else {
                char buf[5];
                std::snprintf(buf, sizeof(buf), "\\x%02x", c);
                out.append(buf);
            }
        }
        return out;
    }

    uint32_t intern(const std::string& raw_s) {
        if (raw_s.empty()) return SYM_NONE;
        std::string s = sanitize_utf8(raw_s);
        auto it = sym_map.find(s);
        if (it != sym_map.end()) return it->second;
        uint32_t id = static_cast<uint32_t>(str_offsets.size() - 1);
        sym_map.emplace(s, id);
        str_bytes.insert(str_bytes.end(), s.begin(), s.end());
        str_offsets.push_back(static_cast<uint32_t>(str_bytes.size()));
        return id;
    }

    std::string symbol_map_lookup(uint32_t id) const {
        if (id == SYM_NONE || id + 1 >= str_offsets.size()) return "";
        return std::string(
            reinterpret_cast<const char*>(str_bytes.data() + str_offsets[id]),
            str_offsets[id + 1] - str_offsets[id]
        );
    }

    uint32_t add_node(uint8_t kind, uint8_t flags, uint32_t sym, uint32_t ty, Span sp) {
        uint32_t id = static_cast<uint32_t>(node_kind.size());
        node_kind.push_back(kind);
        node_flags.push_back(flags);
        node_sym.push_back(sym);
        node_type.push_back(ty);
        node_span.push_back(sp);
        return id;
    }
};

static const Expr* strip_expr(const Expr* E) {
    if (!E) return nullptr;
    while (true) {
        const Expr* next = E->IgnoreParenImpCasts();
        if (const auto* uo = dyn_cast<UnaryOperator>(next)) {
            if (uo->getOpcode() == UO_AddrOf || uo->getOpcode() == UO_Deref) {
                next = uo->getSubExpr()->IgnoreParenImpCasts();
            }
        } else if (const auto* cc = dyn_cast<ExplicitCastExpr>(next)) {
            next = cc->getSubExpr()->IgnoreParenImpCasts();
        }
        if (next == E) break;
        E = next;
    }
    return E;
}

/// Returns canonical `StructType::field` for MemberExpr when base record type is known.
static std::string canonical_member_key(const MemberExpr* me) {
    if (!me || !me->getMemberDecl()) return "";
    std::string field = me->getMemberDecl()->getNameAsString();
    QualType bt = me->getBase()->getType().getCanonicalType();
    if (bt->isPointerType()) bt = bt->getPointeeType().getCanonicalType();
    if (const RecordDecl* rd = bt->getAsRecordDecl()) {
        std::string rname = rd->getNameAsString();
        if (rname.empty()) {
            if (const TypedefNameDecl* td = rd->getTypedefNameForAnonDecl()) {
                rname = td->getNameAsString();
            }
        }
        if (!rname.empty()) return rname + "::" + field;
    }
    return field;
}

static std::string canonical_field_or_global_key(const Expr* E) {
    if (!E) return "";
    const Expr* cur = E->IgnoreParenImpCasts();
    while (const auto* cc = dyn_cast_or_null<ExplicitCastExpr>(cur)) {
        cur = cc->getSubExpr()->IgnoreParenImpCasts();
    }
    if (!cur) return "";
    if (const auto* me = dyn_cast<MemberExpr>(cur)) {
        std::string ck = canonical_member_key(me);
        if (ck.find("::") != std::string::npos) return ck;
        return "";
    }
    if (const auto* ase = dyn_cast<ArraySubscriptExpr>(cur)) {
        const Expr* base = ase->getBase()->IgnoreParenImpCasts();
        if (const auto* dre_a = dyn_cast_or_null<DeclRefExpr>(base)) {
            if (const auto* vd_a = dyn_cast_or_null<VarDecl>(dre_a->getDecl())) {
                if (vd_a->hasGlobalStorage() && vd_a->getType().isConstQualified()) {
                    std::string vn = vd_a->getNameAsString();
                    if (!vn.empty()) return "global::" + vn;
                }
            }
        }
    }
    if (const auto* dre = dyn_cast<DeclRefExpr>(cur)) {
        if (const auto* vd = dyn_cast_or_null<VarDecl>(dre->getDecl())) {
            if (vd->hasGlobalStorage()) {
                std::string vn = vd->getNameAsString();
                if (!vn.empty()) return "global::" + vn;
            }
        }
    }
    return "";
}

static std::string extract_expr_symbol(const Expr* E);

static std::string extract_arg_symbol(const Expr* E) {
    if (!E) return "";
    const Expr* cur = E->IgnoreParenImpCasts();
    while (const auto* cc = dyn_cast<ExplicitCastExpr>(cur)) {
        cur = cc->getSubExpr()->IgnoreParenImpCasts();
    }
    if (const auto* uo = dyn_cast<UnaryOperator>(cur)) {
        if (uo->getOpcode() == UO_Deref) {
            std::string sub = extract_arg_symbol(uo->getSubExpr());
            return sub.empty() ? "" : ("*" + sub);
        }
    }
    return extract_expr_symbol(cur);
}

static std::string safe_string_literal(const StringLiteral* sl) {
    if (!sl) return "";
    if (sl->getCharByteWidth() == 1) {
        return sl->getString().str();
    }
    std::string out;
    unsigned len = sl->getLength();
    out.reserve(len);
    for (unsigned i = 0; i < len && out.size() < 256; ++i) {
        uint32_t cp = sl->getCodeUnit(i);
        if (cp < 0x80) {
            out.push_back(static_cast<char>(cp));
        } else if (cp < 0x800) {
            out.push_back(static_cast<char>(0xC0 | (cp >> 6)));
            out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
        } else if (cp < 0x10000) {
            out.push_back(static_cast<char>(0xE0 | (cp >> 12)));
            out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F)));
            out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
        } else if (cp <= 0x10FFFF) {
            out.push_back(static_cast<char>(0xF0 | (cp >> 18)));
            out.push_back(static_cast<char>(0x80 | ((cp >> 12) & 0x3F)));
            out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F)));
            out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
        }
    }
    return out;
}

static std::unordered_map<const ValueDecl*, std::string> g_shadow_decl_names;

static std::string decl_unique_name(const ValueDecl* d) {
    if (!d) return "";
    auto it = g_shadow_decl_names.find(d);
    if (it != g_shadow_decl_names.end()) return it->second;
    return d->getNameAsString();
}

static std::string extract_expr_symbol(const Expr* E) {
    E = strip_expr(E);
    if (!E) return "";
    if (const auto* bo = dyn_cast<BinaryOperator>(E)) {
        if (bo->getOpcode() == BO_Assign) {
            return extract_expr_symbol(bo->getLHS());
        }
    }
    if (const auto* dre = dyn_cast<DeclRefExpr>(E)) {
        if (const auto* d = dre->getDecl()) return decl_unique_name(d);
    }
    if (const auto* me = dyn_cast<MemberExpr>(E)) {
        std::string field = me->getMemberDecl() ? me->getMemberDecl()->getNameAsString() : "";
        std::string base = extract_expr_symbol(me->getBase());
        if (!base.empty() && !field.empty()) return base + "." + field;
        return field;
    }
    if (const auto* ase = dyn_cast<ArraySubscriptExpr>(E)) {
        std::string base = extract_expr_symbol(ase->getBase());
        std::string idx = extract_expr_symbol(ase->getIdx());
        if (!base.empty() && !idx.empty()) return base + "[" + idx + "]";
        return base;
    }
    if (const auto* sl = dyn_cast<StringLiteral>(E)) {
        return safe_string_literal(sl);
    }
    return "";
}

static const ValueDecl* extract_base_decl(const Expr* E) {
    E = strip_expr(E);
    if (!E) return nullptr;
    if (const auto* dre = dyn_cast<DeclRefExpr>(E)) return dre->getDecl();
    if (const auto* me = dyn_cast<MemberExpr>(E)) return extract_base_decl(me->getBase());
    if (const auto* ase = dyn_cast<ArraySubscriptExpr>(E)) return extract_base_decl(ase->getBase());
    return nullptr;
}

static bool is_const_float_nonneg(const Expr* E, bool& is_zero_out) {
    is_zero_out = false;
    if (!E) return false;
    const Expr* c = E->IgnoreParenImpCasts();
    if (const auto* fl = dyn_cast<FloatingLiteral>(c)) {
        double d = fl->getValueAsApproximateDouble();
        if (d == 0.0) { is_zero_out = true; return true; }
        return d > 0.0;
    }
    return false;
}

static bool can_eval_as_int(const Expr* E) {
    if (!E) return false;
    if (E->isValueDependent() || E->isTypeDependent() || E->isInstantiationDependent() ||
        E->containsUnexpandedParameterPack() || E->containsErrors()) {
        return false;
    }
    QualType qt = E->getType();
    if (qt.isNull() || qt->isDependentType() || !qt->isIntegralOrEnumerationType()) {
        return false;
    }
    return true;
}

static int64_t eval_const_int(const Expr* E, const ASTContext& Ctx) {
    if (!can_eval_as_int(E)) return NO_INT_VAL;
    Expr::EvalResult res;
    if (E->EvaluateAsInt(res, Ctx)) {
        const llvm::APSInt& iv = res.Val.getInt();
        if (iv.isSigned()) {
            if (iv.isSignedIntN(64)) return iv.getSExtValue();
        } else {
            if (iv.isIntN(64)) return static_cast<int64_t>(iv.getZExtValue());
        }
    }
    return NO_INT_VAL;
}

enum AllocKind { AK_None = 0, AK_NullableHeap = 1, AK_CppNew = 2, AK_CppNewArr = 3, AK_DynCastPtr = 4 };

static AllocKind classify_alloc_expr(const Expr* E) {
    E = strip_expr(E);
    if (!E) return AK_None;
    if (const auto* ne = dyn_cast<CXXNewExpr>(E)) {
        return ne->isArray() ? AK_CppNewArr : AK_CppNew;
    }
    if (const auto* dc = dyn_cast<CXXDynamicCastExpr>(E)) {
        if (dc->getType()->isPointerType()) return AK_DynCastPtr;
    }
    if (const auto* ce = dyn_cast<CallExpr>(E)) {
        if (const auto* dc = ce->getDirectCallee()) {
            std::string cn = dc->getNameAsString();
            if (cn == "malloc" || cn == "calloc" || cn == "realloc" ||
                cn == "strdup" || cn == "strndup" || cn == "aligned_alloc" ||
                cn == "valloc" || cn == "pvalloc" || cn == "memalign" ||
                cn == "cJSON_malloc") {
                return AK_NullableHeap;
            }
        }
        if (const auto* me = dyn_cast_or_null<MemberExpr>(strip_expr(ce->getCallee()))) {
            if (me->getMemberDecl()) {
                std::string mn = me->getMemberDecl()->getNameAsString();
                if (mn == "allocate" || mn == "reallocate" || mn == "alloc" ||
                    mn == "malloc_fn" || mn == "realloc_fn") {
                    return AK_NullableHeap;
                }
            }
        }
    }
    return AK_None;
}

static bool is_func_ref(const Expr* E, std::string& out_name) {
    E = strip_expr(E);
    if (!E) return false;
    if (const auto* dre = dyn_cast<DeclRefExpr>(E)) {
        if (const auto* fd = dyn_cast<FunctionDecl>(dre->getDecl())) {
            out_name = fd->getQualifiedNameAsString();
            return true;
        }
    }
    return false;
}

// A C factory with a single literal return cannot select another target.
// Do not unwrap arbitrary casts, indirect calls, or replace the factory call
// itself: this fact describes only the value used by the assignment.
static bool fixed_callback_factory(const Expr* value, std::string& target) {
    const auto* call = dyn_cast<CallExpr>(value->IgnoreParenImpCasts());
    if (!call || !call->getType()->isFunctionPointerType()) return false;
    const auto* factory = call->getDirectCallee();
    if (!factory || factory->getASTContext().getLangOpts().CPlusPlus ||
        factory->getFormalLinkage() != Linkage::Internal) return false;
    const auto* body = dyn_cast_or_null<CompoundStmt>(factory->getBody());
    if (!body || body->size() != 1) return false;
    const auto* ret = dyn_cast<ReturnStmt>(*body->body_begin());
    if (!ret || !ret->getRetValue()) return false;
    const Expr* expr = ret->getRetValue()->IgnoreParenImpCasts();
    if (const auto* unary = dyn_cast<UnaryOperator>(expr)) {
        if (unary->getOpcode() != UO_AddrOf) return false;
        expr = unary->getSubExpr()->IgnoreParenImpCasts();
    }
    return isa<DeclRefExpr>(expr) && is_func_ref(expr, target);
}

static bool is_noreturn_call_expr(const Expr* ex) {
    if (!ex) return false;
    ex = ex->IgnoreImplicit()->IgnoreParens();
    if (const auto* ewc = dyn_cast<ExprWithCleanups>(ex)) {
        ex = ewc->getSubExpr()->IgnoreImplicit()->IgnoreParens();
    }
    if (const auto* ce = dyn_cast<CallExpr>(ex)) {
        if (const FunctionDecl* callee = ce->getDirectCallee()) {
            if (callee->isNoReturn()) return true;
            std::string name = callee->getNameAsString();
            if (name == "exit" || name == "_exit" || name == "_Exit" ||
                name == "abort" || name == "quick_exit" || name == "thrd_exit" ||
                name == "__assert_fail" || name == "longjmp" || name == "siglongjmp") {
                return true;
            }
        }
    }
    return false;
}

static bool stmt_definitely_exits(const Stmt* st) {
    if (!st) return false;
    if (isa<ReturnStmt>(st) || isa<GotoStmt>(st) || isa<BreakStmt>(st) || isa<ContinueStmt>(st)) {
        return true;
    }
    if (const auto* ex = dyn_cast<Expr>(st)) {
        if (is_noreturn_call_expr(ex)) return true;
    }
    if (const auto* cs = dyn_cast<CompoundStmt>(st)) {
        if (!cs->body_empty()) {
            return stmt_definitely_exits(cs->body_back());
        }
    }
    return false;
}

static bool is_expr_provably_nonzero(const Expr* E, ASTContext& Ctx, int depth = 0) {
    if (!E || depth > 5) return false;
    int64_t cv = eval_const_int(E, Ctx);
    if (cv != NO_INT_VAL && cv != 0) return true;
    const Expr* u = E->IgnoreParenImpCasts();
    if (!u) return false;
    if (isa<UnaryExprOrTypeTraitExpr>(u)) return true;
    if (const auto* ec = dyn_cast<ExplicitCastExpr>(u)) {
        return is_expr_provably_nonzero(ec->getSubExpr(), Ctx, depth + 1);
    }
    if (const auto* co = dyn_cast<ConditionalOperator>(u)) {
        const Expr* ce = co->getCond()->IgnoreParenImpCasts();
        const Expr* te = co->getTrueExpr()->IgnoreParenImpCasts();
        const Expr* fe = co->getFalseExpr()->IgnoreParenImpCasts();
        bool t_nz = is_expr_provably_nonzero(te, Ctx, depth + 1);
        bool f_nz = is_expr_provably_nonzero(fe, Ctx, depth + 1);
        if (t_nz && f_nz) return true;
        std::string cs = extract_expr_symbol(ce);
        std::string ts = extract_expr_symbol(te);
        std::string fs = extract_expr_symbol(fe);
        // `x ? x : nz` or `x ? nz : x`
        if ((!cs.empty() && cs == ts && f_nz) || (!cs.empty() && cs == fs && t_nz)) return true;
        // `!x ? nz : x`
        if (const auto* uo = dyn_cast_or_null<UnaryOperator>(ce)) {
            if (uo->getOpcode() == UO_LNot) {
                std::string inner = extract_expr_symbol(uo->getSubExpr());
                if (!inner.empty() && inner == fs && t_nz) return true;
            }
        }
        // `(x == 0 ? nz : x)`, `(x <= 0 ? nz : x)`, `(x != 0 ? x : nz)`, `MAX(a, 1)` = `(a > 1 ? a : 1)` / `(a < 1 ? 1 : a)`
        if (const auto* cbo = dyn_cast_or_null<BinaryOperator>(ce)) {
            auto opc = cbo->getOpcode();
            int64_t rv = eval_const_int(cbo->getRHS(), Ctx);
            int64_t lv = eval_const_int(cbo->getLHS(), Ctx);
            std::string ls = extract_expr_symbol(cbo->getLHS());
            std::string rs = extract_expr_symbol(cbo->getRHS());
            // `x == 0 ? nz : x` / `x <= 0 ? nz : x` / `x < 1 ? nz : x` / `MAX(x, k)` = `x < k ? k : x`
            if (t_nz && !fs.empty() && fs == ls && rv != NO_INT_VAL) {
                if ((opc == BO_EQ && rv == 0) || (opc == BO_LE && rv >= 0) || (opc == BO_LT && rv >= 1)) return true;
            }
            // `x != 0 ? x : nz` / `x > 0 ? x : nz` / `x >= 1 ? x : nz` / `MAX(x, k)` = `x > k ? x : k`
            if (f_nz && !ts.empty() && ts == ls && rv != NO_INT_VAL) {
                if ((opc == BO_NE && rv == 0) || (opc == BO_GT && rv >= 0) || (opc == BO_GE && rv >= 1)) return true;
            }
            // Symmetric constant on LHS: `0 == x ? nz : x`, `1 > x ? 1 : x`, `1 < x ? x : 1`
            if (t_nz && !fs.empty() && fs == rs && lv != NO_INT_VAL) {
                if ((opc == BO_EQ && lv == 0) || (opc == BO_GE && lv >= 0) || (opc == BO_GT && lv >= 1)) return true;
            }
            if (f_nz && !ts.empty() && ts == rs && lv != NO_INT_VAL) {
                if ((opc == BO_NE && lv == 0) || (opc == BO_LT && lv >= 0) || (opc == BO_LE && lv >= 1)) return true;
            }
            // General `MAX(expr, pos_const)`: `(expr > k ? expr : k)` even when `expr` is complex (no simple symbol)
            if (f_nz && (opc == BO_GT || opc == BO_GE) && rv != NO_INT_VAL && rv >= 1) return true;
            if (t_nz && (opc == BO_LT || opc == BO_LE) && rv != NO_INT_VAL && rv >= 1) return true;
            if (f_nz && (opc == BO_LT || opc == BO_LE) && lv != NO_INT_VAL && lv >= 1) return true;
            if (t_nz && (opc == BO_GT || opc == BO_GE) && lv != NO_INT_VAL && lv >= 1) return true;
        }
    } else if (const auto* bco = dyn_cast<BinaryConditionalOperator>(u)) {
        if (is_expr_provably_nonzero(bco->getFalseExpr(), Ctx, depth + 1)) return true;
    } else if (const auto* bo = dyn_cast<BinaryOperator>(u)) {
        if (bo->getOpcode() == BO_Or) {
            int64_t lv = eval_const_int(bo->getLHS(), Ctx);
            int64_t rv = eval_const_int(bo->getRHS(), Ctx);
            if ((lv != NO_INT_VAL && lv != 0) || (rv != NO_INT_VAL && rv != 0)) return true;
        } else if (bo->getOpcode() == BO_Add) {
            int64_t lv = eval_const_int(bo->getLHS(), Ctx);
            int64_t rv = eval_const_int(bo->getRHS(), Ctx);
            bool l_uns = bo->getLHS()->getType()->isUnsignedIntegerType();
            bool r_uns = bo->getRHS()->getType()->isUnsignedIntegerType();
            if ((l_uns && rv != NO_INT_VAL && rv > 0) || (r_uns && lv != NO_INT_VAL && lv > 0)) {
                return true;
            }
        } else if (bo->getOpcode() == BO_Shl) {
            int64_t lv = eval_const_int(bo->getLHS(), Ctx);
            if (lv != NO_INT_VAL && lv > 0) return true;
        } else if (bo->getOpcode() == BO_Mul) {
            if (is_expr_provably_nonzero(bo->getLHS(), Ctx, depth + 1)
                && is_expr_provably_nonzero(bo->getRHS(), Ctx, depth + 1)) {
                return true;
            }
        }
    }
    if (const auto* ce = dyn_cast<CallExpr>(u)) {
        if (const auto* dc = ce->getDirectCallee()) {
            std::string cn = dc->getNameAsString();
            if (cn == "getpagesize" || cn == "sysconf") {
                return true;
            }
        }
    }
    return false;
}

class CpgExtractorVisitor {
    ASTContext& Ctx;
    SourceManager& SM;
    ShardData& S;
    std::unordered_map<const Decl*, uint32_t> decl_nodes;
    std::unordered_set<const Decl*> visited_decls;
    std::unordered_set<const Expr*> active_defaults;
    std::unordered_map<const Stmt*, uint32_t> stmt_to_nid;
    /// Calls an expression makes without writing them (the destructors `delete` runs, the
    /// constructors an implicit constructor runs), in the order they run after the expression.
    std::unordered_map<const Stmt*, std::vector<uint32_t>> stmt_extra_nids;
    std::unordered_set<const ExprWithCleanups*> handled_cleanups;
    std::unordered_map<const Stmt*, uint32_t> expr_to_nid;
    std::unordered_map<std::string, uint32_t> func_nodes;
    uint32_t current_fn = SYM_NONE;
    std::string current_fn_name;
    std::unordered_map<std::string, uint32_t> fn_local_name_count;
    uint32_t current_switch_cond = SYM_NONE;
    uint32_t lock_seq = 0;
    int loop_depth = 0;
    const Expr* addr_of_subexpr = nullptr;

    struct RaiiVarEntry {
        uint32_t var_sym;
        uint32_t type_sym;
        uint8_t dtor_kind;
    };
    std::vector<std::vector<RaiiVarEntry>> raii_scopes;
    std::vector<uint32_t> active_catch_targets;

    // Active CFG-dominating guarded variable sets (Null-guarded and Bounds-guarded)
    std::unordered_set<std::string> active_null_guards;
    std::unordered_set<std::string> active_bounds_guards;
    std::unordered_map<std::string, std::vector<std::string>> active_mul_factors;
    std::unordered_set<std::string> nonzero_const_vars;
    std::unordered_set<std::string> maybe_zero_vars;

    void push_nonnull_guard_with_factors(const std::string& v, std::vector<std::string>& out) {
        if (v.empty()) return;
        out.push_back(v);
        auto it = active_mul_factors.find(v);
        if (it != active_mul_factors.end()) {
            for (const auto& f : it->second) {
                if (!f.empty()) out.push_back(f);
            }
        }
    }

    Span get_span(SourceRange R) {
        if (R.isInvalid()) return Span{0, 0, 0};
        SourceLocation b = SM.getExpansionLoc(R.getBegin());
        SourceLocation e = SM.getExpansionLoc(R.getEnd());
        if (b.isInvalid()) return Span{0, 0, 0};
        uint32_t fid = 0;
        if (!SM.isInMainFile(b)) {
            llvm::StringRef fn = SM.getFilename(b);
            if (!fn.empty()) {
                fid = S.intern_file(fn.str());
            }
        }
        uint32_t off_b = SM.getFileOffset(b);
        uint32_t off_e = e.isValid() ? SM.getFileOffset(e) : off_b;
        uint32_t len = (off_e >= off_b) ? (off_e - off_b + 1) : 0;
        return Span{fid, off_b, len};
    }

    bool is_system_loc(SourceLocation loc) {
        if (loc.isInvalid()) return true;
        return SM.isInSystemHeader(SM.getExpansionLoc(loc));
    }

    static std::string normalize_path_id(llvm::StringRef raw) {
        if (raw.empty()) return "";
        llvm::SmallString<256> buf(raw);
        llvm::sys::path::remove_dots(buf, /*remove_dot_dot=*/true);
        std::string out(buf.str());
        for (char& c : out) {
            if (c == '\\') c = '/';
        }
        return out;
    }

    static bool is_internal_linkage(const Decl* D, bool is_static) {
        if (const auto* nd = dyn_cast_or_null<NamedDecl>(D)) {
            return !nd->isExternallyVisible();
        }
        return is_static;
    }

    std::string normalized_decl_file(const Decl* D) const {
        if (!D) return "";
        SourceLocation loc = SM.getExpansionLoc(D->getLocation());
        if (loc.isInvalid()) return "";
        return normalize_path_id(SM.getFilename(loc));
    }

    // Clang may give operator T<X>() and operator T<Y>() the same USR.
    // Keep the conversion type in the key for definitions, calls and overrides.
    bool generate_decl_usr(const Decl* decl, llvm::SmallVectorImpl<char>& out) {
        if (clang::index::generateUSRForDecl(decl, out)) return true;
        if (const auto* conversion = dyn_cast<CXXConversionDecl>(decl)) {
            QualType type = conversion->getConversionType();
            if (!type.isNull() && !type->isDependentType()) {
                llvm::SmallString<128> key;
                if (!clang::index::generateUSRForType(type.getCanonicalType(), Ctx, key)) {
                    out.push_back('#');
                    out.append(key.begin(), key.end());
                }
            }
        }
        return false;
    }

    std::string linkage_usr(const Decl* D, const std::string& scoped_name, bool is_static) {
        bool internal = is_internal_linkage(D, is_static);
        llvm::SmallString<128> usr_buf;
        std::string usr_str;
        if (D && !generate_decl_usr(D, usr_buf)) {
            usr_str = std::string(usr_buf.str());
        } else {
            usr_str = scoped_name;
        }
        if (internal && !usr_str.empty()) {
            std::string tu_norm = normalize_path_id(S.tu_name);
            std::string decl_file = normalized_decl_file(D);
            usr_str += "#tu=" + tu_norm;
            if (!decl_file.empty()) {
                usr_str += "#file=" + decl_file;
            }
        }
        return usr_str;
    }

    // C prototype parameters only. Zero means no proof. Compare declared
    // types, never the argument spelling (e.g. an integer null constant).
    void parameter_kinds(QualType type, uint8_t (&out)[3]) const {
        if (Ctx.getLangOpts().CPlusPlus || type.isNull()) return;
        if (type->isFunctionPointerType()) type = type->getPointeeType();
        const auto* proto = type->getAs<FunctionProtoType>();
        if (!proto) return;
        for (unsigned i = 0; i < 12 && i < proto->getNumParams(); ++i) {
            QualType param = proto->getParamType(i);
            unsigned kind = param->isPointerType() ? 2 : param->isIntegerType() ? 1 : 0;
            out[i / 4] |= static_cast<uint8_t>(kind << (2 * (i % 4)));
        }
    }

    void emit_usr(uint32_t nid, const Decl* D, const std::string& scoped_name, bool is_static) {
        const bool internal = is_internal_linkage(D, is_static);
        const auto usr_str = linkage_usr(D, scoped_name, is_static);
        SymbolUsrMeta um{};
        um.node_id = nid;
        um.usr_sym = S.intern(usr_str);
        um.scoped_sym = S.intern(scoped_name);
        um.is_static = internal ? 1 : 0;
        if (const auto* fn = dyn_cast_or_null<FunctionDecl>(D))
            parameter_kinds(fn->getType(), um._pad);
        S.symbol_usrs.push_back(um);
    }

    static uint8_t classify_raii_kind(const std::string& tname) {
        if (tname.find("lock_guard") != std::string::npos ||
            tname.find("unique_lock") != std::string::npos ||
            tname.find("scoped_lock") != std::string::npos ||
            tname.find("shared_lock") != std::string::npos) {
            return 2; // lock_guard_unlock
        }
        if (tname.find("unique_ptr") != std::string::npos ||
            tname.find("shared_ptr") != std::string::npos ||
            tname.find("auto_ptr") != std::string::npos) {
            return 1; // smart_ptr_free
        }
        return 0; // generic_dtor
    }

    void emit_raii_dtors_for_scope(const std::vector<RaiiVarEntry>& entries, uint32_t site_nid) {
        for (auto it = entries.rbegin(); it != entries.rend(); ++it) {
            RaiiDtorMeta rm{};
            rm.node_id = site_nid;
            rm.enclosing_fn = current_fn;
            rm.var_sym = it->var_sym;
            rm.type_sym = it->type_sym;
            rm.dtor_kind = it->dtor_kind;
            S.raii_dtors.push_back(rm);
        }
    }

    void emit_path_conds(const Expr* cond, uint32_t branch_nid, uint32_t target_nid, bool is_true) {
        if (!cond) return;
        cond = cond->IgnoreParenImpCasts();
        if (const auto* bo = dyn_cast<BinaryOperator>(cond)) {
            auto opc = bo->getOpcode();
            if (opc == BO_LAnd && is_true) {
                emit_path_conds(bo->getLHS(), branch_nid, target_nid, true);
                emit_path_conds(bo->getRHS(), branch_nid, target_nid, true);
                return;
            }
            if (opc == BO_LOr && !is_true) {
                emit_path_conds(bo->getLHS(), branch_nid, target_nid, false);
                emit_path_conds(bo->getRHS(), branch_nid, target_nid, false);
                return;
            }
            std::string l = extract_expr_symbol(bo->getLHS());
            std::string r = extract_expr_symbol(bo->getRHS());
            int64_t rv = eval_const_int(bo->getRHS(), Ctx);
            if (!l.empty()) {
                uint8_t op_code = 255;
                switch (opc) {
                    case BO_LT: op_code = is_true ? 0 : 3; break;
                    case BO_LE: op_code = is_true ? 1 : 2; break;
                    case BO_GT: op_code = is_true ? 2 : 1; break;
                    case BO_GE: op_code = is_true ? 3 : 0; break;
                    case BO_EQ: op_code = is_true ? 4 : 5; break;
                    case BO_NE: op_code = is_true ? 5 : 4; break;
                    default: break;
                }
                if (op_code != 255) {
                    PathCondMeta pm{};
                    pm.const_val = rv;
                    pm.branch_node = branch_nid;
                    pm.target_node = target_nid;
                    pm.enclosing_fn = current_fn;
                    pm.lhs_sym = S.intern(l);
                    pm.rhs_sym = r.empty() ? SYM_NONE : S.intern(r);
                    pm.op = op_code;
                    pm.is_true_branch = is_true ? 1 : 0;
                    S.path_conds.push_back(pm);
                }
            }
        } else if (const auto* uo = dyn_cast<UnaryOperator>(cond)) {
            if (uo->getOpcode() == UO_LNot) {
                emit_path_conds(uo->getSubExpr(), branch_nid, target_nid, !is_true);
            }
        } else {
            std::string v = extract_expr_symbol(cond);
            if (!v.empty()) {
                PathCondMeta pm{};
                pm.const_val = 0;
                pm.branch_node = branch_nid;
                pm.target_node = target_nid;
                pm.enclosing_fn = current_fn;
                pm.lhs_sym = S.intern(v);
                pm.rhs_sym = SYM_NONE;
                pm.op = is_true ? 6 : 7; // 6=NonNull, 7=IsNull
                pm.is_true_branch = is_true ? 1 : 0;
                S.path_conds.push_back(pm);
            }
        }
    }

    /// Collects variables guarded in the `Then` branch (positive) vs `Else`/post-exit branch (negative).
    void collect_cond_guards(
        const Expr* cond,
        uint32_t if_nid,
        std::vector<std::string>& then_null,
        std::vector<std::string>& else_null,
        std::vector<std::string>& then_bounds,
        std::vector<std::string>& else_bounds
    ) {
        if (!cond) return;
        while (cond) {
            cond = cond->IgnoreParenImpCasts();
            if (const auto* ce = dyn_cast<CallExpr>(cond)) {
                if (const auto* dc = ce->getDirectCallee()) {
                    if (dc->getNameAsString() == "__builtin_expect" && ce->getNumArgs() >= 1) {
                        cond = ce->getArg(0);
                        continue;
                    }
                }
            }
            break;
        }
        if (!cond) return;
        if (const auto* bo = dyn_cast<BinaryOperator>(cond)) {
            auto op = bo->getOpcode();
            if (op == BO_LAnd) {
                collect_cond_guards(bo->getLHS(), if_nid, then_null, else_null, then_bounds, else_bounds);
                collect_cond_guards(bo->getRHS(), if_nid, then_null, else_null, then_bounds, else_bounds);
                return;
            }
            if (op == BO_LOr) {
                // For `if (!a || !b) return;`, both a and b are non-null in the else/post-exit path
                std::vector<std::string> tn1, en1, tb1, eb1;
                collect_cond_guards(bo->getLHS(), if_nid, tn1, en1, tb1, eb1);
                collect_cond_guards(bo->getRHS(), if_nid, tn1, en1, tb1, eb1);
                else_null.insert(else_null.end(), en1.begin(), en1.end());
                else_bounds.insert(else_bounds.end(), eb1.begin(), eb1.end());
                return;
            }
            if (op == BO_Assign) {
                std::string l = extract_expr_symbol(bo->getLHS());
                if (!l.empty()) {
                    push_nonnull_guard_with_factors(l, then_null);
                    GuardMeta gm{0, if_nid, current_fn, S.intern(l), SYM_NONE, 0, 1, {}};
                    S.guard_metas.push_back(gm);
                }
                return;
            }
            if (op == BO_NE || op == BO_EQ) {
                auto sym_or_assign_lhs = [](const Expr* e) -> std::string {
                    if (!e) return "";
                    const Expr* c = e->IgnoreParenImpCasts();
                    if (const auto* abo = dyn_cast<BinaryOperator>(c)) {
                        if (abo->getOpcode() == BO_Assign) return extract_expr_symbol(abo->getLHS());
                    }
                    return extract_expr_symbol(e);
                };
                std::string l = sym_or_assign_lhs(bo->getLHS());
                std::string r = sym_or_assign_lhs(bo->getRHS());
                int64_t lv = eval_const_int(bo->getLHS(), Ctx);
                int64_t rv = eval_const_int(bo->getRHS(), Ctx);
                bool r_zero = (rv == 0 || bo->getRHS()->isNullPointerConstant(Ctx, Expr::NPC_ValueDependentIsNull));
                bool l_zero = (lv == 0 || bo->getLHS()->isNullPointerConstant(Ctx, Expr::NPC_ValueDependentIsNull));
                if (op == BO_NE && r_zero && isa<BinaryOperator>(bo->getLHS()->IgnoreParenImpCasts())) {
                    collect_cond_guards(bo->getLHS(), if_nid, then_null, else_null, then_bounds, else_bounds);
                    return;
                }
                if (op == BO_NE && l_zero && isa<BinaryOperator>(bo->getRHS()->IgnoreParenImpCasts())) {
                    collect_cond_guards(bo->getRHS(), if_nid, then_null, else_null, then_bounds, else_bounds);
                    return;
                }
                std::string var = (!l.empty() && r_zero) ? l : ((!r.empty() && l_zero) ? r : "");
                if (!var.empty()) {
                    if (op == BO_NE) push_nonnull_guard_with_factors(var, then_null);
                    else push_nonnull_guard_with_factors(var, else_null);
                    GuardMeta gm{0, if_nid, current_fn, S.intern(var), SYM_NONE, 0, 1, {}};
                    S.guard_metas.push_back(gm);
                }
            } else if (op == BO_LT || op == BO_LE || op == BO_GT || op == BO_GE) {
                std::string l = extract_expr_symbol(bo->getLHS());
                int64_t rv = eval_const_int(bo->getRHS(), Ctx);
                bool rf_zero = false;
                bool rf_nonneg = (rv == NO_INT_VAL) && is_const_float_nonneg(bo->getRHS(), rf_zero);
                // Unsigned upper-bound arithmetic proof: `u < n` (or `n > u`) with unsigned `u` implies `n >= 1` (`n != 0`)!
                if (op == BO_LT) {
                    std::string r_sym = extract_expr_symbol(bo->getRHS());
                    if (!r_sym.empty()
                        && (bo->getLHS()->getType()->isUnsignedIntegerType()
                            || bo->getRHS()->getType()->isUnsignedIntegerType())) {
                        then_null.push_back(r_sym);
                        then_bounds.push_back(r_sym);
                    }
                } else if (op == BO_GT) {
                    if (!l.empty()
                        && (bo->getLHS()->getType()->isUnsignedIntegerType()
                            || bo->getRHS()->getType()->isUnsignedIntegerType())) {
                        then_null.push_back(l);
                        then_bounds.push_back(l);
                    }
                }
                if (!l.empty() && (rv != NO_INT_VAL || rf_nonneg)) {
                    if (op == BO_GT && (rv >= 0 || rf_nonneg)) {
                        then_bounds.push_back(l);
                        then_null.push_back(l);
                    } else if (op == BO_LE && ((rv != NO_INT_VAL && rv >= 0) || rf_nonneg)) {
                        else_bounds.push_back(l);
                        else_null.push_back(l);
                    } else if (op == BO_GE && ((rv != NO_INT_VAL && rv >= 1) || (rf_nonneg && !rf_zero))) {
                        then_bounds.push_back(l);
                        then_null.push_back(l);
                    } else if (op == BO_LT && ((rv != NO_INT_VAL && rv >= 1) || (rf_nonneg && !rf_zero))) {
                        else_bounds.push_back(l);
                        else_null.push_back(l);
                    } else if (rv != NO_INT_VAL) {
                        then_bounds.push_back(l);
                        else_bounds.push_back(l);
                    }
                    GuardMeta gm{rv != NO_INT_VAL ? rv : 0, if_nid, current_fn, S.intern(l), SYM_NONE, 1, 1, {}};
                    S.guard_metas.push_back(gm);
                }
                // Detect unsigned wraparound zero/minus-one guard: `(unsigned)x + 1u <= 1u` or `< 2u`
                if (rv != NO_INT_VAL && ((op == BO_LE && rv == 1) || (op == BO_LT && rv == 2))) {
                    if (const auto* add_bo = dyn_cast<BinaryOperator>(bo->getLHS()->IgnoreParenImpCasts())) {
                        if (add_bo->getOpcode() == BO_Add) {
                            int64_t al = eval_const_int(add_bo->getLHS(), Ctx);
                            int64_t ar = eval_const_int(add_bo->getRHS(), Ctx);
                            std::string wrap_var;
                            if (ar == 1) wrap_var = extract_expr_symbol(add_bo->getLHS());
                            else if (al == 1) wrap_var = extract_expr_symbol(add_bo->getRHS());
                            if (!wrap_var.empty()) {
                                else_null.push_back(wrap_var);
                                else_bounds.push_back(wrap_var);
                                GuardMeta gm{0, if_nid, current_fn, S.intern(wrap_var), SYM_NONE, 0, 1, {}};
                                S.guard_metas.push_back(gm);
                            }
                        }
                    }
                }
            }
        } else if (const auto* uo = dyn_cast<UnaryOperator>(cond)) {
            if (uo->getOpcode() == UO_LNot) {
                std::string v = extract_expr_symbol(uo->getSubExpr());
                if (!v.empty()) {
                    push_nonnull_guard_with_factors(v, else_null);
                    GuardMeta gm{0, if_nid, current_fn, S.intern(v), SYM_NONE, 0, 1, {}};
                    S.guard_metas.push_back(gm);
                }
            }
        } else {
            std::string v = extract_expr_symbol(cond);
            if (!v.empty()) {
                push_nonnull_guard_with_factors(v, then_null);
                GuardMeta gm{0, if_nid, current_fn, S.intern(v), SYM_NONE, 0, 1, {}};
                S.guard_metas.push_back(gm);
            }
        }
    }

    void extract_init_list(
        uint32_t table_sym,
        uint32_t var_node,
        const InitListExpr* ILE,
        int64_t row_idx,
        int64_t col_idx,
        int depth
    ) {
        if (!ILE || depth > 8) return;
        QualType qt = ILE->getType().getCanonicalType();
        const RecordDecl* RD = qt->isRecordType() ? qt->getAsRecordDecl() : nullptr;
        std::string rec_name;
        if (RD) {
            rec_name = RD->getNameAsString();
            if (rec_name.empty()) {
                if (const auto* td = RD->getTypedefNameForAnonDecl()) rec_name = td->getNameAsString();
            }
        }

        std::vector<const FieldDecl*> fields;
        if (RD) {
            for (const FieldDecl* fd : RD->fields()) fields.push_back(fd);
        }

        unsigned n = ILE->getNumInits();
        for (unsigned i = 0; i < n; ++i) {
            const Expr* init = ILE->getInit(i);
            if (!init) continue;
            if (const auto* inner = dyn_cast<InitListExpr>(init->IgnoreParenImpCasts())) {
                if (RD && i < fields.size()) {
                    extract_init_list(table_sym, var_node, inner, row_idx, col_idx, depth + 1);
                } else if (row_idx < 0) {
                    extract_init_list(table_sym, var_node, inner, static_cast<int64_t>(i), -1, depth + 1);
                } else {
                    extract_init_list(table_sym, var_node, inner, row_idx, static_cast<int64_t>(i), depth + 1);
                }
                continue;
            }

            uint32_t field_sym = SYM_NONE;
            std::string canonical_field;
            int64_t r = row_idx;
            int64_t c = col_idx;
            if (RD && i < fields.size()) {
                std::string fn = fields[i]->getNameAsString();
                field_sym = S.intern(fn);
                if (!rec_name.empty()) canonical_field = rec_name + "::" + fn;
            } else if (r < 0) {
                r = static_cast<int64_t>(i);
            } else if (c < 0) {
                c = static_cast<int64_t>(i);
            }

            std::string fn_name;
            bool is_fn = is_func_ref(init, fn_name);
            std::string sym_str = is_fn ? fn_name : extract_expr_symbol(init);
            int64_t int_val = is_fn ? NO_INT_VAL : eval_const_int(init, Ctx);

            if (is_fn || !sym_str.empty() || int_val != NO_INT_VAL) {
                InitBinding b{};
                b.row_idx = r;
                b.col_idx = c;
                b.val_int = int_val;
                b.table_sym = table_sym;
                b.field_sym = field_sym;
                b.val_sym = S.intern(sym_str);
                b.node_id = var_node;
                b.is_func_ptr = is_fn ? 1 : 0;
                S.init_bindings.push_back(b);

                // Also emit canonical `StructType::field` binding for type-based indirect calls!
                if (is_fn && !canonical_field.empty()) {
                    InitBinding cb = b;
                    cb.table_sym = S.intern(canonical_field);
                    S.init_bindings.push_back(cb);
                }
                // Emit FieldStore PtrConstraint (`var.field = fn_or_ptr`) for interprocedural struct callback propagation.
                if (field_sym != SYM_NONE && (is_fn || !sym_str.empty())) {
                    PtrConstraint pc{var_node, current_fn, table_sym, S.intern(sym_str), field_sym, 6, {}};
                    S.ptr_constraints.push_back(pc);
                }
            }
        }
    }

    void connect_cfg(const std::vector<uint32_t>& preds, uint32_t dst) {
        for (uint32_t p : preds) {
            if (p != SYM_NONE) S.edges_cfg.emplace_back(p, dst);
        }
    }

    /// Replaces ad-hoc AST CFG edges for `fd` with Clang's true compiler-generated CFG
    /// (`clang::CFG::buildCFG`), giving exact `goto`, `switch`, `break`, `continue`,
    /// short-circuit, `noreturn` pruning, C++ exception, and implicit RAII dtor flow.

    /// V2 Unified SSA IR Lowering: lowers `clang::CFG::buildCFG` blocks, statements,
    /// expressions, and terminators directly into 3-address SSA IR (`SsaBlockMeta`,
    /// `SsaEdgeMeta`, `SsaInstMeta`) for the V2 Reduced-Product Abstract Interpreter.
    void lower_clang_cfg_to_ssa(
        const FunctionDecl* fd,
        uint32_t fn_nid,
        const CFG& cfg,
        const std::unordered_set<const CFGBlock*>& reachable,
        const std::vector<const CFGBlock*>& order
    ) {
        const CFGBlock* entry = &cfg.getEntry();
        const CFGBlock* exit_blk = &cfg.getExit();
        uint32_t next_val = 1;

        auto type_flags = [&](QualType qt) -> uint8_t {
            uint8_t fl = SSAF_None;
            if (qt.isNull()) return fl;
            QualType can = qt.getCanonicalType();
            if (can->isPointerType() || can->isReferenceType() || can->isArrayType()) {
                fl |= SSAF_IsPointer;
            }
            if (can->isUnsignedIntegerType()) {
                fl |= SSAF_IsUnsigned;
            }
            return fl;
        };

        auto lookup_cpg = [&](const Stmt* st) -> uint32_t {
            if (!st) return SYM_NONE;
            auto ite = expr_to_nid.find(st);
            if (ite != expr_to_nid.end()) return ite->second;
            auto it = stmt_to_nid.find(st);
            if (it != stmt_to_nid.end()) return it->second;
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(st)) {
                auto it2 = stmt_to_nid.find(ewc->getSubExpr());
                if (it2 != stmt_to_nid.end()) return it2->second;
            }
            if (const auto* ex = dyn_cast<Expr>(st)) {
                auto it3 = stmt_to_nid.find(ex->IgnoreParens());
                if (it3 != stmt_to_nid.end()) return it3->second;
            }
            return SYM_NONE;
        };

        auto field_canon_sym = [&](const MemberExpr* me) -> uint32_t {
            if (!me) return SYM_NONE;
            const ValueDecl* md = me->getMemberDecl();
            if (!md) return SYM_NONE;
            std::string fname = md->getNameAsString();
            if (fname.empty()) return SYM_NONE;
            if (const auto* fd_mem = dyn_cast<FieldDecl>(md)) {
                if (const RecordDecl* rd = fd_mem->getParent()) {
                    std::string rname = rd->getNameAsString();
                    if (!rname.empty()) {
                        return S.intern(rname + "::" + fname);
                    }
                }
            }
            return S.intern(fname);
        };

        auto is_nullable_alloc_name = [](const std::string& n) -> bool {
            return n == "malloc" || n == "calloc" || n == "realloc" || n == "strdup" ||
                   n == "strndup" || n == "fopen" || n == "fdopen" || n == "popen" ||
                   n == "aligned_alloc" || n == "valloc" || n == "pvalloc" || n == "memalign" ||
                   n == "getenv" || n == "strchr" || n == "strrchr" || n == "strstr" ||
                   n == "memchr" || n == "bsearch";
        };
        auto is_nonnull_alloc_name = [](const std::string& n) -> bool {
            return n == "xmalloc" || n == "xcalloc" || n == "xrealloc" || n == "xstrdup" ||
                   n == "emalloc" || n == "ecalloc" || n == "zmalloc" || n == "zcalloc" ||
                   n == "alloca" || n == "__builtin_alloca" || n == "operator new";
        };
        auto is_assume_name = [](const std::string& n) -> bool {
            return n == "__builtin_assume" || n == "assert" || n == "__assert_fail" ||
                   n == "BUG_ON" || n == "CHECK" || n == "DCHECK";
        };

        std::unordered_set<const Stmt*> cfg_split_subexprs;
        for (const CFGBlock* b : order) {
            const Stmt* t = b->getTerminatorStmt();
            if (const auto* bo = dyn_cast_or_null<BinaryOperator>(t)) {
                if (bo->getOpcode() == BO_LOr || bo->getOpcode() == BO_LAnd) {
                    if (bo->getRHS()) cfg_split_subexprs.insert(bo->getRHS()->IgnoreParenImpCasts());
                }
            } else if (const auto* co = dyn_cast_or_null<ConditionalOperator>(t)) {
                if (co->getTrueExpr()) cfg_split_subexprs.insert(co->getTrueExpr()->IgnoreParenImpCasts());
                if (co->getFalseExpr()) cfg_split_subexprs.insert(co->getFalseExpr()->IgnoreParenImpCasts());
            }
        }
        for (const CFGBlock* b : order) {
            uint32_t bid = b->getBlockID();
            uint32_t inst_start = static_cast<uint32_t>(S.ssa_insts.size());

            auto emit = [&](uint8_t op, uint32_t dst, uint32_t s1, uint32_t s2,
                            uint32_t sym, uint32_t tsym, int64_t cval,
                            uint32_t cpg_nid, uint8_t fl) {
                SsaInstMeta inst{};
                inst.const_val = cval;
                inst.enclosing_fn = fn_nid;
                inst.block_id = bid;
                inst.cpg_node = cpg_nid;
                inst.dst_val = dst;
                inst.src1_val = s1;
                inst.src2_val = s2;
                inst.sym_id = sym;
                inst.type_sym = tsym;
                inst.op = op;
                inst.flags = fl;
                S.ssa_insts.push_back(inst);
            };

            // Entry block: materialize function parameters into SSA + var store
            if (b == entry) {
                unsigned pidx = 0;
                for (const ParmVarDecl* pvd : fd->parameters()) {
                    std::string pname = pvd ? pvd->getNameAsString() : "";
                    if (!pname.empty()) {
                        uint32_t psym = S.intern(pname);
                        uint32_t pv = next_val++;
                        uint8_t fl = type_flags(pvd->getType());
                        emit(SSA_Param, pv, SYM_NONE, SYM_NONE, psym, SYM_NONE,
                             static_cast<int64_t>(pidx), SYM_NONE, fl);
                        emit(SSA_Store, SYM_NONE, SYM_NONE, pv, psym, SYM_NONE,
                             NO_INT_VAL, SYM_NONE, fl);
                    }
                    ++pidx;
                }
            }


            std::unordered_map<const Stmt*, uint32_t> val_cache;
            bool suppress_verdicts = false;
            std::function<uint32_t(const Expr*, int)> lower_expr;
            std::function<void(const Expr*, uint32_t, uint32_t, int)> emit_store_lvalue;

            emit_store_lvalue = [&](const Expr* lhs, uint32_t val, uint32_t cpg_nid, int depth) {
                if (!lhs || depth > 24) return;
                lhs = lhs->IgnoreParens();
                if (const auto* dre = dyn_cast<DeclRefExpr>(lhs)) {
                    if (const auto* vd = dyn_cast<VarDecl>(dre->getDecl())) {
                        std::string vname = decl_unique_name(vd);
                        if (!vname.empty()) {
                            uint8_t fl = type_flags(vd->getType());
                            if (vd->hasGlobalStorage() && !vd->isStaticLocal()) fl |= SSAF_IsGlobal;
                            emit(SSA_Store, SYM_NONE, SYM_NONE, val, S.intern(vname), SYM_NONE,
                                 NO_INT_VAL, cpg_nid, fl);
                        }
                    }
                    return;
                }
                if (const auto* me = dyn_cast<MemberExpr>(lhs)) {
                    uint32_t fsym = field_canon_sym(me);
                    uint8_t fl = type_flags(me->getType());
                    if (me->isArrow()) {
                        uint32_t bv = lower_expr(me->getBase(), depth + 1);
                        emit(SSA_FieldStore, SYM_NONE, bv, val, fsym, SYM_NONE,
                             1, cpg_nid, fl | SSAF_IsPointer);
                    } else {
                        uint32_t bv = lower_expr(me->getBase(), depth + 1);
                        emit(SSA_FieldStore, SYM_NONE, bv, val, fsym, SYM_NONE,
                             0, cpg_nid, fl);
                    }
                    return;
                }
                if (const auto* uo = dyn_cast<UnaryOperator>(lhs)) {
                    if (uo->getOpcode() == UO_Deref) {
                        uint32_t pv = lower_expr(uo->getSubExpr(), depth + 1);
                        emit(SSA_Deref, SYM_NONE, pv, SYM_NONE, SYM_NONE, SYM_NONE,
                             1, lookup_cpg(uo), SSAF_IsPointer);
                        emit(SSA_Store, SYM_NONE, pv, val, SYM_NONE, SYM_NONE,
                             NO_INT_VAL, cpg_nid, type_flags(uo->getType()));
                    }
                    return;
                }
                if (const auto* ase = dyn_cast<ArraySubscriptExpr>(lhs)) {
                    const Expr* base = ase->getBase();
                    uint32_t bv = lower_expr(base, depth + 1);
                    uint32_t iv = lower_expr(ase->getIdx(), depth + 1);
                    int64_t is_ptr_base = (base && base->IgnoreParenImpCasts()->getType()->isPointerType()) ? 1 : 0;
                    emit(SSA_Deref, SYM_NONE, bv, iv, SYM_NONE, SYM_NONE,
                         is_ptr_base, lookup_cpg(ase), is_ptr_base ? SSAF_IsPointer : 0);
                }
            };

            lower_expr = [&](const Expr* E, int depth) -> uint32_t {
                if (!E || depth > 24) return SYM_NONE;
                auto itc = val_cache.find(E);
                if (itc != val_cache.end()) return itc->second;

                uint32_t cpg_nid = suppress_verdicts ? SYM_NONE : lookup_cpg(E);
                uint8_t fl = type_flags(E->getType());

                if (const auto* pe = dyn_cast<ParenExpr>(E)) {
                    uint32_t v = lower_expr(pe->getSubExpr(), depth + 1);
                    val_cache[E] = v;
                    return v;
                }
                if (const auto* ewc = dyn_cast<ExprWithCleanups>(E)) {
                    uint32_t v = lower_expr(ewc->getSubExpr(), depth + 1);
                    val_cache[E] = v;
                    return v;
                }
                if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(E)) {
                    uint32_t v = lower_expr(mte->getSubExpr(), depth + 1);
                    val_cache[E] = v;
                    return v;
                }
                if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(E)) {
                    uint32_t v = lower_expr(bte->getSubExpr(), depth + 1);
                    val_cache[E] = v;
                    return v;
                }
                if (const auto* ce = dyn_cast<CastExpr>(E)) {
                    CastKind ck = ce->getCastKind();
                    if (ck == CK_NullToPointer || ck == CK_NullToMemberPointer) {
                        uint32_t dst = next_val++;
                        emit(SSA_ConstNull, dst, SYM_NONE, SYM_NONE, SYM_NONE, SYM_NONE,
                             0, cpg_nid, fl | SSAF_IsPointer | SSAF_HasConstVal);
                        val_cache[E] = dst;
                        return dst;
                    }
                    if (ck == CK_ArrayToPointerDecay || ck == CK_FunctionToPointerDecay) {
                        uint32_t sv = lower_expr(ce->getSubExpr(), depth + 1);
                        uint32_t dst = next_val++;
                        uint32_t sym = SYM_NONE;
                        if (const auto* dre = dyn_cast<DeclRefExpr>(ce->getSubExpr()->IgnoreParens())) {
                            if (dre->getDecl()) sym = S.intern(decl_unique_name(dre->getDecl()));
                        }
                        emit(SSA_AddrOf, dst, sv, SYM_NONE, sym, SYM_NONE,
                             NO_INT_VAL, cpg_nid, fl | SSAF_IsPointer);
                        val_cache[E] = dst;
                        return dst;
                    }
                    uint32_t sv = lower_expr(ce->getSubExpr(), depth + 1);
                    if (sv == SYM_NONE) { val_cache[E] = SYM_NONE; return SYM_NONE; }
                    // Preserve unsigned/pointer cast semantics
                    if (ck == CK_IntegralCast || ck == CK_BitCast || ck == CK_PointerToIntegral ||
                        ck == CK_IntegralToPointer) {
                        uint32_t dst = next_val++;
                        int64_t copy_meta = NO_INT_VAL;
                        if (ck == CK_IntegralCast) {
                            QualType srcTy = ce->getSubExpr()->getType();
                            QualType dstTy = ce->getType();
                            if (srcTy->isIntegerType() && dstTy->isIntegerType() && !dstTy->isBooleanType()) {
                                uint64_t sbits = Ctx.getIntWidth(srcTy);
                                uint64_t dbits = Ctx.getIntWidth(dstTy);
                                if (dbits > 0 && sbits > 0 && dbits < sbits && sbits <= 256 && dbits <= 256) {
                                    copy_meta = static_cast<int64_t>((sbits << 16) | dbits);
                                }
                            }
                        }
                        emit(SSA_Copy, dst, sv, SYM_NONE, SYM_NONE, SYM_NONE,
                             copy_meta, cpg_nid, fl);
                        val_cache[E] = dst;
                        return dst;
                    }
                    val_cache[E] = sv;
                    return sv;
                }
                if (const auto* il = dyn_cast<IntegerLiteral>(E)) {
                    int64_t v = safeLit64(il->getValue());
                    uint32_t dst = next_val++;
                    emit(SSA_ConstInt, dst, SYM_NONE, SYM_NONE, SYM_NONE, SYM_NONE,
                         v, cpg_nid, fl | SSAF_HasConstVal);
                    val_cache[E] = dst;
                    return dst;
                }
                if (const auto* cl = dyn_cast<CharacterLiteral>(E)) {
                    int64_t v = static_cast<int64_t>(cl->getValue());
                    uint32_t dst = next_val++;
                    emit(SSA_ConstInt, dst, SYM_NONE, SYM_NONE, SYM_NONE, SYM_NONE,
                         v, cpg_nid, fl | SSAF_HasConstVal);
                    val_cache[E] = dst;
                    return dst;
                }
                if (const auto* bl = dyn_cast<CXXBoolLiteralExpr>(E)) {
                    uint32_t dst = next_val++;
                    emit(SSA_ConstInt, dst, SYM_NONE, SYM_NONE, SYM_NONE, SYM_NONE,
                         bl->getValue() ? 1 : 0, cpg_nid, fl | SSAF_HasConstVal);
                    val_cache[E] = dst;
                    return dst;
                }
                if (isa<CXXNullPtrLiteralExpr>(E) || isa<GNUNullExpr>(E)) {
                    uint32_t dst = next_val++;
                    emit(SSA_ConstNull, dst, SYM_NONE, SYM_NONE, SYM_NONE, SYM_NONE,
                         0, cpg_nid, fl | SSAF_IsPointer | SSAF_HasConstVal);
                    val_cache[E] = dst;
                    return dst;
                }
                if (isa<StringLiteral>(E)) {
                    uint32_t dst = next_val++;
                    emit(SSA_AddrOf, dst, SYM_NONE, SYM_NONE, SYM_NONE, SYM_NONE,
                         1, cpg_nid, fl | SSAF_IsPointer);
                    val_cache[E] = dst;
                    return dst;
                }
                if (const auto* uett = dyn_cast<UnaryExprOrTypeTraitExpr>(E)) {
                    int64_t sz = 1;
                    Expr::EvalResult er;
                    if (can_eval_as_int(uett) && uett->EvaluateAsInt(er, Ctx)) {
                        sz = safeSExt64(er.Val.getInt());
                        if (sz <= 0) sz = 1;
                    }
                    uint32_t dst = next_val++;
                    emit(SSA_Sizeof, dst, SYM_NONE, SYM_NONE, SYM_NONE, SYM_NONE,
                         sz, cpg_nid, fl | SSAF_IsUnsigned | SSAF_HasConstVal);
                    val_cache[E] = dst;
                    return dst;
                }
                if (isa<CXXThisExpr>(E)) {
                    uint32_t dst = next_val++;
                    emit(SSA_Load, dst, SYM_NONE, SYM_NONE, S.intern("this"), SYM_NONE,
                         NO_INT_VAL, cpg_nid, fl | SSAF_IsPointer);
                    val_cache[E] = dst;
                    return dst;
                }
                if (const auto* dre = dyn_cast<DeclRefExpr>(E)) {
                    const ValueDecl* d = dre->getDecl();
                    if (const auto* ecd = dyn_cast_or_null<EnumConstantDecl>(d)) {
                        int64_t ev = safeSExt64(ecd->getInitVal());
                        uint32_t dst = next_val++;
                        emit(SSA_ConstInt, dst, SYM_NONE, SYM_NONE, SYM_NONE, SYM_NONE,
                             ev, cpg_nid, fl | SSAF_HasConstVal);
                        val_cache[E] = dst;
                        return dst;
                    }
                    if (isa_and_nonnull<FunctionDecl>(d)) {
                        uint32_t dst = next_val++;
                        emit(SSA_AddrOf, dst, SYM_NONE, SYM_NONE, S.intern(d->getNameAsString()),
                             SYM_NONE, 1, cpg_nid, fl | SSAF_IsPointer);
                        val_cache[E] = dst;
                        return dst;
                    }
                    if (const auto* vd = dyn_cast_or_null<VarDecl>(d)) {
                        std::string vname = decl_unique_name(vd);
                        uint32_t vsym = S.intern(vname);
                        uint32_t dst = next_val++;
                        if (vd->getType()->isArrayType()) {
                            emit(SSA_AddrOf, dst, SYM_NONE, SYM_NONE, vsym, SYM_NONE,
                                 1, cpg_nid, fl | SSAF_IsPointer);
                            val_cache[E] = dst;
                            return dst;
                        }
                        uint8_t vfl = fl;
                        if (vd->hasGlobalStorage() && !vd->isStaticLocal()) vfl |= SSAF_IsGlobal;
                        int64_t cval = NO_INT_VAL;
                        if (vd->getType().isConstQualified() && vd->hasInit() &&
                            !vd->getType()->isDependentType() && !vd->getInit()->isValueDependent()) {
                            Expr::EvalResult er;
                            if (can_eval_as_int(vd->getInit()) && vd->getInit()->EvaluateAsInt(er, Ctx)) {
                                cval = safeSExt64(er.Val.getInt());
                                vfl |= SSAF_HasConstVal | SSAF_IsStaticConst;
                            }
                        }
                        emit(SSA_Load, dst, SYM_NONE, SYM_NONE, vsym, SYM_NONE,
                             cval, cpg_nid, vfl);
                        val_cache[E] = dst;
                        return dst;
                    }
                    return SYM_NONE;
                }
                if (const auto* me = dyn_cast<MemberExpr>(E)) {
                    uint32_t fsym = field_canon_sym(me);
                    uint32_t bv = lower_expr(me->getBase(), depth + 1);
                    uint32_t dst = next_val++;
                    int64_t is_arrow = me->isArrow() ? 1 : 0;
                    uint8_t mfl = fl;
                    if (me->getType()->isArrayType()) {
                        // Address of embedded array member `s->arr` is non-null if `s` is non-null
                        emit(SSA_FieldAddr, dst, bv, SYM_NONE, fsym, SYM_NONE,
                             is_arrow, cpg_nid, mfl | SSAF_IsPointer);
                    } else {
                        emit(SSA_FieldLoad, dst, bv, SYM_NONE, fsym, SYM_NONE,
                             is_arrow, cpg_nid, mfl);
                    }
                    val_cache[E] = dst;
                    return dst;
                }
                if (const auto* ase = dyn_cast<ArraySubscriptExpr>(E)) {
                    const Expr* base = ase->getBase();
                    uint32_t bv = lower_expr(base, depth + 1);
                    uint32_t iv = lower_expr(ase->getIdx(), depth + 1);
                    uint32_t dst = next_val++;
                    int64_t is_ptr_base = (base && base->IgnoreParenImpCasts()->getType()->isPointerType()) ? 1 : 0;
                    emit(SSA_Deref, dst, bv, iv, SYM_NONE, SYM_NONE,
                         is_ptr_base, cpg_nid, fl);
                    val_cache[E] = dst;
                    return dst;
                }
                if (const auto* uo = dyn_cast<UnaryOperator>(E)) {
                    UnaryOperatorKind uk = uo->getOpcode();
                    if (uk == UO_AddrOf) {
                        const Expr* sub = uo->getSubExpr()->IgnoreParens();
                        if (const auto* me = dyn_cast<MemberExpr>(sub)) {
                            uint32_t fsym = field_canon_sym(me);
                            uint32_t bv = lower_expr(me->getBase(), depth + 1);
                            uint32_t dst = next_val++;
                            int64_t is_arrow = me->isArrow() ? 1 : 0;
                            uint32_t me_nid = suppress_verdicts ? SYM_NONE : lookup_cpg(me);
                            if (me_nid == SYM_NONE) me_nid = cpg_nid;
                            emit(SSA_FieldAddr, dst, bv, SYM_NONE, fsym, SYM_NONE,
                                 is_arrow, me_nid, fl | SSAF_IsPointer);
                            val_cache[E] = dst;
                            return dst;
                        }
                        uint32_t sym = SYM_NONE;
                        if (const auto* dre = dyn_cast<DeclRefExpr>(sub)) {
                            if (dre->getDecl()) sym = S.intern(decl_unique_name(dre->getDecl()));
                        }
                        uint32_t dst = next_val++;
                        emit(SSA_AddrOf, dst, SYM_NONE, SYM_NONE, sym, SYM_NONE,
                             1, cpg_nid, fl | SSAF_IsPointer);
                        val_cache[E] = dst;
                        return dst;
                    }
                    if (uk == UO_Deref) {
                        uint32_t sv = lower_expr(uo->getSubExpr(), depth + 1);
                        uint32_t dst = next_val++;
                        emit(SSA_Deref, dst, sv, SYM_NONE, SYM_NONE, SYM_NONE,
                             1, cpg_nid, fl);
                        val_cache[E] = dst;
                        return dst;
                    }
                    if (uk == UO_PreInc || uk == UO_PostInc || uk == UO_PreDec || uk == UO_PostDec) {
                        uint32_t vold = lower_expr(uo->getSubExpr(), depth + 1);
                        uint32_t vone = next_val++;
                        emit(SSA_ConstInt, vone, SYM_NONE, SYM_NONE, SYM_NONE, SYM_NONE,
                             1, cpg_nid, SSAF_HasConstVal);
                        uint32_t vnew = next_val++;
                        uint8_t aop = (uk == UO_PreInc || uk == UO_PostInc) ? SSA_Add : SSA_Sub;
                        emit(aop, vnew, vold, vone, SYM_NONE, SYM_NONE,
                             NO_INT_VAL, cpg_nid, fl);
                        emit_store_lvalue(uo->getSubExpr(), vnew, cpg_nid, depth + 1);
                        uint32_t res = (uk == UO_PreInc || uk == UO_PreDec) ? vnew : vold;
                        val_cache[E] = res;
                        return res;
                    }
                    uint32_t sv = lower_expr(uo->getSubExpr(), depth + 1);
                    if (uk == UO_Plus) {
                        val_cache[E] = sv;
                        return sv;
                    }
                    if (uk == UO_Minus) {
                        uint32_t dst = next_val++;
                        emit(SSA_Neg, dst, sv, SYM_NONE, SYM_NONE, SYM_NONE, NO_INT_VAL, cpg_nid, fl);
                        val_cache[E] = dst;
                        return dst;
                    }
                    if (uk == UO_LNot) {
                        uint32_t dst = next_val++;
                        emit(SSA_LogNot, dst, sv, SYM_NONE, SYM_NONE, SYM_NONE, NO_INT_VAL, cpg_nid, fl);
                        val_cache[E] = dst;
                        return dst;
                    }
                    val_cache[E] = sv;
                    return sv;
                }
                if (const auto* bo = dyn_cast<BinaryOperator>(E)) {
                    BinaryOperatorKind bk = bo->getOpcode();
                    if (bk == BO_Comma) {
                        (void)lower_expr(bo->getLHS(), depth + 1);
                        uint32_t rv = lower_expr(bo->getRHS(), depth + 1);
                        val_cache[E] = rv;
                        return rv;
                    }
                    if (bk == BO_Assign) {
                        uint32_t rv = lower_expr(bo->getRHS(), depth + 1);
                        emit_store_lvalue(bo->getLHS(), rv, cpg_nid, depth + 1);
                        val_cache[E] = rv;
                        return rv;
                    }
                    auto map_binop = [](BinaryOperatorKind k) -> uint8_t {
                        switch (k) {
                            case BO_Add: case BO_AddAssign: return SSA_Add;
                            case BO_Sub: case BO_SubAssign: return SSA_Sub;
                            case BO_Mul: case BO_MulAssign: return SSA_Mul;
                            case BO_Div: case BO_DivAssign: return SSA_Div;
                            case BO_Rem: case BO_RemAssign: return SSA_Rem;
                            case BO_And: case BO_AndAssign: return SSA_BitAnd;
                            case BO_Or:  case BO_OrAssign:  return SSA_BitOr;
                            case BO_Xor: case BO_XorAssign: return SSA_BitXor;
                            case BO_Shl: case BO_ShlAssign: return SSA_Shl;
                            case BO_Shr: case BO_ShrAssign: return SSA_Shr;
                            case BO_LT: return SSA_CmpLt;
                            case BO_LE: return SSA_CmpLe;
                            case BO_GT: return SSA_CmpGt;
                            case BO_GE: return SSA_CmpGe;
                            case BO_EQ: return SSA_CmpEq;
                            case BO_NE: return SSA_CmpNe;
                            case BO_LAnd: return SSA_LogAnd;
                            case BO_LOr:  return SSA_LogOr;
                            default: return SSA_Nop;
                        }
                    };
                    uint8_t op = map_binop(bk);
                    uint32_t lv = lower_expr(bo->getLHS(), depth + 1);
                    bool prev_sup = suppress_verdicts;
                    if ((bk == BO_LOr || bk == BO_LAnd) && bo->getRHS() &&
                        cfg_split_subexprs.count(bo->getRHS()->IgnoreParenImpCasts())) {
                        suppress_verdicts = true;
                    }
                    uint32_t rv = lower_expr(bo->getRHS(), depth + 1);
                    suppress_verdicts = prev_sup;
                    if (op != SSA_Nop) {
                        uint32_t dst = next_val++;
                        emit(op, dst, lv, rv, SYM_NONE, SYM_NONE, NO_INT_VAL, cpg_nid, fl);
                        if (bo->isCompoundAssignmentOp()) {
                            emit_store_lvalue(bo->getLHS(), dst, cpg_nid, depth + 1);
                        }
                        val_cache[E] = dst;
                        return dst;
                    }
                    return SYM_NONE;
                }
                if (const auto* co = dyn_cast<ConditionalOperator>(E)) {
                    bool true_split = co->getTrueExpr() && cfg_split_subexprs.count(co->getTrueExpr()->IgnoreParenImpCasts());
                    bool false_split = co->getFalseExpr() && cfg_split_subexprs.count(co->getFalseExpr()->IgnoreParenImpCasts());
                    if (co->getType()->isVoidType() && (true_split || false_split)) {
                        // Both branches were already lowered in their own CFG blocks (e.g. assert() -> cond ? (void)0 : __assert_fail(...)).
                        // Re-evaluating them in the merge block would spuriously execute the untaken branch (including noreturn calls).
                        return SYM_NONE;
                    }
                    uint32_t cv = lower_expr(co->getCond(), depth + 1);
                    bool prev_sup = suppress_verdicts;
                    if (co->getTrueExpr() && cfg_split_subexprs.count(co->getTrueExpr()->IgnoreParenImpCasts())) {
                        suppress_verdicts = true;
                    }
                    uint32_t tv = lower_expr(co->getTrueExpr(), depth + 1);
                    suppress_verdicts = prev_sup;
                    if (co->getFalseExpr() && cfg_split_subexprs.count(co->getFalseExpr()->IgnoreParenImpCasts())) {
                        suppress_verdicts = true;
                    }
                    uint32_t fv = lower_expr(co->getFalseExpr(), depth + 1);
                    suppress_verdicts = prev_sup;
                    uint32_t dst = next_val++;
                    emit(SSA_Select, dst, tv, fv, cv, SYM_NONE, NO_INT_VAL, cpg_nid, fl);
                    val_cache[E] = dst;
                    return dst;
                }
                if (const auto* de = dyn_cast<CXXDeleteExpr>(E)) {
                    uint32_t av = lower_expr(de->getArgument(), depth + 1);
                    uint32_t dst = next_val++;
                    emit(SSA_CallArg, SYM_NONE, dst, av, SYM_NONE, SYM_NONE, 0, cpg_nid, SSAF_None);
                    emit(SSA_Call, dst, SYM_NONE, SYM_NONE, S.intern("operator delete"), SYM_NONE, 1, cpg_nid, fl);
                    val_cache[E] = dst;
                    return dst;
                }
                if (const auto* call = dyn_cast<CallExpr>(E)) {
                    std::string cname;
                    uint8_t cfl = fl;
                    if (const FunctionDecl* callee = call->getDirectCallee()) {
                        cname = callee->getNameAsString();
                        if (callee->isNoReturn()) {
                            if (suppress_verdicts) {
                                // A noreturn call in a CFG-split branch could not have been taken on paths reaching the merge block.
                                return SYM_NONE;
                            }
                            cfl |= SSAF_IsNoreturn;
                        }
                    } else if (call->getCallee()) {
                        cname = extract_expr_symbol(call->getCallee());
                    }
                    if (cname == "__builtin_expect" && call->getNumArgs() >= 1) {
                        uint32_t av = lower_expr(call->getArg(0), depth + 1);
                        val_cache[E] = av;
                        return av;
                    }
                    // Semantically inline pure 2-arg ternary min/max helpers (e.g., header static inline
                    // `return a < b ? a : b;` / `std::min` / `std::max`) as SSA_Cmp* + SSA_Select so V2 AI
                    // preserves exact bounds/non-zero intervals across call sites.
                    if (const FunctionDecl* callee = call->getDirectCallee()) {
                        const FunctionDecl* def = callee->getDefinition();
                        if (def && def->hasBody() && def->getNumParams() == 2 && call->getNumArgs() == 2) {
                            const CompoundStmt* cbody = dyn_cast<CompoundStmt>(def->getBody());
                            const ReturnStmt* ret_s = nullptr;
                            if (cbody && cbody->size() == 1) {
                                ret_s = dyn_cast<ReturnStmt>(*cbody->body_begin());
                            }
                            if (ret_s && ret_s->getRetValue()) {
                                const Expr* rv = ret_s->getRetValue()->IgnoreParenImpCasts();
                                if (const auto* co = dyn_cast<ConditionalOperator>(rv)) {
                                    const auto* bo = dyn_cast<BinaryOperator>(co->getCond()->IgnoreParenImpCasts());
                                    if (bo && (bo->getOpcode() == BO_LT || bo->getOpcode() == BO_LE
                                            || bo->getOpcode() == BO_GT || bo->getOpcode() == BO_GE)) {
                                        const ParmVarDecl* p0 = def->getParamDecl(0);
                                        const ParmVarDecl* p1 = def->getParamDecl(1);
                                        auto match_param = [&](const Expr* ex) -> int {
                                            if (!ex) return -1;
                                            const auto* dre = dyn_cast<DeclRefExpr>(ex->IgnoreParenImpCasts());
                                            if (!dre) return -1;
                                            if (dre->getDecl() == p0) return 0;
                                            if (dre->getDecl() == p1) return 1;
                                            return -1;
                                        };
                                        int il = match_param(bo->getLHS());
                                        int ir = match_param(bo->getRHS());
                                        int it = match_param(co->getTrueExpr());
                                        int if_ = match_param(co->getFalseExpr());
                                        if (il >= 0 && ir >= 0 && il != ir && it >= 0 && if_ >= 0 && it != if_) {
                                            uint32_t a0 = lower_expr(call->getArg(0), depth + 1);
                                            uint32_t a1 = lower_expr(call->getArg(1), depth + 1);
                                            uint32_t args2[2] = {a0, a1};
                                            SsaOp cop = SSA_CmpLt;
                                            switch (bo->getOpcode()) {
                                                case BO_LT: cop = SSA_CmpLt; break;
                                                case BO_LE: cop = SSA_CmpLe; break;
                                                case BO_GT: cop = SSA_CmpGt; break;
                                                case BO_GE: cop = SSA_CmpGe; break;
                                                default: break;
                                            }
                                            uint8_t cmp_fl = SSAF_None;
                                            if (p0->getType()->isUnsignedIntegerType() || p1->getType()->isUnsignedIntegerType()) {
                                                cmp_fl |= SSAF_IsUnsigned;
                                            }
                                            uint32_t cv = next_val++;
                                            emit(cop, cv, args2[il], args2[ir], SYM_NONE, SYM_NONE, NO_INT_VAL, cpg_nid, cmp_fl);
                                            uint32_t dst = next_val++;
                                            emit(SSA_Select, dst, args2[it], args2[if_], cv, SYM_NONE, NO_INT_VAL, cpg_nid, fl);
                                            val_cache[E] = dst;
                                            return dst;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if (is_nullable_alloc_name(cname)) cfl |= SSAF_IsNullableAlloc;
                    if (is_nonnull_alloc_name(cname)) cfl |= SSAF_IsNonnullAlloc;
                    uint32_t dst = next_val++;
                    uint32_t nargs = call->getNumArgs();
                    uint32_t arg0_val = SYM_NONE;
                    for (unsigned ai = 0; ai < nargs; ++ai) {
                        const Expr* arg = call->getArg(ai);
                        uint32_t av = lower_expr(arg, depth + 1);
                        if (ai == 0) arg0_val = av;
                        uint32_t out_var_sym = SYM_NONE;
                        if (arg) {
                            const Expr* a_un = arg->IgnoreParenImpCasts();
                            if (const auto* uo = dyn_cast<UnaryOperator>(a_un)) {
                                if (uo->getOpcode() == UO_AddrOf) {
                                    const Expr* inner = uo->getSubExpr()->IgnoreParens();
                                    if (const auto* dre = dyn_cast<DeclRefExpr>(inner)) {
                                        if (dre->getDecl()) {
                                            out_var_sym = S.intern(decl_unique_name(dre->getDecl()));
                                        }
                                    }
                                }
                            } else if (const auto* dre = dyn_cast<DeclRefExpr>(a_un)) {
                                if (const FunctionDecl* callee = call->getDirectCallee()) {
                                    if (ai < callee->getNumParams()) {
                                        QualType pt = callee->getParamDecl(ai)->getType();
                                        if (pt->isLValueReferenceType() && !pt.getNonReferenceType().isConstQualified()) {
                                            if (dre->getDecl()) {
                                                out_var_sym = S.intern(decl_unique_name(dre->getDecl()));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        emit(SSA_CallArg, SYM_NONE, dst, av, out_var_sym, SYM_NONE,
                             static_cast<int64_t>(ai), cpg_nid, SSAF_None);
                    }
                    uint32_t recv_sym = SYM_NONE;
                    if (const auto* mce = dyn_cast<CXXMemberCallExpr>(call)) {
                        const Expr* obj_arg = mce->getImplicitObjectArgument();
                        std::string rname = extract_expr_symbol(obj_arg);
                        if (!rname.empty()) {
                            recv_sym = S.intern(rname);
                        } else if (obj_arg && !isa<CXXThisExpr>(obj_arg->IgnoreParenImpCasts())) {
                            recv_sym = S.intern("<external_obj>");
                        }
                    } else if (const auto* oce = dyn_cast<CXXOperatorCallExpr>(call)) {
                        if (oce->getNumArgs() >= 1 && isa_and_nonnull<CXXMethodDecl>(oce->getDirectCallee())) {
                            const Expr* obj_arg = oce->getArg(0);
                            std::string rname = extract_expr_symbol(obj_arg);
                            if (!rname.empty() && rname != "this") {
                                recv_sym = S.intern(rname);
                            } else if (obj_arg && !isa<CXXThisExpr>(obj_arg->IgnoreParenImpCasts())) {
                                recv_sym = S.intern("<external_obj>");
                            }
                        }
                    }
                    emit(SSA_Call, dst, SYM_NONE, SYM_NONE, S.intern(cname), recv_sym,
                         static_cast<int64_t>(nargs), cpg_nid, cfl);
                    if (is_assume_name(cname) && arg0_val != SYM_NONE) {
                        emit(SSA_Assume, SYM_NONE, arg0_val, SYM_NONE, SYM_NONE, SYM_NONE,
                             1, cpg_nid, SSAF_None);
                    }
                    val_cache[E] = dst;
                    return dst;
                }
                // Fallback: compile-time constant expression evaluation
                if (!E->isValueDependent() && E->getType()->isIntegerType()) {
                    Expr::EvalResult er;
                    if (can_eval_as_int(E) && E->EvaluateAsInt(er, Ctx)) {
                        int64_t cv = safeSExt64(er.Val.getInt());
                        uint32_t dst = next_val++;
                        emit(SSA_ConstInt, dst, SYM_NONE, SYM_NONE, SYM_NONE, SYM_NONE,
                             cv, cpg_nid, fl | SSAF_HasConstVal);
                        val_cache[E] = dst;
                        return dst;
                    }
                }
                return SYM_NONE;
            };

            // Recognize defensive unreachable `default: assert(0);` / `*_assert(0)` even when NDEBUG expands assert to ((void)0)
            if (const Stmt* lbl = b->getLabel()) {
                if (isa<DefaultStmt>(lbl)) {
                    SourceLocation sloc = SM.getExpansionLoc(lbl->getBeginLoc());
                    if (sloc.isValid() && !SM.isInSystemHeader(sloc)) {
                        bool inv = false;
                        const char* ptr = SM.getCharacterData(sloc, &inv);
                        if (!inv && ptr) {
                            std::string snippet(ptr, strnlen(ptr, 128));
                            if (snippet.find("assert(0)") != std::string::npos ||
                                snippet.find("assert(false)") != std::string::npos ||
                                snippet.find("ASSERT(0)") != std::string::npos ||
                                snippet.find("UNREACHABLE") != std::string::npos ||
                                snippet.find("unreachable") != std::string::npos) {
                                uint32_t zv = next_val++;
                                emit(SSA_ConstInt, zv, SYM_NONE, SYM_NONE, SYM_NONE, SYM_NONE,
                                     0, SYM_NONE, SSAF_HasConstVal);
                                emit(SSA_Assume, SYM_NONE, zv, SYM_NONE, SYM_NONE, SYM_NONE,
                                     0, SYM_NONE, SSAF_None);
                            }
                        }
                    }
                }
            }

            // Lower all CFGElements in block order
            if (b != entry && b != exit_blk) {
                for (const CFGElement& elem : *b) {
                    if (auto cs = elem.getAs<CFGStmt>()) {
                        const Stmt* st = cs->getStmt();
                        if (!st) continue;
                        if (const auto* ds = dyn_cast<DeclStmt>(st)) {
                            for (const Decl* d : ds->decls()) {
                                if (const auto* vd = dyn_cast<VarDecl>(d)) {
                                    std::string vname = decl_unique_name(vd);
                                    if (vname.empty()) continue;
                                    uint32_t vsym = S.intern(vname);
                                    uint8_t vfl = type_flags(vd->getType());
                                    if (vd->getType()->isArrayType()) {
                                        int64_t arr_len = 0;
                                        if (const auto* cat = dyn_cast<ConstantArrayType>(vd->getType().getCanonicalType().getTypePtr())) {
                                            uint64_t sz = safeZExt64(cat->getSize());
                                            if (sz > 0 && sz <= (1ULL << 30)) arr_len = (int64_t)sz;
                                        }
                                        uint32_t av = next_val++;
                                        emit(SSA_Alloca, av, SYM_NONE, SYM_NONE, vsym, SYM_NONE,
                                             arr_len, lookup_cpg(st), vfl | SSAF_IsPointer);
                                        emit(SSA_Store, SYM_NONE, SYM_NONE, av, vsym, SYM_NONE,
                                             NO_INT_VAL, lookup_cpg(st), vfl | SSAF_IsPointer);
                                    } else if (const Expr* init = vd->getInit()) {
                                        const Expr* init_unw = init->IgnoreParenImpCasts();
                                        if (const auto* ewc_i = dyn_cast<ExprWithCleanups>(init_unw)) {
                                            init_unw = ewc_i->getSubExpr()->IgnoreParenImpCasts();
                                        }
                                        if (const auto* ile = dyn_cast<InitListExpr>(init_unw)) {
                                            if (const auto* rt = vd->getType().getCanonicalType()->getAs<RecordType>()) {
                                                const RecordDecl* rd = rt->getDecl();
                                                if (rd && rd->isCompleteDefinition()) {
                                                    std::string rname = rd->getNameAsString();
                                                    uint32_t bv = next_val++;
                                                    emit(SSA_Load, bv, SYM_NONE, SYM_NONE, vsym, SYM_NONE,
                                                         NO_INT_VAL, lookup_cpg(st), vfl);
                                                    unsigned fi = 0;
                                                    for (const FieldDecl* fdecl : rd->fields()) {
                                                        std::string fname = fdecl->getNameAsString();
                                                        if (!fname.empty()) {
                                                            std::string fkey = rname.empty() ? fname : (rname + "::" + fname);
                                                            uint32_t fsym = S.intern(fkey);
                                                            uint8_t ffl = type_flags(fdecl->getType());
                                                            uint32_t fv = SYM_NONE;
                                                            if (fi < ile->getNumInits() && ile->getInit(fi)) {
                                                                const Expr* fe = ile->getInit(fi);
                                                                if (isa<ImplicitValueInitExpr>(fe->IgnoreParenImpCasts())) {
                                                                    fv = next_val++;
                                                                    emit(SSA_ConstInt, fv, SYM_NONE, SYM_NONE, SYM_NONE, SYM_NONE,
                                                                         0, lookup_cpg(st), ffl | SSAF_HasConstVal);
                                                                } else {
                                                                    fv = lower_expr(fe, 0);
                                                                }
                                                            } else {
                                                                fv = next_val++;
                                                                emit(SSA_ConstInt, fv, SYM_NONE, SYM_NONE, SYM_NONE, SYM_NONE,
                                                                     0, lookup_cpg(st), ffl | SSAF_HasConstVal);
                                                            }
                                                            if (fv != SYM_NONE) {
                                                                emit(SSA_FieldStore, SYM_NONE, bv, fv, fsym, SYM_NONE,
                                                                     0, lookup_cpg(st), ffl);
                                                            }
                                                        }
                                                        ++fi;
                                                    }
                                                }
                                            }
                                        } else {
                                            uint32_t iv = lower_expr(init, 0);
                                            if (iv != SYM_NONE) {
                                                emit(SSA_Store, SYM_NONE, SYM_NONE, iv, vsym, SYM_NONE,
                                                     NO_INT_VAL, lookup_cpg(st), vfl);
                                            }
                                        }
                                    }
                                }
                            }
                        } else if (const auto* rs = dyn_cast<ReturnStmt>(st)) {
                            uint32_t rv = SYM_NONE;
                            if (const Expr* re = rs->getRetValue()) {
                                rv = lower_expr(re, 0);
                            }
                            emit(SSA_Return, SYM_NONE, rv, SYM_NONE, SYM_NONE, SYM_NONE,
                                 NO_INT_VAL, lookup_cpg(rs), SSAF_None);
                        } else if (const auto* ex = dyn_cast<Expr>(st)) {
                            (void)lower_expr(ex, 0);
                        }
                    }
                }
            }

            // Terminator + outgoing CFG edges
            const Stmt* term = b->getTerminatorStmt();
            bool is_two_way_branch = false;
            bool is_switch = false;
            if (term) {
                const Expr* cond = nullptr;
                if (const auto* ifs = dyn_cast<IfStmt>(term)) { cond = ifs->getCond(); is_two_way_branch = true; }
                else if (const auto* ws = dyn_cast<WhileStmt>(term)) { cond = ws->getCond(); is_two_way_branch = true; }
                else if (const auto* fs = dyn_cast<ForStmt>(term)) { cond = fs->getCond(); is_two_way_branch = true; }
                else if (const auto* ds = dyn_cast<DoStmt>(term)) { cond = ds->getCond(); is_two_way_branch = true; }
                else if (const auto* co = dyn_cast<ConditionalOperator>(term)) { cond = co->getCond(); is_two_way_branch = true; }
                else if (const auto* bo = dyn_cast<BinaryOperator>(term)) {
                    if (bo->getOpcode() == BO_LAnd || bo->getOpcode() == BO_LOr) {
                        cond = bo->getLHS();
                        is_two_way_branch = true;
                    }
                } else if (const auto* sw = dyn_cast<SwitchStmt>(term)) {
                    cond = sw->getCond();
                    is_switch = true;
                }
                if (cond) {
                    uint32_t cv = lower_expr(cond, 0);
                    if (is_switch) {
                        emit(SSA_Switch, SYM_NONE, cv, SYM_NONE, SYM_NONE, SYM_NONE,
                             NO_INT_VAL, lookup_cpg(term), SSAF_None);
                    } else if (is_two_way_branch) {
                        emit(SSA_Branch, SYM_NONE, cv, SYM_NONE, SYM_NONE, SYM_NONE,
                             NO_INT_VAL, lookup_cpg(term), SSAF_None);
                    }
                }
            }

            uint32_t inst_count = static_cast<uint32_t>(S.ssa_insts.size()) - inst_start;
            SsaBlockMeta bm{};
            bm.enclosing_fn = fn_nid;
            bm.block_id = bid;
            bm.inst_start = inst_start;
            bm.inst_count = inst_count;
            bm.is_entry = (b == entry) ? 1 : 0;
            bm.is_exit = (b == exit_blk) ? 1 : 0;
            S.ssa_blocks.push_back(bm);

            size_t succ_idx = 0;
            for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                const CFGBlock* sb = succ.getReachableBlock();
                if (sb && reachable.count(sb)) {
                    SsaEdgeMeta em{};
                    em.case_val = NO_INT_VAL;
                    em.enclosing_fn = fn_nid;
                    em.src_block = bid;
                    em.dst_block = sb->getBlockID();
                    if (is_two_way_branch) {
                        em.edge_kind = (succ_idx == 0) ? 1 : 2;
                    } else if (is_switch) {
                        if (const Stmt* lbl = sb->getLabel()) {
                            if (const auto* cs = dyn_cast<CaseStmt>(lbl)) {
                                em.edge_kind = 3;
                                Expr::EvalResult er;
                                if (can_eval_as_int(cs->getLHS()) &&
                                    cs->getLHS()->EvaluateAsInt(er, Ctx)) {
                                    em.case_val = safeSExt64(er.Val.getInt());
                                }
                            } else if (isa<DefaultStmt>(lbl)) {
                                em.edge_kind = 4;
                            }
                        }
                    } else {
                        em.edge_kind = 0;
                    }
                    S.ssa_edges.push_back(em);
                }
                ++succ_idx;
            }
        }
    }

    void build_clang_cfg(const FunctionDecl* fd, uint32_t fn_nid, size_t cfg_edge_start) {
        if (!fd || !fd->hasBody() || fd->isInvalidDecl() || fd->isDependentContext()) return;
        const Stmt* body = fd->getBody();
        if (!body) return;
        bool has_err = Ctx.getDiagnostics().hasErrorOccurred();
        if (Ctx.getDiagnostics().hasFatalErrorOccurred()) return;
        CFG::BuildOptions bo;
        bo.AddImplicitDtors = !has_err;
        bo.AddTemporaryDtors = false;
        bo.PruneTriviallyFalseEdges = true;
        bo.AddInitializers = !has_err;

        std::unique_ptr<CFG> cfg = CFG::buildCFG(fd, fd->getBody(), &Ctx, bo);
        if (!cfg) return;

        const CFGBlock* entry = &cfg->getEntry();
        const CFGBlock* exit_blk = &cfg->getExit();
        if (!entry) return;

        // 1. BFS from entry to collect reachable blocks (true Clang dead-code pruning).
        std::unordered_set<const CFGBlock*> reachable;
        std::vector<const CFGBlock*> order;
        std::queue<const CFGBlock*> q;
        reachable.insert(entry);
        q.push(entry);
        while (!q.empty()) {
            const CFGBlock* b = q.front();
            q.pop();
            order.push_back(b);
            for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                const CFGBlock* sb = succ.getReachableBlock();
                if (sb && reachable.insert(sb).second) {
                    q.push(sb);
                }
            }
        }

        auto lookup_stmt = [&](const Stmt* st) -> uint32_t {
            if (!st) return SYM_NONE;
            auto it = stmt_to_nid.find(st);
            if (it != stmt_to_nid.end()) return it->second;
            if (const auto* ewc = dyn_cast<ExprWithCleanups>(st)) {
                auto itc = stmt_to_nid.find(ewc->getSubExpr());
                if (itc != stmt_to_nid.end()) return itc->second;
                st = ewc->getSubExpr();
            }
            if (const auto* ex = dyn_cast<Expr>(st)) {
                auto it2 = stmt_to_nid.find(ex->IgnoreParens());
                if (it2 != stmt_to_nid.end()) return it2->second;
                auto it3 = stmt_to_nid.find(ex->IgnoreParenImpCasts());
                if (it3 != stmt_to_nid.end()) return it3->second;
            }
            return SYM_NONE;
        };

        // 2. Map each reachable CFGBlock to its ordered CPG node IDs, with the calls each statement
        //    makes without writing them, and the implicit destructor calls at scope and destructor ends.
        auto push_stmt = [&](std::vector<uint32_t>& nids, const Stmt* st) {
            uint32_t nid = lookup_stmt(st);
            if (nid != SYM_NONE && (nids.empty() || nids.back() != nid)) nids.push_back(nid);
            if (const auto* ewc = dyn_cast_or_null<ExprWithCleanups>(st)) st = ewc->getSubExpr();
            if (!st) return;
            auto extra = stmt_extra_nids.find(st);
            if (extra != stmt_extra_nids.end()) {
                for (uint32_t x : extra->second) {
                    if (std::find(nids.begin(), nids.end(), x) == nids.end()) nids.push_back(x);
                }
            }
        };
        const Span body_end = get_span(SourceRange(body->getEndLoc(), body->getEndLoc()));
        std::unordered_map<const CFGBlock*, std::vector<uint32_t>> blk_nids;
        std::vector<std::pair<uint32_t, uint32_t>> new_edges;
        std::unordered_set<uint64_t> seen_edges;
        auto push_edge = [&](uint32_t u, uint32_t v) {
            if (u == SYM_NONE || v == SYM_NONE || u == v) return;
            uint64_t k = (uint64_t(u) << 32) | uint64_t(v);
            if (seen_edges.insert(k).second) {
                new_edges.emplace_back(u, v);
            }
        };

        for (const CFGBlock* b : order) {
            if (b == entry || b == exit_blk) continue;
            auto& nids = blk_nids[b];
            if (const Stmt* lbl = b->getLabel()) {
                uint32_t lnid = lookup_stmt(lbl);
                if (lnid != SYM_NONE) nids.push_back(lnid);
            }
            for (const CFGElement& elem : *b) {
                if (auto cs = elem.getAs<CFGStmt>()) {
                    push_stmt(nids, cs->getStmt());
                } else if (auto init = elem.getAs<CFGInitializer>()) {
                    push_stmt(nids, init->getInitializer()->getInit());
                } else if (auto local = elem.getAs<CFGAutomaticObjDtor>()) {
                    // A local object is destroyed where its scope ends.
                    const Stmt* trigger = local->getTriggerStmt();
                    const Span at = trigger ? get_span(SourceRange(trigger->getEndLoc(), trigger->getEndLoc()))
                                            : get_span(local->getVarDecl()->getSourceRange());
                    QualType type = local->getVarDecl()->getType();
                    // Binding a derived temporary to a base reference extends the
                    // lifetime of the complete object, not just its base.
                    if (type->isReferenceType()) {
                        const Expr* init = local->getVarDecl()->getInit();
                        if (const auto* clean = dyn_cast_or_null<ExprWithCleanups>(init)) init = clean->getSubExpr();
                        // IgnoreParenImpCasts also unwraps materialization.
                        while (init) {
                            init = init->IgnoreParens();
                            const auto* cast = dyn_cast<ImplicitCastExpr>(init);
                            if (!cast) break;
                            init = cast->getSubExpr();
                        }
                        if (const auto* tmp = dyn_cast_or_null<MaterializeTemporaryExpr>(init))
                            type = tmp->getType();
                    }
                    dtor_effects(type, fn_nid, at, nids);
                } else if (auto member = elem.getAs<CFGMemberDtor>()) {
                    const auto type = member->getFieldDecl()->getType();
                    if (!type->isReferenceType()) dtor_effects(type, fn_nid, body_end, nids);
                } else if (auto base = elem.getAs<CFGBaseDtor>()) {
                    dtor_effects(base->getBaseSpecifier()->getType(), fn_nid, body_end, nids, 0, false);
                }
            }
            if (const Stmt* term = b->getTerminatorStmt()) {
                uint32_t tnid = lookup_stmt(term);
                if (tnid != SYM_NONE && (nids.empty() || nids.back() != tnid)) {
                    nids.push_back(tnid);
                }
            }
            for (size_t i = 1; i < nids.size(); ++i) {
                push_edge(nids[i - 1], nids[i]);
            }
        }

        // 3. Connect block exits to reachable non-empty successor block entries.
        auto find_next_entries = [&](const CFGBlock* start_blk, std::vector<uint32_t>& out_entries) {
            std::unordered_set<const CFGBlock*> vis;
            std::queue<const CFGBlock*> bq;
            for (const CFGBlock::AdjacentBlock& succ : start_blk->succs()) {
                const CFGBlock* sb = succ.getReachableBlock();
                if (sb && sb != exit_blk && reachable.count(sb) && vis.insert(sb).second) {
                    bq.push(sb);
                }
            }
            while (!bq.empty()) {
                const CFGBlock* cur = bq.front();
                bq.pop();
                auto it = blk_nids.find(cur);
                if (it != blk_nids.end() && !it->second.empty()) {
                    out_entries.push_back(it->second.front());
                } else {
                    for (const CFGBlock::AdjacentBlock& succ : cur->succs()) {
                        const CFGBlock* sb = succ.getReachableBlock();
                        if (sb && sb != exit_blk && reachable.count(sb) && vis.insert(sb).second) {
                            bq.push(sb);
                        }
                    }
                }
            }
        };

        std::vector<uint32_t> targets;
        for (const CFGBlock* b : order) {
            if (b == exit_blk) continue;
            uint32_t src_nid = SYM_NONE;
            if (b == entry) {
                src_nid = fn_nid;
            } else {
                auto it = blk_nids.find(b);
                if (it != blk_nids.end() && !it->second.empty()) {
                    src_nid = it->second.back();
                }
            }
            if (src_nid == SYM_NONE) continue;
            targets.clear();
            find_next_entries(b, targets);
            for (uint32_t dst_nid : targets) {
                push_edge(src_nid, dst_nid);
            }
            if (const auto* sw_term = dyn_cast_or_null<SwitchStmt>(b->getTerminatorStmt())) {
                std::string sw_var = extract_expr_symbol(sw_term->getCond());
                if (!sw_var.empty()) {
                    uint32_t sw_sym = S.intern(sw_var);
                    std::vector<int64_t> all_case_vals;
                    for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                        const CFGBlock* sb = succ.getReachableBlock();
                        if (!sb || sb == exit_blk || !reachable.count(sb)) continue;
                        if (const auto* cs = dyn_cast_or_null<CaseStmt>(sb->getLabel())) {
                            int64_t cv = eval_const_int(cs->getLHS(), Ctx);
                            if (cv != NO_INT_VAL && !cs->getRHS()) {
                                all_case_vals.push_back(cv);
                            }
                        }
                    }
                    auto find_first_entry = [&](const CFGBlock* start_sb) -> uint32_t {
                        std::unordered_set<const CFGBlock*> vis;
                        std::queue<const CFGBlock*> bq;
                        if (start_sb && start_sb != exit_blk && reachable.count(start_sb)) {
                            vis.insert(start_sb);
                            bq.push(start_sb);
                        }
                        while (!bq.empty()) {
                            const CFGBlock* cur = bq.front();
                            bq.pop();
                            auto it = blk_nids.find(cur);
                            if (it != blk_nids.end() && !it->second.empty()) {
                                return it->second.front();
                            }
                            for (const CFGBlock::AdjacentBlock& s2 : cur->succs()) {
                                const CFGBlock* nb = s2.getReachableBlock();
                                if (nb && nb != exit_blk && reachable.count(nb) && vis.insert(nb).second) {
                                    bq.push(nb);
                                }
                            }
                        }
                        return SYM_NONE;
                    };
                    for (const CFGBlock::AdjacentBlock& succ : b->succs()) {
                        const CFGBlock* sb = succ.getReachableBlock();
                        if (!sb || sb == exit_blk || !reachable.count(sb)) continue;
                        uint32_t dst_nid = find_first_entry(sb);
                        if (dst_nid == SYM_NONE || dst_nid == src_nid) continue;
                        if (const auto* cs = dyn_cast_or_null<CaseStmt>(sb->getLabel())) {
                            int64_t cv = eval_const_int(cs->getLHS(), Ctx);
                            if (cv != NO_INT_VAL && !cs->getRHS()) {
                                PathCondMeta pm{};
                                pm.const_val = cv;
                                pm.branch_node = src_nid;
                                pm.target_node = dst_nid;
                                pm.enclosing_fn = fn_nid;
                                pm.lhs_sym = sw_sym;
                                pm.rhs_sym = SYM_NONE;
                                pm.op = 4; // ==
                                pm.is_true_branch = 1;
                                S.path_conds.push_back(pm);
                            }
                        } else if (isa_and_nonnull<DefaultStmt>(sb->getLabel()) || !sb->getLabel()) {
                            size_t cap = std::min<size_t>(all_case_vals.size(), 32);
                            for (size_t ci = 0; ci < cap; ++ci) {
                                PathCondMeta pm{};
                                pm.const_val = all_case_vals[ci];
                                pm.branch_node = src_nid;
                                pm.target_node = dst_nid;
                                pm.enclosing_fn = fn_nid;
                                pm.lhs_sym = sw_sym;
                                pm.rhs_sym = SYM_NONE;
                                pm.op = 5; // !=
                                pm.is_true_branch = 1;
                                S.path_conds.push_back(pm);
                            }
                        }
                    }
                }
            }
        }

        if (!new_edges.empty()) {
            S.edges_cfg.resize(cfg_edge_start);
            S.edges_cfg.insert(S.edges_cfg.end(), new_edges.begin(), new_edges.end());
        }
        lower_clang_cfg_to_ssa(fd, fn_nid, *cfg, reachable, order);
    }

    /// Visits `St` and returns the list of non-terminating CFG exit nodes.
    std::vector<uint32_t> visit_stmt(
        const Stmt* St,
        uint32_t parent_ast,
        const std::vector<uint32_t>& prev_cfg,
        uint32_t cdg_ctrl
    ) {
        if (!St) return prev_cfg;
        // Attributes such as [[likely]] and #pragma clang loop wrap the
        // executable statement. They do not introduce a control-flow node.
        while (const auto* attr = dyn_cast<AttributedStmt>(St)) St = attr->getSubStmt();

        uint8_t flags = NF_NONE;
        if (St->getBeginLoc().isMacroID()) flags |= NF_IS_MACRO_EXPANDED;
        Span sp = get_span(St->getSourceRange());

        if (const auto* cs = dyn_cast<CompoundStmt>(St)) {
            uint32_t nid = S.add_node(NK_BlockStmt, flags, SYM_NONE, SYM_NONE, sp);
            stmt_to_nid[St] = nid;
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(prev_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);

            raii_scopes.emplace_back();
            std::vector<uint32_t> cur{nid};
            for (const Stmt* child : cs->body()) {
                cur = visit_stmt(child, nid, cur, cdg_ctrl);
            }
            if (!cur.empty() && !raii_scopes.back().empty()) {
                emit_raii_dtors_for_scope(raii_scopes.back(), cur.back());
            }
            raii_scopes.pop_back();
            return cur;
        }

        if (const auto* ifs = dyn_cast<IfStmt>(St)) {
            auto entry_cfg = prev_cfg;
            if (const Stmt* init = ifs->getInit())
                entry_cfg = visit_stmt(init, parent_ast, entry_cfg, cdg_ctrl);
            if (const Stmt* decl = ifs->getConditionVariableDeclStmt())
                entry_cfg = visit_stmt(decl, parent_ast, entry_cfg, cdg_ctrl);
            uint32_t nid = S.add_node(NK_IfStmt, flags, SYM_NONE, SYM_NONE, sp);
            stmt_to_nid[St] = nid;
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(entry_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);

            std::vector<std::string> then_null, else_null, then_bounds, else_bounds;
            collect_cond_guards(ifs->getCond(), nid, then_null, else_null, then_bounds, else_bounds);
            visit_expr(ifs->getCond(), nid, false);

            // Then branch with positive guards
            auto base_null = active_null_guards;
            auto base_bounds = active_bounds_guards;
            for (const auto& g : then_null) active_null_guards.insert(g);
            for (const auto& g : then_bounds) active_bounds_guards.insert(g);
            size_t cfg_before_then = S.edges_cfg.size();
            auto then_exits = visit_stmt(ifs->getThen(), nid, {nid}, nid);
            uint32_t then_entry = SYM_NONE;
            for (size_t ei = cfg_before_then; ei < S.edges_cfg.size(); ++ei) {
                if (S.edges_cfg[ei].first == nid) {
                    then_entry = S.edges_cfg[ei].second;
                    break;
                }
            }
            if (then_entry != SYM_NONE) {
                emit_path_conds(ifs->getCond(), nid, then_entry, true);
            } else if (!then_exits.empty()) {
                emit_path_conds(ifs->getCond(), nid, then_exits.front(), true);
            }
            bool then_exits_fn = stmt_definitely_exits(ifs->getThen()) || then_exits.empty();
            auto then_end_null = active_null_guards;
            auto then_end_bounds = active_bounds_guards;

            // Else branch with negative guards
            active_null_guards = base_null;
            active_bounds_guards = base_bounds;
            for (const auto& g : else_null) active_null_guards.insert(g);
            for (const auto& g : else_bounds) active_bounds_guards.insert(g);
            std::vector<uint32_t> else_exits;
            if (ifs->getElse()) {
                size_t cfg_before_else = S.edges_cfg.size();
                else_exits = visit_stmt(ifs->getElse(), nid, {nid}, nid);
                uint32_t else_entry = SYM_NONE;
                for (size_t ei = cfg_before_else; ei < S.edges_cfg.size(); ++ei) {
                    if (S.edges_cfg[ei].first == nid) {
                        else_entry = S.edges_cfg[ei].second;
                        break;
                    }
                }
                if (else_entry != SYM_NONE) {
                    emit_path_conds(ifs->getCond(), nid, else_entry, false);
                } else if (!else_exits.empty()) {
                    emit_path_conds(ifs->getCond(), nid, else_exits.front(), false);
                }
            } else {
                else_exits.push_back(nid);
                emit_path_conds(ifs->getCond(), nid, nid, false);
            }
            bool else_exits_fn = ifs->getElse() && (stmt_definitely_exits(ifs->getElse()) || else_exits.empty());

            auto else_end_null = active_null_guards;
            auto else_end_bounds = active_bounds_guards;
            // Forward dataflow lattice meet:
            // - If one branch definitely exited (`if (!p) return;`), adopt the surviving branch's end guards.
            // - If both branches survive (`if (!p) { p = alloc(); if (!p) return; }`), intersect `then_end ∩ else_end`!
            if (then_exits_fn && !else_exits_fn) {
                active_null_guards = std::move(else_end_null);
                active_bounds_guards = std::move(else_end_bounds);
            } else if (else_exits_fn && !then_exits_fn) {
                active_null_guards = std::move(then_end_null);
                active_bounds_guards = std::move(then_end_bounds);
            } else if (!then_exits_fn && !else_exits_fn) {
                active_null_guards = base_null;
                for (const auto& g : then_end_null) {
                    if (else_end_null.count(g)) active_null_guards.insert(g);
                }
                active_bounds_guards = base_bounds;
                for (const auto& g : then_end_bounds) {
                    if (else_end_bounds.count(g)) active_bounds_guards.insert(g);
                }
            } else {
                active_null_guards = base_null;
                active_bounds_guards = base_bounds;
            }

            std::vector<uint32_t> merged;
            if (!then_exits_fn) merged.insert(merged.end(), then_exits.begin(), then_exits.end());
            if (!else_exits_fn) merged.insert(merged.end(), else_exits.begin(), else_exits.end());
            return merged;
        }

        if (const auto* sw = dyn_cast<SwitchStmt>(St)) {
            auto entry_cfg = prev_cfg;
            if (const Stmt* init = sw->getInit())
                entry_cfg = visit_stmt(init, parent_ast, entry_cfg, cdg_ctrl);
            if (const Stmt* decl = sw->getConditionVariableDeclStmt())
                entry_cfg = visit_stmt(decl, parent_ast, entry_cfg, cdg_ctrl);
            uint32_t cond_sym = S.intern(extract_expr_symbol(sw->getCond()));
            uint32_t nid = S.add_node(NK_SwitchStmt, flags, cond_sym, SYM_NONE, sp);
            stmt_to_nid[St] = nid;
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(entry_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);
            visit_expr(sw->getCond(), nid, false);
            uint32_t saved_cond = current_switch_cond;
            auto saved_null = active_null_guards;
            auto saved_bounds = active_bounds_guards;
            current_switch_cond = cond_sym;
            auto exits = visit_stmt(sw->getBody(), nid, {nid}, nid);
            active_null_guards = std::move(saved_null);
            active_bounds_guards = std::move(saved_bounds);
            current_switch_cond = saved_cond;
            exits.push_back(nid);
            return exits;
        }

        if (const auto* cs = dyn_cast<CaseStmt>(St)) {
            int64_t val = eval_const_int(cs->getLHS(), Ctx);
            std::string sym_s = extract_expr_symbol(cs->getLHS());
            uint32_t csym = S.intern(sym_s);
            uint32_t nid = S.add_node(NK_CaseStmt, flags, csym, SYM_NONE, sp);
            stmt_to_nid[St] = nid;
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(prev_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);

            SwitchCaseMeta scm{val, nid, current_fn, current_switch_cond, csym};
            S.switch_cases.push_back(scm);
            return visit_stmt(cs->getSubStmt(), nid, {nid}, nid);
        }

        if (isa<ForStmt>(St) || isa<WhileStmt>(St) || isa<DoStmt>(St) || isa<CXXForRangeStmt>(St)) {
            uint32_t nid = S.add_node(NK_LoopStmt, flags, SYM_NONE, SYM_NONE, sp);
            stmt_to_nid[St] = nid;
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(prev_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);
            std::vector<uint32_t> body_exits;
            if (const auto* fs = dyn_cast<ForStmt>(St)) {
                if (fs->getInit()) visit_stmt(fs->getInit(), nid, {nid}, nid);
                auto saved_ln = active_null_guards;
                auto saved_lb = active_bounds_guards;
                if (const Stmt* decl = fs->getConditionVariableDeclStmt())
                    visit_stmt(decl, nid, {nid}, nid);
                if (fs->getCond()) {
                    std::vector<std::string> tn, en, tb, eb;
                    collect_cond_guards(fs->getCond(), nid, tn, en, tb, eb);
                    ++loop_depth; visit_expr(fs->getCond(), nid, false); --loop_depth;
                    for (const auto& g : tn) active_null_guards.insert(g);
                    for (const auto& g : tb) active_bounds_guards.insert(g);
                }
                ++loop_depth; body_exits = visit_stmt(fs->getBody(), nid, {nid}, nid); --loop_depth;
                if (fs->getInc()) visit_expr(fs->getInc(), nid, false);
                active_null_guards = std::move(saved_ln);
                active_bounds_guards = std::move(saved_lb);
            } else if (const auto* ws = dyn_cast<WhileStmt>(St)) {
                auto saved_ln = active_null_guards;
                auto saved_lb = active_bounds_guards;
                if (const Stmt* decl = ws->getConditionVariableDeclStmt())
                    visit_stmt(decl, nid, {nid}, nid);
                if (ws->getCond()) {
                    std::vector<std::string> tn, en, tb, eb;
                    collect_cond_guards(ws->getCond(), nid, tn, en, tb, eb);
                    ++loop_depth; visit_expr(ws->getCond(), nid, false); --loop_depth;
                    for (const auto& g : tn) active_null_guards.insert(g);
                    for (const auto& g : tb) active_bounds_guards.insert(g);
                }
                ++loop_depth; body_exits = visit_stmt(ws->getBody(), nid, {nid}, nid); --loop_depth;
                active_null_guards = std::move(saved_ln);
                active_bounds_guards = std::move(saved_lb);
            } else if (const auto* ds = dyn_cast<DoStmt>(St)) {
                bool is_single_pass = false;
                if (const Expr* dc = ds->getCond()) {
                    const Expr* udc = dc->IgnoreParenImpCasts();
                    if (const auto* bl = dyn_cast<CXXBoolLiteralExpr>(udc)) {
                        is_single_pass = !bl->getValue();
                    } else if (eval_const_int(udc, Ctx) == 0) {
                        is_single_pass = true;
                    }
                }
                if (is_single_pass) {
                    body_exits = visit_stmt(ds->getBody(), nid, {nid}, cdg_ctrl);
                    visit_expr(ds->getCond(), nid, false);
                    return body_exits;
                }
                ++loop_depth; body_exits = visit_stmt(ds->getBody(), nid, {nid}, nid); --loop_depth;
                ++loop_depth; visit_expr(ds->getCond(), nid, false); --loop_depth;
            } else if (const auto* rfs = dyn_cast<CXXForRangeStmt>(St)) {
                // The range is evaluated once. Avoid traversing the compiler's
                // synthetic __range, __begin and __end declarations as well.
                if (const Stmt* init = rfs->getInit()) visit_stmt(init, nid, {nid}, nid);
                if (const Expr* range = rfs->getRangeInit()) visit_expr(range, nid, false);
                ++loop_depth; body_exits = visit_stmt(rfs->getBody(), nid, {nid}, nid); --loop_depth;
            }
            for (uint32_t e : body_exits) {
                if (e != SYM_NONE) S.edges_cfg.emplace_back(e, nid);
            }
            return {nid};
        }

        if (const auto* ts = dyn_cast<CXXTryStmt>(St)) {
            uint32_t nid = S.add_node(NK_BlockStmt, flags, S.intern("try"), SYM_NONE, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(prev_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);

            std::vector<uint32_t> catch_nodes;
            for (unsigned ci = 0; ci < ts->getNumHandlers(); ++ci) {
                const CXXCatchStmt* ch = ts->getHandler(ci);
                uint32_t cnid = S.add_node(NK_BlockStmt, NF_NONE, S.intern("catch"), SYM_NONE, get_span(ch->getSourceRange()));
                S.edges_ast.emplace_back(nid, cnid);
                catch_nodes.push_back(cnid);
            }
            size_t prev_catch_sz = active_catch_targets.size();
            active_catch_targets.insert(active_catch_targets.end(), catch_nodes.begin(), catch_nodes.end());
            auto try_exits = visit_stmt(ts->getTryBlock(), nid, {nid}, cdg_ctrl);
            active_catch_targets.resize(prev_catch_sz);

            std::vector<uint32_t> merged = std::move(try_exits);
            for (unsigned ci = 0; ci < ts->getNumHandlers(); ++ci) {
                const CXXCatchStmt* ch = ts->getHandler(ci);
                uint32_t cnid = catch_nodes[ci];
                auto cexits = visit_stmt(ch->getHandlerBlock(), cnid, {cnid}, cdg_ctrl);
                merged.insert(merged.end(), cexits.begin(), cexits.end());
            }
            return merged;
        }

        if (const auto* rs = dyn_cast<ReturnStmt>(St)) {
            uint32_t nid = S.add_node(NK_ReturnStmt, flags, SYM_NONE, SYM_NONE, sp);
            stmt_to_nid[St] = nid;
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(prev_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);
            if (rs->getRetValue()) {
                uint32_t rv = visit_expr(rs->getRetValue(), nid, false);
                // Preserve direct integer returns only. Stripping casts here would
                // misclassify narrowing conversions such as byte(256).
                if (rv != SYM_NONE && S.node_kind[rv] == NK_Literal) {
                    if (const auto* lit = dyn_cast<IntegerLiteral>(rs->getRetValue()->IgnoreParens())) {
                        if (lit->getValue().getActiveBits() <= 64)
                            S.node_sym[rv] = S.intern(std::to_string(lit->getValue().getZExtValue()));
                    }
                }
                if (rv != SYM_NONE) S.edges_df.emplace_back(rv, nid);
            }
            for (auto sit = raii_scopes.rbegin(); sit != raii_scopes.rend(); ++sit) {
                emit_raii_dtors_for_scope(*sit, nid);
            }
            return {}; // Terminates CFG path!
        }

        if (const auto* te = dyn_cast<CXXThrowExpr>(St)) {
            uint32_t nid = S.add_node(NK_ReturnStmt, flags, S.intern("throw"), SYM_NONE, sp);
            stmt_to_nid[St] = nid;
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(prev_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);
            if (te->getSubExpr()) visit_expr(te->getSubExpr(), nid, false);
            for (auto sit = raii_scopes.rbegin(); sit != raii_scopes.rend(); ++sit) {
                emit_raii_dtors_for_scope(*sit, nid);
            }
            for (uint32_t cnid : active_catch_targets) {
                S.edges_cfg.emplace_back(nid, cnid);
            }
            return {}; // Terminates normal CFG fallthrough
        }
        if (isa<GotoStmt>(St) || isa<BreakStmt>(St) || isa<ContinueStmt>(St)) {
            return {};
        }

        if (const auto* ds = dyn_cast<DeclStmt>(St)) {
            std::vector<uint32_t> cur = prev_cfg;
            for (const Decl* d : ds->decls()) {
                uint32_t nid = visit_decl(d, parent_ast);
                if (nid != SYM_NONE) {
                    if (stmt_to_nid.find(St) == stmt_to_nid.end()) stmt_to_nid[St] = nid;
                    connect_cfg(cur, nid);
                    if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);
                    cur = {nid};
                }
            }
            return cur;
        }

        if (const auto* ex = dyn_cast<Expr>(St)) {
            uint32_t nid = visit_expr(ex, parent_ast, false);
            if (nid != SYM_NONE) {
                stmt_to_nid[St] = nid;
                stmt_to_nid[ex->IgnoreParens()] = nid;
                connect_cfg(prev_cfg, nid);
                if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);
                if (is_noreturn_call_expr(ex)) {
                    return {}; // Terminates CFG path on noreturn call (e.g. exit/abort)
                }
                return {nid};
            }
            return prev_cfg;
        }

        if (const auto* def = dyn_cast<DefaultStmt>(St)) {
            return visit_stmt(def->getSubStmt(), parent_ast, prev_cfg, cdg_ctrl);
        }
        if (const auto* asms = dyn_cast<AsmStmt>(St)) {
            uint32_t nid = S.add_node(NK_CallExpr, flags | NF_IS_INDIRECT, S.intern("__inline_asm__"), SYM_NONE, sp);
            if (current_fn != SYM_NONE && loop_depth > 0) {
                if (const auto* gasm = dyn_cast<GCCAsmStmt>(asms)) {
                    std::string atxt = gasm->generateAsmString(Ctx);
                    if (atxt.find("xchg") != std::string::npos || atxt.find("cmpxchg") != std::string::npos) {
                        GuardMeta hgm{1, nid, current_fn, SYM_NONE, S.intern("__asm_cas__"), 17, 0, {}};
                        S.guard_metas.push_back(hgm);
                    }
                }
            }
            stmt_to_nid[St] = nid;
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(prev_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);
            return {nid};
        }
        if (const auto* lbl = dyn_cast<LabelStmt>(St)) {
            return visit_stmt(lbl->getSubStmt(), parent_ast, prev_cfg, cdg_ctrl);
        }
        return prev_cfg;
    }

    // A pointer load preserves its binding. All other uses, including taking
    // its address, binding a reference or capturing by reference, invalidate
    // our proof. Index once on demand per function, not once per call site.
    const FunctionDecl* active_function = nullptr;
    // TU-local canonical pattern identity. Never infer linkage from an offset.
    std::unordered_map<const FunctionDecl*, uint32_t> template_groups;
    uint32_t active_origin = 0;

    uint32_t template_origin(const FunctionDecl* fn) {
        if (!Ctx.getLangOpts().CPlusPlus) return 0;
        const auto* pattern = fn->getTemplateInstantiationPattern();
        if (!pattern && !fn->isDependentContext()) return 0;
        const auto* key = (pattern ? pattern : fn)->getCanonicalDecl();
        auto entry = template_groups.try_emplace(key, template_groups.size() + 1);
        uint32_t group = entry.first->second;
        if (group >= (1u << 23)) return 0;
        return group | (pattern ? (1u << 23) : 0);
    }
    std::unordered_map<const FunctionDecl*, std::unordered_set<const VarDecl*>> unstable_pointers;

    bool stable_pointer(const VarDecl* var) {
        if (!active_function || var->getDeclContext() != active_function ||
            !var->hasLocalStorage() || var->getType().isVolatileQualified()) return false;
        auto entry = unstable_pointers.try_emplace(active_function);
        auto& unstable = entry.first->second;
        if (entry.second) {
            std::vector<const Stmt*> pending{active_function->getBody()};
            while (!pending.empty()) {
                const Stmt* st = pending.back();
                pending.pop_back();
                if (!st) continue;
                if (const auto* cast = dyn_cast<ImplicitCastExpr>(st)) {
                    if (cast->getCastKind() == CK_LValueToRValue &&
                        isa<DeclRefExpr>(cast->getSubExpr()->IgnoreParens())) continue;
                }
                if (const auto* ref = dyn_cast<DeclRefExpr>(st)) {
                    if (const auto* v = dyn_cast<VarDecl>(ref->getDecl()))
                        unstable.insert(v);
                }
                for (const auto* child : st->children()) pending.push_back(child);
            }
        }
        return !unstable.count(var);
    }

    // Keep pointer-to-member arguments separate by canonical specialization
    // and parameter index. Resolve after traversal to allow forward calls.
    using Slot = std::pair<const FunctionDecl*, unsigned>;
    std::map<Slot, std::set<const CXXMethodDecl*>> member_values;
    std::map<Slot, std::set<Slot>> member_forward;
    std::vector<std::pair<uint32_t, Slot>> member_uses;

    const ParmVarDecl* member_param(const Expr* e) {
        const auto* ref = dyn_cast<DeclRefExpr>(e->IgnoreParenImpCasts());
        const auto* p = ref ? dyn_cast<ParmVarDecl>(ref->getDecl()) : nullptr;
        if (!p || !p->getType()->isMemberFunctionPointerType() || !stable_pointer(p))
            return nullptr;
        return p;
    }

    void record_member_calls(const CallExpr* ce, const FunctionDecl* fn, uint32_t id) {
        if (!active_function || ce->isTypeDependent()) return;
        auto source = [&](const ParmVarDecl* p) -> Slot {
            return {active_function->getCanonicalDecl(), p->getFunctionScopeIndex()};
        };
        if (!fn) {
            const auto* op = dyn_cast<BinaryOperator>(ce->getCallee()->IgnoreParenImpCasts());
            if (op && (op->getOpcode() == BO_PtrMemD || op->getOpcode() == BO_PtrMemI))
                if (const auto* p = member_param(op->getRHS()))
                    member_uses.emplace_back(id, source(p));
            return;
        }
        if (isa<CXXOperatorCallExpr>(ce) || (isa<CXXMethodDecl>(fn) &&
            cast<CXXMethodDecl>(fn)->isVirtual())) return;
        for (unsigned i = 0; i < ce->getNumArgs() && i < fn->getNumParams(); ++i) {
            if (!fn->getParamDecl(i)->getType()->isMemberFunctionPointerType()) continue;
            const auto* arg = ce->getArg(i)->IgnoreParenImpCasts();
            const Slot dst{fn->getCanonicalDecl(), i};
            if (const auto* p = member_param(arg)) {
                member_forward[source(p)].insert(dst);
            } else if (const auto* addr = dyn_cast<UnaryOperator>(arg);
                       addr && addr->getOpcode() == UO_AddrOf) {
                const auto* ref = dyn_cast<DeclRefExpr>(addr->getSubExpr()->IgnoreParens());
                if (const auto* m = ref ? dyn_cast<CXXMethodDecl>(ref->getDecl()) : nullptr)
                    member_values[dst].insert(m->getCanonicalDecl());
            }
        }
    }

    void finish_member_calls() {
        std::queue<Slot> pending;
        for (const auto& entry : member_values) pending.push(entry.first);
        while (!pending.empty()) {
            const Slot src = pending.front();
            pending.pop();
            for (const auto& dst : member_forward[src]) {
                auto& set = member_values[dst];
                const auto size = set.size();
                if (src != dst) set.insert(member_values[src].begin(), member_values[src].end());
                if (size != set.size()) pending.push(dst);
            }
        }
        for (const auto& use : member_uses) {
            std::vector<std::pair<std::string, const CXXMethodDecl*>> ordered;
            for (const auto* m : member_values[use.second])
                ordered.emplace_back(linkage_usr(m, m->getQualifiedNameAsString(),
                                                !m->isExternallyVisible()), m);
            std::sort(ordered.begin(), ordered.end());
            for (const auto& entry : ordered) {
                const auto* m = entry.second;
                emit_usr(use.first, m, m->getQualifiedNameAsString(), !m->isExternallyVisible());
                S.symbol_usrs.back().scoped_sym = SYM_NONE;
                S.symbol_usrs.back()._pad[0] = pure_method(m) ? 0xfe : 0xfd;
            }
        }
    }

    // Follow local reference/pointer copies to a concrete object. Never use
    // the static pointee type of an unknown parameter as its dynamic type.
    const CXXRecordDecl* receiver_class(const Expr* base) {
        for (unsigned depth = 0; base && depth < 32; ++depth) {
            if (base->isTypeDependent() || base->isValueDependent()) break;
            base = base->IgnoreParenImpCasts();
            // A scalar new-expression constructs the allocated class itself.
            // Do not generalize from the static type of a borrowed pointer.
            if (const auto* alloc = dyn_cast<CXXNewExpr>(base)) {
                if (alloc->isArray() || alloc->getNumPlacementArgs()) break;
                return alloc->getAllocatedType()->getAsCXXRecordDecl();
            }
            if (const auto* tmp = dyn_cast<MaterializeTemporaryExpr>(base)) {
                base = tmp->getSubExpr();
                continue;
            }
            if (const auto* tmp = dyn_cast<CXXBindTemporaryExpr>(base)) {
                base = tmp->getSubExpr();
                continue;
            }
            if (const auto* ctor = dyn_cast<CXXConstructExpr>(base))
                return ctor->getType()->getAsCXXRecordDecl();
            if (const auto* op = dyn_cast<UnaryOperator>(base)) {
                if (op->getOpcode() != UO_AddrOf && op->getOpcode() != UO_Deref) break;
                base = op->getSubExpr();
                continue;
            }
            const auto* ref = dyn_cast<DeclRefExpr>(base);
            const auto* var = ref ? dyn_cast<VarDecl>(ref->getDecl()) : nullptr;
            if (!var || var->getType()->isDependentType()) break;
            QualType ty = var->getType();
            if (!ty->isPointerType() && !ty->isReferenceType())
                return ty->getAsCXXRecordDecl();
            if (!var->isLocalVarDecl() || !var->hasInit() || !var->hasLocalStorage()) break;
            if (ty->isPointerType() && !stable_pointer(var)) break;
            base = var->getInit();
        }
        return nullptr;
    }

    static bool pure_method(const CXXMethodDecl* method) {
#if CLANG_VERSION_MAJOR >= 18
        return method->isPureVirtual();
#else
        return method->isPure();
#endif
    }

    // Lookup can leave an overload set in an uninstantiated class template
    // even when the implicit const receiver excludes every other member.
    // Preserve the dependent site and bind only a unique ordinary method.
    const CXXMethodDecl* const_receiver_target(const CallExpr* call) const {
        if (call->getNumArgs() != 0 || !call->isTypeDependent()) return nullptr;
        const auto* access = dyn_cast<UnresolvedMemberExpr>(
            call->getCallee()->IgnoreParenImpCasts());
        const auto* caller = dyn_cast_or_null<CXXMethodDecl>(active_function);
        if (!access || !caller || !caller->isConst() || caller->isVolatile() ||
            !access->isImplicitAccess() || access->hasExplicitTemplateArgs() ||
            access->getQualifier() || access->hasUnresolvedUsing()) return nullptr;
        if (caller->getParent()->hasAnyDependentBases()) return nullptr;
        QualType receiver = access->getBaseType();
        if (!receiver.isNull() && receiver->isPointerType())
            receiver = receiver->getPointeeType();
        if (receiver.isNull() || receiver.getCVRQualifiers() != Qualifiers::Const)
            return nullptr;

        const CXXMethodDecl* candidate = nullptr;
        for (const auto* decl : access->decls()) {
            const auto* templ = dyn_cast<FunctionTemplateDecl>(decl);
            const auto* method = dyn_cast<CXXMethodDecl>(
                templ ? templ->getTemplatedDecl() : decl);
            if (!method || method->getParent() != caller->getParent() ||
                method->isStatic()) return nullptr;
#if CLANG_VERSION_MAJOR >= 18
            if (method->isExplicitObjectMemberFunction()) return nullptr;
#endif
            if (!method->isConst()) continue;
            if (candidate || templ || method->isVirtual() || method->isDeleted() ||
                method->hasAttr<EnableIfAttr>() ||
                method->isVolatile() || method->getNumParams() || method->isVariadic() ||
                method->getRefQualifier() != RQ_None || method->getTrailingRequiresClause())
                return nullptr;
            candidate = method;
        }
        return candidate;
    }

    // Keep the indirect edge kind, but do not expand a proven target again.
    const CXXMethodDecl* exact_dispatch(const CallExpr* call, const CXXMethodDecl* method) {
        if (!method || !method->isVirtual() || call->isTypeDependent()) return nullptr;
        const auto* access = dyn_cast<MemberExpr>(call->getCallee()->IgnoreParenImpCasts());
        if (!access) return nullptr;
        if (access->hasQualifier()) return method;
        if (!isa<CXXMemberCallExpr>(call)) return nullptr;
        // Let Clang prove the final overrider for e.g. a value-returning
        // factory or a by-value field. A borrowed reference may still vary.
        if (const auto* target = method->getDevirtualizedMethod(
                access->getBase(), Ctx.getLangOpts().AppleKext)) {
            if (!pure_method(target)) return target;
        }
        const auto* cls = receiver_class(access->getBase());
        if (!cls || !(cls = cls->getDefinition()) || cls->isDependentType()) return nullptr;
        // Ambiguous base subobjects require a path-sensitive subobject model.
        const auto* owner = method->getParent()->getCanonicalDecl();
        const auto* cur = cls;
        while (cur->getCanonicalDecl() != owner) {
            if (cur->getNumBases() != 1) return nullptr;
            const auto* parent = cur->bases_begin()->getType()->getAsCXXRecordDecl();
            if (!parent || !(cur = parent->getDefinition())) return nullptr;
        }
        const auto* target = method->getCorrespondingMethodInClass(cls);
        return target && !pure_method(target) ? target : nullptr;
    }

    /// Visits the object a member function is called on. It is the call's RECEIVER when it is
    /// a direct AST child of the call.
    void visit_receiver(const Expr* base, uint32_t call_nid) {
        const size_t first = S.edges_ast.size();
        const uint32_t base_nid = visit_expr(base, call_nid, false);
        if (base_nid == SYM_NONE) return;
        S.edges_df.emplace_back(base_nid, call_nid);
        for (size_t i = first; i < S.edges_ast.size(); ++i) {
            if (S.edges_ast[i] == std::make_pair(call_nid, base_nid)) {
                S.edges_receiver.emplace_back(call_nid, base_nid);
                return;
            }
        }
    }

    /// The call site of a direct call of `fn` at the CallExpr node `nid`, with the identity the
    /// linker resolves across translation units.
    CallSiteMeta direct_call_site(uint32_t nid, uint32_t csym, const FunctionDecl* fn, const std::string& name) {
        emit_usr(nid, fn->getCanonicalDecl(), name, !fn->isExternallyVisible());
        CallSiteMeta meta{};
        for (unsigned i = 0; i < 3; ++i)
            meta.template_origin[i] = static_cast<uint8_t>(active_origin >> (8 * i));
        meta.arg0_int = meta.arg1_int = meta.arg2_int = NO_INT_VAL;
        meta.call_node = nid;
        meta.enclosing_fn = current_fn;
        meta.callee_sym = csym;
        meta.arg0_sym = meta.arg1_sym = meta.arg2_sym = SYM_NONE;
        const FunctionDecl* def = fn->getDefinition();
        auto loc = SM.getExpansionLoc((def ? def : fn)->getLocation());
        if (loc.isValid() && SM.isInSystemHeader(loc)) meta.dispatch_kind = 0x10;
        else meta.dispatch_kind = def ? 0x30 : 0x40;
        return meta;
    }

    /// Links the CallExpr node `nid` to `fn`'s definition (or declaration) in this translation unit.
    void link_direct_call(uint32_t nid, const FunctionDecl* fn) {
        const FunctionDecl* def = fn->getDefinition();
        const Decl* key = def ? static_cast<const Decl*>(def) : static_cast<const Decl*>(fn->getCanonicalDecl());
        auto dit = decl_nodes.find(key);
        if (dit != decl_nodes.end()) S.edges_call.emplace_back(nid, dit->second);
    }

    /// A call the program makes without writing it (a destructor at the end of a scope, the
    /// constructors and destructors another one runs), as an implicit CallExpr node of `fn`.
    uint32_t implicit_call(const FunctionDecl* fn, uint32_t parent_ast, Span sp, bool dynamic = false) {
        const std::string name = fn->getQualifiedNameAsString();
        const uint32_t csym = S.intern(name);
        const uint32_t nid = S.add_node(NK_CallExpr, NF_IS_IMPLICIT | (dynamic ? NF_IS_INDIRECT : 0), csym, SYM_NONE, sp);
        S.edges_ast.emplace_back(parent_ast, nid);
        auto site = direct_call_site(nid, csym, fn, name);
        if (dynamic) {
            site.is_indirect = pure_method(cast<CXXMethodDecl>(fn)) ? 2 : 1;
            site.dispatch_kind = DK_Virtual;
        } else {
            link_direct_call(nid, fn);
        }
        S.call_sites.push_back(site);
        return nid;
    }

    /// The constructors that constructing with `ctor` runs, appended to `out`: `ctor` when its body
    /// is written, else (an implicit or defaulted constructor, which has no body of its own) those
    /// that its base and member initializers run.
    void ctor_effects(const CXXConstructorDecl* ctor, uint32_t parent_ast, Span sp, std::vector<uint32_t>& out,
                      int depth = 0) {
        if (!ctor || depth > 16) return;
        if (ctor->isUserProvided()) {
            out.push_back(implicit_call(ctor, parent_ast, sp));
            return;
        }
        const auto* def = dyn_cast_or_null<CXXConstructorDecl>(ctor->getDefinition());
        if (!def) return;
        for (const CXXCtorInitializer* ci : def->inits()) {
            const Expr* init = ci ? ci->getInit() : nullptr;
            if (const auto* sub = init ? dyn_cast<CXXConstructExpr>(init->IgnoreImplicit()) : nullptr) {
                ctor_effects(sub->getConstructor(), parent_ast, sp, out, depth + 1);
            }
        }
    }

    /// The destructors that destroying an object of type `ty` runs, appended to `out`: its class's
    /// destructor when its body is written, else (an implicit or defaulted one) those of its members
    /// and bases.
    void dtor_effects(QualType ty, uint32_t parent_ast, Span sp, std::vector<uint32_t>& out, int depth = 0, bool complete = true) {
        if (ty.isNull() || depth > 16) return;
        ty = Ctx.getBaseElementType(ty.getNonReferenceType());
        if (ty->isDependentType()) return;
        const CXXRecordDecl* rd = ty->getAsCXXRecordDecl();
        if (!rd || !(rd = rd->getDefinition())) return;
        const CXXDestructorDecl* dtor = rd->getDestructor();
        if (!dtor || dtor->isTrivial()) return;
        if (dtor->isUserProvided()) {
            out.push_back(implicit_call(dtor, parent_ast, sp));
            return;
        }
        implicit_dtor_parts(rd, parent_ast, sp, out, depth + 1, complete);
    }

    /// What a destructor of `rd` runs after its body: the destructors of its members, then of its
    /// bases, in reverse order of construction.
    void implicit_dtor_parts(const CXXRecordDecl* rd, uint32_t parent_ast, Span sp, std::vector<uint32_t>& out,
                             int depth = 0, bool complete = true) {
        // A reference field owns no subobject. Only the most derived object
        // destroys shared virtual bases, once, after all non-virtual bases.
        std::vector<QualType> members;
        for (const FieldDecl* f : rd->fields()) {
            if (!f->getType()->isReferenceType()) members.push_back(f->getType());
        }
        for (auto it = members.rbegin(); it != members.rend(); ++it)
            dtor_effects(*it, parent_ast, sp, out, depth);
        for (auto it = rd->bases_end(); it != rd->bases_begin();) {
            --it;
            if (!it->isVirtual()) dtor_effects(it->getType(), parent_ast, sp, out, depth, false);
        }
        if (complete) {
            for (auto it = rd->vbases_end(); it != rd->vbases_begin();)
                dtor_effects((--it)->getType(), parent_ast, sp, out, depth, false);
        }
    }

    /// A constructor call (`T v(a)`, `new T(a)`, `T(a)`, `: Base(a)`) as a CallExpr node of the
    /// constructor. An elidable copy does not run. An implicit or defaulted constructor has no body
    /// of its own: the constructors it runs become implicit calls after the expression, which stays
    /// a plain expression (SYM_NONE) whose operands the caller visits.
    uint32_t visit_construct(const CXXConstructExpr* cce, uint32_t parent_ast, uint8_t flags, Span sp, uint32_t ty_sym) {
        const CXXConstructorDecl* ctor = cce->getConstructor();
        if (!ctor || cce->isElidable()) return SYM_NONE;
        if (!ctor->isUserProvided()) {
            std::vector<uint32_t> run;
            ctor_effects(ctor, parent_ast, sp, run);
            auto& extra = stmt_extra_nids[cce];
            extra.insert(extra.end(), run.begin(), run.end());
            return SYM_NONE;
        }
        const std::string name = ctor->getQualifiedNameAsString();
        const uint32_t csym = S.intern(name);
        const uint32_t nid = S.add_node(NK_CallExpr, flags, csym, ty_sym, sp);
        S.edges_ast.emplace_back(parent_ast, nid);
        stmt_to_nid[cce] = nid;
        CallSiteMeta meta = direct_call_site(nid, csym, ctor, name);
        for (unsigned a = 0; a < cce->getNumArgs(); ++a) {
            const Expr* arg = cce->getArg(a);
            if (!arg) continue;
            std::string fn_arg;
            const bool fn_ref = is_func_ref(arg, fn_arg);
            const std::string asym_s = fn_ref ? fn_arg : extract_arg_symbol(arg);
            const uint32_t asym = S.intern(asym_s);
            const int64_t aint = fn_ref ? NO_INT_VAL : eval_const_int(arg, Ctx);
            if (a == 0) { meta.arg0_sym = asym; meta.arg0_int = aint; }
            else if (a == 1) { meta.arg1_sym = asym; meta.arg1_int = aint; }
            else if (a == 2) { meta.arg2_sym = asym; meta.arg2_int = aint; }
            // Pointer and callback arguments bind the constructor's parameters, as for any call.
            if (a < ctor->getNumParams() && !asym_s.empty()) {
                std::string pname = ctor->getParamDecl(a)->getNameAsString();
                if (!pname.empty() && (fn_ref || arg->getType()->isPointerType())) {
                    PtrConstraint pc{nid, current_fn, S.intern(name + "::" + pname), asym, SYM_NONE,
                                     static_cast<uint8_t>(fn_ref ? 0 : 1), {}};
                    S.ptr_constraints.push_back(pc);
                }
            }
            const uint32_t arg_nid = visit_expr(arg, nid, false);
            CallArgMeta cam{};
            cam.arg_int = aint;
            cam.call_node = nid;
            cam.arg_node = (arg_nid != SYM_NONE) ? arg_nid : nid;
            cam.arg_sym = asym;
            cam.arg_index = static_cast<uint16_t>(a);
            S.call_args.push_back(cam);
            if (arg_nid != SYM_NONE) S.edges_df.emplace_back(arg_nid, nid);
        }
        S.call_sites.push_back(meta);
        link_direct_call(nid, ctor);
        return nid;
    }

    /// Only scalar delete dispatches virtually. Even a defaulted virtual destructor
    /// carries the USR needed to reach overriding destructors in other TUs.
    void visit_delete_destructor(const CXXDeleteExpr* de, uint32_t parent_ast, Span sp) {
        const QualType destroyed = de->getDestroyedType();
        if (destroyed.isNull() || destroyed->isDependentType()) return;
        std::vector<uint32_t> run;
        const auto* rd = destroyed->getAsCXXRecordDecl();
        const auto* def = rd ? rd->getDefinition() : nullptr;
        const auto* dtor = def ? def->getDestructor() : nullptr;
        if (!de->isArrayForm() && dtor && dtor->isVirtual()) {
            run.push_back(implicit_call(dtor, parent_ast, sp, true));
        } else {
            dtor_effects(destroyed, parent_ast, sp, run);
        }
        auto& extra = stmt_extra_nids[de];
        extra.insert(extra.end(), run.begin(), run.end());
    }

    /// The temporaries a full expression makes, appended to `out` in the order they are made. A
    /// temporary bound to a reference lives as long as the reference: its scope destroys it.
    static void collect_temporaries(const Stmt* st, std::vector<const CXXBindTemporaryExpr*>& out) {
        if (!st || isa<LambdaExpr, BlockExpr>(st)) return;
        if (const auto* mte = dyn_cast<MaterializeTemporaryExpr>(st)) {
            if (mte->getExtendingDecl()) return;
        }
        for (const Stmt* child : st->children()) collect_temporaries(child, out);
        if (const auto* bte = dyn_cast<CXXBindTemporaryExpr>(st)) out.push_back(bte);
    }

    /// The destructors of a full expression's temporaries, run where it ends, last made first.
    void temporary_destructors(const ExprWithCleanups* ewc, uint32_t parent_ast) {
        if (!handled_cleanups.insert(ewc).second) return;
        std::vector<const CXXBindTemporaryExpr*> temps;
        collect_temporaries(ewc->getSubExpr(), temps);
        if (temps.empty()) return;
        const Span at = get_span(SourceRange(ewc->getEndLoc(), ewc->getEndLoc()));
        std::vector<uint32_t> run;
        for (auto it = temps.rbegin(); it != temps.rend(); ++it) dtor_effects((*it)->getType(), parent_ast, at, run);
        if (run.empty()) return;
        auto& extra = stmt_extra_nids[ewc->getSubExpr()];
        extra.insert(extra.end(), run.begin(), run.end());
    }

    uint32_t visit_expr(const Expr* E, uint32_t parent_ast, bool is_write_ctx) {
        if (!E) return SYM_NONE;
        if (const auto* ewc = dyn_cast<ExprWithCleanups>(E)) temporary_destructors(ewc, parent_ast);
        if (isa<UnaryExprOrTypeTraitExpr, CXXNoexceptExpr>(E->IgnoreParenImpCasts())) return SYM_NONE;
        E = E->IgnoreParens();
        // Clang shares the declaration expression across omitted arguments.
        // Expand per use, not per declaration, and stop only active recursion.
        if (const auto* arg = dyn_cast<CXXDefaultArgExpr>(E)) {
            const auto* param = arg->getParam();
            if (!param || param->hasUnparsedDefaultArg() ||
                param->hasUninstantiatedDefaultArg()) return SYM_NONE;
            const Expr* value = arg->getExpr();
            if (!value || is_system_loc(value->getBeginLoc()) ||
                !active_defaults.insert(value).second) return SYM_NONE;
            uint32_t result = visit_expr(value, parent_ast, false);
            active_defaults.erase(value);
            return result;
        }
        uint8_t flags = NF_NONE;
        if (E->getBeginLoc().isMacroID()) flags |= NF_IS_MACRO_EXPANDED;
        Span sp = get_span(E->getSourceRange());
        uint32_t ty_sym = S.intern(E->getType().getAsString());

        if (const auto* stmt_expr = dyn_cast<StmtExpr>(E)) {
            // A GNU statement expression has a CompoundStmt child. The
            // expression-only fallback would skip all calls inside its body.
            const auto* body = stmt_expr->getSubStmt();
            auto exits = visit_stmt(body, parent_ast, {}, SYM_NONE);
            const uint32_t block = stmt_to_nid.at(body);
            stmt_to_nid[E] = block;
            if (!E->getType()->isVoidType() && exits.size() == 1) return exits.front();
            return block;
        }

        if (const auto* ce = dyn_cast<CallExpr>(E)) {
            const FunctionDecl* direct = ce->getDirectCallee();
            bool is_indirect = (direct == nullptr);
            if (direct) {
                if (const auto* md = dyn_cast<CXXMethodDecl>(direct)) {
                    if (md->isVirtual()) is_indirect = true;
                }
            }
            if (is_indirect) flags |= NF_IS_INDIRECT;

            const auto* dependent_target = !direct && active_function && Ctx.getLangOpts().CPlusPlus
                ? const_receiver_target(ce) : nullptr;
            std::string callee_name;
            if (direct) {
                callee_name = direct->getQualifiedNameAsString();
            } else if (dependent_target) {
                callee_name = dependent_target->getQualifiedNameAsString();
            } else {
                const Expr* raw_callee = strip_expr(ce->getCallee());
                if (const auto* me = dyn_cast_or_null<MemberExpr>(raw_callee)) {
                    callee_name = canonical_member_key(me);
                } else {
                    callee_name = extract_expr_symbol(ce->getCallee());
                }
            }
            uint32_t csym = S.intern(callee_name);
            uint32_t nid = S.add_node(NK_CallExpr, flags, csym, ty_sym, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            stmt_to_nid[E] = nid;
            const auto* method = dyn_cast_or_null<CXXMethodDecl>(direct);
            const auto* exact = is_indirect ? exact_dispatch(ce, method) : nullptr;
            if (dependent_target) exact = dependent_target;
            const FunctionDecl* target = exact ? exact : direct;
            if (target) {
                emit_usr(nid, target->getCanonicalDecl(), target == direct ? callee_name : target->getQualifiedNameAsString(),
                         !target->isExternallyVisible());
            }

            CallSiteMeta meta{};
            for (unsigned i = 0; i < 3; ++i)
                meta.template_origin[i] = static_cast<uint8_t>(active_origin >> (8 * i));
            meta.arg0_int = NO_INT_VAL;
            meta.arg1_int = NO_INT_VAL;
            meta.arg2_int = NO_INT_VAL;
            meta.call_node = nid;
            meta.enclosing_fn = current_fn;
            meta.callee_sym = csym;
            meta.arg0_sym = SYM_NONE;
            meta.arg1_sym = SYM_NONE;
            meta.arg2_sym = SYM_NONE;
            meta.is_indirect = is_indirect ? 1 : 0;
            if (is_indirect) {
                meta.dispatch_kind = indirect_kind(ce, method);
                parameter_kinds(ce->getCallee()->getType(), meta.parameter_kinds);
            }
            // High nibble records provenance, independent of dispatch kind.
            if (!is_indirect && direct) {
                const auto* def = direct->getDefinition();
                const auto* decl = def ? def : direct;
                auto loc = SM.getExpansionLoc(decl->getLocation());
                if (loc.isValid() && SM.isInSystemHeader(loc)) meta.dispatch_kind |= 0x10;
                else if (isa<CXXDestructorDecl>(direct) && direct->isImplicit()) meta.dispatch_kind |= 0x20;
                else if (def) meta.dispatch_kind |= 0x30;
                else meta.dispatch_kind |= 0x40;
            } else if (isa<CXXPseudoDestructorExpr>(ce->getCallee()->IgnoreParenImpCasts())) {
                meta.dispatch_kind |= 0x50;
            }
            if (Ctx.getLangOpts().CPlusPlus) record_member_calls(ce, direct, nid);
            if (exact) meta.is_indirect = 3;
            else if (is_indirect && method && pure_method(method)) meta.is_indirect = 2;

            bool is_input_source = (!is_indirect && (
                callee_name == "read" || callee_name == "recv" || callee_name == "recvfrom" ||
                callee_name == "fread" || callee_name == "fgets" || callee_name == "recv_msg" ||
                callee_name == "xQueueReceive" || callee_name == "msgrcv"
            ));

            // Visit receiver / callee sub-expressions so chained calls like `FirstChild()->Value()`
            // or `get_fn()(arg)` emit their inner CallExpr nodes too.
            // Indirect calls visit their entire callee once after the arguments.
            // Visiting the receiver here as well duplicates nested calls.
            // The object of a member function call is its receiver: the first AST child, so it is
            // argument 0 ahead of the written arguments. A virtual call takes its receiver here too,
            // in place of visiting its whole callee after the arguments.
            const auto* member_callee = dyn_cast<MemberExpr>(ce->getCallee()->IgnoreParenImpCasts());
            const Expr* receiver_e = member_callee && isa<CXXMemberCallExpr>(ce) && !member_callee->getBase()->isImplicitCXXThis()
                ? member_callee->getBase() : nullptr;
            if (receiver_e && is_indirect && method) {
                visit_receiver(receiver_e, nid);
            } else {
                receiver_e = nullptr;
            }
            if (const Expr* callee_e = ce->getCallee(); callee_e && !is_indirect) {
                const Expr* callee_unw = callee_e->IgnoreParenImpCasts();
                if (const auto* me_c = dyn_cast<MemberExpr>(callee_unw)) {
                    const Expr* base_e = me_c->getBase();
                    if (base_e && !base_e->isImplicitCXXThis()) {
                        if (isa<CXXMemberCallExpr>(ce)) {
                            visit_receiver(base_e, nid);
                        } else {
                            uint32_t base_nid = visit_expr(base_e, nid, false);
                            if (base_nid != SYM_NONE) S.edges_df.emplace_back(base_nid, nid);
                        }
                    }
                } else if (!isa<DeclRefExpr>(callee_unw)) {
                    uint32_t callee_nid = visit_expr(callee_unw, nid, false);
                    if (callee_nid != SYM_NONE) S.edges_df.emplace_back(callee_nid, nid);
                }
            }

            unsigned nargs = ce->getNumArgs();
            for (unsigned a = 0; a < nargs; ++a) {
                const Expr* arg = ce->getArg(a);
                std::string asym_s;
                uint32_t asym = SYM_NONE;
                int64_t aint = NO_INT_VAL;
                if (arg) {
                    std::string fn_arg;
                    bool fn_ref = is_func_ref(arg, fn_arg);
                    asym_s = fn_ref ? fn_arg : extract_arg_symbol(arg);
                    asym = S.intern(asym_s);
                    aint = fn_ref ? NO_INT_VAL : eval_const_int(arg, Ctx);
                    if (a == 0) { meta.arg0_sym = asym; meta.arg0_int = aint; }
                    else if (a == 1) { meta.arg1_sym = asym; meta.arg1_int = aint; }
                    else if (a == 2) { meta.arg2_sym = asym; meta.arg2_int = aint; }

                    // ISO C/C++: Passing `&var` to a function may initialize/mutate `var` via out-parameter.
                    const Expr* arg_unw = arg->IgnoreParenImpCasts();
                    while (const auto* cc_a = dyn_cast_or_null<ExplicitCastExpr>(arg_unw)) {
                        arg_unw = cc_a->getSubExpr()->IgnoreParenImpCasts();
                    }
                    if (const auto* uo_a = dyn_cast_or_null<UnaryOperator>(arg_unw)) {
                        if (uo_a->getOpcode() == UO_AddrOf) {
                            std::string addr_v = extract_expr_symbol(uo_a->getSubExpr());
                            if (!addr_v.empty()) {
                                GuardMeta agm{1, nid, current_fn, S.intern(addr_v), S.intern("ADDR_PASS"), 7, 1, {}};
                                S.guard_metas.push_back(agm);
                            }
                        }
                    }

                    // Emit interprocedural parameter-binding PtrConstraint (`callee::param = actual_arg`)
                    if (direct && a < direct->getNumParams() && !asym_s.empty() && !callee_name.empty()) {
                        std::string pname = direct->getParamDecl(a)->getNameAsString();
                        if (!pname.empty() && (fn_ref || arg->getType()->isPointerType())) {
                            std::string scoped_pname = callee_name + "::" + pname;
                            PtrConstraint pc{nid, current_fn, S.intern(scoped_pname), asym, SYM_NONE, static_cast<uint8_t>(fn_ref ? 0 : 1), {}};
                            S.ptr_constraints.push_back(pc);
                        }
                    }
                }
                uint32_t arg_nid = visit_expr(arg, nid, false);
                CallArgMeta cam{};
                cam.arg_int = aint;
                cam.call_node = nid;
                cam.arg_node = (arg_nid != SYM_NONE) ? arg_nid : nid;
                cam.arg_sym = asym;
                cam.arg_index = static_cast<uint16_t>(a);
                S.call_args.push_back(cam);
                // Wire argument expression -> CallExpr in DataFlow!
                if (arg_nid != SYM_NONE) {
                    S.edges_df.emplace_back(arg_nid, nid);
                }
                // For input/recv sources, wire CallExpr -> out-buffer VarDecl!
                if (is_input_source && arg) {
                    if (const ValueDecl* vd = extract_base_decl(arg)) {
                        auto it = decl_nodes.find(vd);
                        if (it != decl_nodes.end()) {
                            S.edges_df.emplace_back(nid, it->second);
                        }
                    }
                }
            }
            S.call_sites.push_back(meta);

            if (!is_indirect && !callee_name.empty()) {
                if (callee_name == "free" || callee_name == "cJSON_free") {
                    GuardMeta gm{0, nid, current_fn, meta.arg0_sym, csym, 4, 0, {}};
                    S.guard_metas.push_back(gm);
                } else if (callee_name == "memcpy" || callee_name == "memmove" || callee_name == "memset") {
                    std::string dst_s = S.symbol_map_lookup(meta.arg0_sym);
                    uint8_t guarded = active_bounds_guards.count(dst_s) ? 1 : 0;
                    GuardMeta gm{meta.arg2_int, nid, current_fn, meta.arg0_sym, meta.arg1_sym, 6, guarded, {}};
                    S.guard_metas.push_back(gm);
                } else if (callee_name.find("mutex_lock") != std::string::npos ||
                           callee_name.find("spin_lock") != std::string::npos ||
                           callee_name.find("spinlock") != std::string::npos ||
                           callee_name.find("mtx_lock") != std::string::npos ||
                           callee_name.find("rwlock_wrlock") != std::string::npos ||
                           callee_name.find("rwlock_rdlock") != std::string::npos ||
                           callee_name == "sem_wait" || callee_name == "sem_trywait" ||
                           callee_name == "EnterCriticalSection" || callee_name == "os_unfair_lock_lock" ||
                           callee_name == "down_read" || callee_name == "down_write" ||
                           callee_name == "xSemaphoreTake") {
                    LockEventMeta lm{nid, current_fn, meta.arg0_sym, csym, lock_seq++, 0, {}};
                    S.lock_events.push_back(lm);
                } else if (callee_name.find("mutex_unlock") != std::string::npos ||
                           callee_name.find("spin_unlock") != std::string::npos ||
                           callee_name.find("spinunlock") != std::string::npos ||
                           (callee_name.size() >= 7 && callee_name.compare(callee_name.size() - 7, 7, "_unlock") == 0) ||
                           callee_name.find("mtx_unlock") != std::string::npos ||
                           callee_name.find("rwlock_wrunlock") != std::string::npos ||
                           callee_name.find("rwlock_rdunlock") != std::string::npos ||
                           callee_name.find("rwlock_unlock") != std::string::npos ||
                           callee_name == "sem_post" || callee_name == "LeaveCriticalSection" ||
                           callee_name == "os_unfair_lock_unlock" ||
                           callee_name == "up_read" || callee_name == "up_write" ||
                           callee_name == "xSemaphoreGive") {
                    LockEventMeta lm{nid, current_fn, meta.arg0_sym, csym, lock_seq++, 1, {}};
                    S.lock_events.push_back(lm);
                }
                if (current_fn != SYM_NONE) {
                    bool is_cas_acq = (callee_name.rfind("__sync_bool_compare_and_swap", 0) == 0 ||
                                       callee_name.rfind("__sync_val_compare_and_swap", 0) == 0 ||
                                       callee_name.rfind("__sync_lock_test_and_set", 0) == 0 ||
                                       callee_name == "__atomic_compare_exchange_n" ||
                                       callee_name == "__atomic_compare_exchange" ||
                                       callee_name == "__atomic_exchange_n" ||
                                       callee_name == "__atomic_test_and_set" ||
                                       callee_name.find("atomic_compare_exchange") != std::string::npos ||
                                       callee_name == "atomic_flag_test_and_set" ||
                                       callee_name == "_InterlockedCompareExchange");
                    bool is_atom_rel = (callee_name.rfind("__sync_lock_release", 0) == 0 ||
                                        callee_name == "__atomic_clear" ||
                                        callee_name == "atomic_flag_clear" ||
                                        callee_name == "__atomic_store_n" ||
                                        callee_name == "atomic_store_explicit" ||
                                        callee_name == "__atomic_fetch_sub");
                    if (is_cas_acq && (loop_depth > 0 || callee_name.rfind("__sync_lock_test_and_set", 0) == 0 || callee_name == "__atomic_test_and_set" || callee_name == "atomic_flag_test_and_set")) {
                        GuardMeta hgm{1, nid, current_fn, meta.arg0_sym, csym, 17, 0, {}};
                        S.guard_metas.push_back(hgm);
                    } else if (is_atom_rel) {
                        GuardMeta hgm{2, nid, current_fn, meta.arg0_sym, csym, 17, 0, {}};
                        S.guard_metas.push_back(hgm);
                    }
                }
            }

            if (!is_indirect && direct) {
                const FunctionDecl* def = direct->getDefinition();
                const Decl* key = def ? static_cast<const Decl*>(def) : static_cast<const Decl*>(direct->getCanonicalDecl());
                auto dit = decl_nodes.find(key);
                if (dit != decl_nodes.end()) {
                    S.edges_call.emplace_back(nid, dit->second);
                }
            }
            if (is_indirect && !receiver_e) {
                uint32_t callee_nid = visit_expr(ce->getCallee(), nid, false);
                if (callee_nid != SYM_NONE) S.edges_df.emplace_back(callee_nid, nid);
            }
            return nid;
        }

        if (const auto* cce = dyn_cast<CXXConstructExpr>(E)) {
            if (uint32_t nid = visit_construct(cce, parent_ast, flags, sp, ty_sym); nid != SYM_NONE) return nid;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(E)) {
            uint32_t op_sym = S.intern(bo->getOpcodeStr().str());
            uint32_t nid = S.add_node(NK_BinaryOp, flags, op_sym, ty_sym, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            stmt_to_nid[E] = nid;
            bool assign = bo->isAssignmentOp();

            if (((bo->getOpcode() == BO_Div || bo->getOpcode() == BO_DivAssign) &&
                 !bo->getType()->isFloatingType()) ||
                bo->getOpcode() == BO_Rem || bo->getOpcode() == BO_RemAssign) {
                const Expr* rhs_div = bo->getRHS()->IgnoreParenImpCasts();
                // ISO C/C++: sizeof(...)/alignof(...) and provably non-zero expressions are always >= 1
                bool skip_div = rhs_div && (isa<UnaryExprOrTypeTraitExpr>(rhs_div) || is_expr_provably_nonzero(rhs_div, Ctx));
                if (!skip_div) {
                    std::string rhs_s = extract_expr_symbol(bo->getRHS());
                    int64_t rhs_v = eval_const_int(bo->getRHS(), Ctx);
                    uint8_t guarded = (active_null_guards.count(rhs_s) || active_bounds_guards.count(rhs_s) || (nonzero_const_vars.count(rhs_s) && !maybe_zero_vars.count(rhs_s))) ? 1 : 0;
                    std::string inv_k = canonical_field_or_global_key(bo->getRHS());
                    GuardMeta gm{rhs_v, nid, current_fn, S.intern(rhs_s), inv_k.empty() ? SYM_NONE : S.intern(inv_k), 3, guarded, {}};
                    S.guard_metas.push_back(gm);
                }
            }

            uint32_t lhs_nid = visit_expr(bo->getLHS(), nid, assign);
            bool sc_saved = false;
            std::unordered_set<std::string> saved_null_g, saved_bounds_g;
            if (bo->getOpcode() == BO_LAnd || bo->getOpcode() == BO_LOr) {
                sc_saved = true;
                saved_null_g = active_null_guards;
                saved_bounds_g = active_bounds_guards;
                std::vector<std::string> tn, en, tb, eb;
                collect_cond_guards(bo->getLHS(), nid, tn, en, tb, eb);
                if (bo->getOpcode() == BO_LAnd) {
                    for (const auto& g : tn) active_null_guards.insert(g);
                    for (const auto& g : tb) active_bounds_guards.insert(g);
                } else {
                    for (const auto& g : en) active_null_guards.insert(g);
                    for (const auto& g : eb) active_bounds_guards.insert(g);
                }
            }
            uint32_t rhs_nid = visit_expr(bo->getRHS(), nid, false);
            if (sc_saved) {
                active_null_guards = std::move(saved_null_g);
                active_bounds_guards = std::move(saved_bounds_g);
            }

            if (assign) {
                // Wire RHS -> LHS Decl in DataFlow ONLY for direct variable assignment (not `out->field = ...`)
                if (rhs_nid != SYM_NONE) {
                    if (const auto* dre_l = dyn_cast<DeclRefExpr>(bo->getLHS()->IgnoreParenImpCasts())) {
                        if (const ValueDecl* lvd = dre_l->getDecl()) {
                            auto it = decl_nodes.find(lvd);
                            if (it != decl_nodes.end()) S.edges_df.emplace_back(rhs_nid, it->second);
                        }
                    }
                    if (lhs_nid != SYM_NONE) S.edges_df.emplace_back(rhs_nid, lhs_nid);
                }

                // Canonical LHS key (StructType::field if MemberExpr, else var symbol)
                const Expr* lhs_raw = strip_expr(bo->getLHS());
                std::string lhs_s = extract_expr_symbol(bo->getLHS());
                std::string canon_lhs = lhs_s;
                if (const auto* me = dyn_cast_or_null<MemberExpr>(lhs_raw)) {
                    std::string ck = canonical_member_key(me);
                    if (!ck.empty()) canon_lhs = ck;
                }

                // Record Reassign (`kind = 7`) ONLY for direct variable assignment (`p = ...`), NOT pointee writes (`*p = ...`)!
                const Expr* write_target = bo->getLHS()->IgnoreParenImpCasts();
                // extract_expr_symbol(p[constant]) can be "p". Storing an
                // element must not clear the lifetime or nullness of p.
                const bool is_element_write = isa<ArraySubscriptExpr>(write_target);
                bool is_pointee_write = false;
                if (const auto* uo_chk = dyn_cast<UnaryOperator>(bo->getLHS()->IgnoreParenImpCasts())) {
                    if (uo_chk->getOpcode() == UO_Deref) is_pointee_write = true;
                }
                if (is_pointee_write && bo->getOpcode() == BO_Assign) {
                    const Expr* rhs_null_chk = bo->getRHS()->IgnoreParenImpCasts();
                    while (const auto* ec_n = dyn_cast_or_null<ExplicitCastExpr>(rhs_null_chk)) {
                        rhs_null_chk = ec_n->getSubExpr()->IgnoreParenImpCasts();
                    }
                    if (rhs_null_chk && rhs_null_chk->isNullPointerConstant(Ctx, Expr::NPC_ValueDependentIsNull)) {
                        std::string deref_sym = "*" + extract_expr_symbol(cast<UnaryOperator>(bo->getLHS()->IgnoreParenImpCasts())->getSubExpr());
                        if (deref_sym.size() > 1) {
                            GuardMeta ngm{0, nid, current_fn, S.intern(deref_sym), SYM_NONE, 7, 0, {}};
                            S.guard_metas.push_back(ngm);
                        }
                    }
                }
                if (!lhs_s.empty() && !is_pointee_write && !is_element_write) {
                    bool is_ptr_null_assign = bo->getOpcode() == BO_Assign
                        && bo->getLHS()->getType()->isPointerType()
                        && (bo->getRHS()->IgnoreParenImpCasts()->isNullPointerConstant(Ctx, Expr::NPC_ValueDependentIsNotNull) != Expr::NPCK_NotNull);
                    GuardMeta gm{0, nid, current_fn, S.intern(lhs_s), is_ptr_null_assign ? S.intern("NULL") : SYM_NONE, 7, 0, {}};
                    S.guard_metas.push_back(gm);
                    // Phase A: Record whole-program struct field & global variable write invariant observation (kind == 16)
                    std::string inv_lhs_key = canonical_field_or_global_key(bo->getLHS());
                    if (!inv_lhs_key.empty()) {
                        QualType lty = bo->getLHS()->getType();
                        std::string rsym_inv = extract_expr_symbol(bo->getRHS());
                        if (lty->isIntegerType() || lty->isEnumeralType()) {
                            int64_t rcv_inv = eval_const_int(bo->getRHS(), Ctx);
                            bool rhs_nz_inv = false;
                            if (bo->getOpcode() == BO_Assign) {
                                rhs_nz_inv = (rcv_inv != NO_INT_VAL && rcv_inv != 0)
                                    || is_expr_provably_nonzero(bo->getRHS(), Ctx)
                                    || (!rsym_inv.empty() && (active_null_guards.count(rsym_inv)
                                        || active_bounds_guards.count(rsym_inv)
                                        || (nonzero_const_vars.count(rsym_inv) && !maybe_zero_vars.count(rsym_inv))));
                            } else if (bo->getOpcode() == BO_OrAssign) {
                                rhs_nz_inv = (rcv_inv != NO_INT_VAL && rcv_inv != 0) || is_expr_provably_nonzero(bo->getRHS(), Ctx);
                            } else if (bo->getOpcode() == BO_AddAssign && lty->isUnsignedIntegerType()) {
                                rhs_nz_inv = (rcv_inv != NO_INT_VAL && rcv_inv > 0) || is_expr_provably_nonzero(bo->getRHS(), Ctx);
                            } else if (bo->getOpcode() == BO_MulAssign || bo->getOpcode() == BO_ShlAssign) {
                                // Only stays non-zero if already guarded, conservative otherwise
                                rhs_nz_inv = false;
                            }
                            // For interprocedural upgrade in summary.rs: attach rhs symbol or canonical rhs key in aux_sym
                            std::string aux_inv = canonical_field_or_global_key(bo->getRHS());
                            if (aux_inv.empty()) aux_inv = rsym_inv;
                            GuardMeta igm{rhs_nz_inv ? 1 : 0, nid, current_fn, S.intern(inv_lhs_key),
                                          aux_inv.empty() ? SYM_NONE : S.intern(aux_inv), 16, static_cast<uint8_t>(rhs_nz_inv ? 1 : 0), {}};
                            S.guard_metas.push_back(igm);
                        } else if (lty->isPointerType() && bo->getOpcode() == BO_Assign) {
                            const Expr* rptr = bo->getRHS()->IgnoreParenImpCasts();
                            bool is_null_p = rptr && (rptr->isNullPointerConstant(Ctx, Expr::NPC_ValueDependentIsNotNull) != Expr::NPCK_NotNull);
                            bool rhs_nn_p = !is_null_p && rptr && (
                                isa<StringLiteral>(rptr)
                                || (isa<UnaryOperator>(rptr) && cast<UnaryOperator>(rptr)->getOpcode() == UO_AddrOf)
                                || (!rsym_inv.empty() && active_null_guards.count(rsym_inv)));
                            GuardMeta igm{rhs_nn_p ? 2 : 3, nid, current_fn, S.intern(inv_lhs_key),
                                          rsym_inv.empty() ? SYM_NONE : S.intern(rsym_inv), 16, static_cast<uint8_t>(rhs_nn_p ? 1 : 0), {}};
                            S.guard_metas.push_back(igm);
                        }
                    }
                    if (bo->getOpcode() == BO_OrAssign) {
                        int64_t rhs_cv = eval_const_int(bo->getRHS(), Ctx);
                        if (rhs_cv != NO_INT_VAL && rhs_cv != 0) {
                            active_null_guards.insert(lhs_s);
                            nonzero_const_vars.insert(lhs_s);
                        }
                    } else if (bo->getOpcode() == BO_AddAssign
                               && bo->getLHS()->getType()->isUnsignedIntegerType()) {
                        int64_t rhs_cv = eval_const_int(bo->getRHS(), Ctx);
                        if (rhs_cv != NO_INT_VAL && rhs_cv > 0) {
                            active_null_guards.insert(lhs_s);
                        }
                    } else if (bo->getOpcode() == BO_Assign) {
                        active_null_guards.erase(lhs_s);
                        int64_t rhs_cv = eval_const_int(bo->getRHS(), Ctx);
                        bool rhs_provably_nonzero = (rhs_cv != NO_INT_VAL && rhs_cv != 0) || is_expr_provably_nonzero(bo->getRHS(), Ctx);
                        const Expr* rhs_unw_nz = bo->getRHS()->IgnoreParenImpCasts();
                        if (!rhs_provably_nonzero && rhs_unw_nz) {
                            // Ternary non-zero sanitizer: `x = x ? x : 1`, `x = c ? nz1 : nz2`, `x = x ?: 1`
                            if (const auto* co = dyn_cast<ConditionalOperator>(rhs_unw_nz)) {
                                int64_t tv = eval_const_int(co->getTrueExpr(), Ctx);
                                int64_t fv = eval_const_int(co->getFalseExpr(), Ctx);
                                std::string cs = extract_expr_symbol(co->getCond());
                                std::string ts = extract_expr_symbol(co->getTrueExpr());
                                std::string fs = extract_expr_symbol(co->getFalseExpr());
                                if ((tv != NO_INT_VAL && tv != 0 && fv != NO_INT_VAL && fv != 0)
                                    || (!cs.empty() && cs == ts && fv != NO_INT_VAL && fv != 0)
                                    || (!cs.empty() && cs == fs && tv != NO_INT_VAL && tv != 0)) {
                                    rhs_provably_nonzero = true;
                                }
                            } else if (const auto* bco = dyn_cast<BinaryConditionalOperator>(rhs_unw_nz)) {
                                int64_t fv = eval_const_int(bco->getFalseExpr(), Ctx);
                                if (fv != NO_INT_VAL && fv != 0) {
                                    rhs_provably_nonzero = true;
                                }
                            } else if (const auto* or_bo = dyn_cast<BinaryOperator>(rhs_unw_nz)) {
                                if (or_bo->getOpcode() == BO_Or) {
                                    int64_t lv = eval_const_int(or_bo->getLHS(), Ctx);
                                    int64_t rv = eval_const_int(or_bo->getRHS(), Ctx);
                                    if ((lv != NO_INT_VAL && lv != 0) || (rv != NO_INT_VAL && rv != 0)) {
                                        rhs_provably_nonzero = true;
                                    }
                                }
                            }
                        }
                        if (rhs_provably_nonzero) {
                            active_null_guards.insert(lhs_s);
                            if (!maybe_zero_vars.count(lhs_s)) nonzero_const_vars.insert(lhs_s);
                        } else {
                            nonzero_const_vars.erase(lhs_s);
                            maybe_zero_vars.insert(lhs_s);
                        }
                        const Expr* rhs_unwrapped = bo->getRHS()->IgnoreParenImpCasts();
                        std::string rhs_sym_cp = extract_expr_symbol(rhs_unwrapped);
                        if (!rhs_sym_cp.empty() && active_null_guards.count(rhs_sym_cp)) {
                            active_null_guards.insert(lhs_s);
                        }
                        if (const auto* mul_bo = dyn_cast<BinaryOperator>(rhs_unwrapped)) {
                            if (mul_bo->getOpcode() == BO_Mul) {
                                std::string f1 = extract_expr_symbol(mul_bo->getLHS());
                                std::string f2 = extract_expr_symbol(mul_bo->getRHS());
                                std::vector<std::string> facs;
                                if (!f1.empty()) facs.push_back(f1);
                                if (!f2.empty()) facs.push_back(f2);
                                if (!facs.empty()) active_mul_factors[lhs_s] = std::move(facs);
                                else active_mul_factors.erase(lhs_s);
                            } else {
                                active_mul_factors.erase(lhs_s);
                            }
                        } else {
                            active_mul_factors.erase(lhs_s);
                        }
                    }
                }

                // Pointer constraints & dynamic function-pointer assignments
                const Expr* rhs_raw = bo->getRHS()->IgnoreParenImpCasts();
                while (const auto* ec = dyn_cast<ExplicitCastExpr>(rhs_raw)) {
                    rhs_raw = ec->getSubExpr()->IgnoreParenImpCasts();
                }
                std::string rhs_fn;
                AllocKind ak = classify_alloc_expr(bo->getRHS());
                if (is_func_ref(bo->getRHS(), rhs_fn) ||
                    (bo->getLHS()->getType()->isFunctionPointerType() &&
                     fixed_callback_factory(bo->getRHS(), rhs_fn))) {
                    if (!canon_lhs.empty()) {
                        GlobalAccessMeta gm{nid, current_fn, S.intern(canon_lhs), S.intern(rhs_fn), 1, 0, {}};
                        S.global_accesses.push_back(gm);
                        PtrConstraint pc{nid, current_fn, S.intern(canon_lhs), S.intern(rhs_fn), SYM_NONE, 0, {}};
                        S.ptr_constraints.push_back(pc);
                    }
                    if (const auto* me_l = dyn_cast_or_null<MemberExpr>(bo->getLHS()->IgnoreParenImpCasts())) {
                        if (me_l->getMemberDecl()) {
                            std::string bvar = extract_expr_symbol(me_l->getBase());
                            std::string fld = me_l->getMemberDecl()->getNameAsString();
                            if (!bvar.empty() && !fld.empty()) {
                                PtrConstraint fpc{nid, current_fn, S.intern(bvar), S.intern(rhs_fn), S.intern(fld), 6, {}};
                                S.ptr_constraints.push_back(fpc);
                            }
                        }
                    }
                } else if (!canon_lhs.empty() && rhs_raw) {
                    PtrConstraint pc{};
                    pc.node_id = nid;
                    pc.enclosing_fn = current_fn;
                    pc.lhs_sym = S.intern(canon_lhs);
                    pc.field_sym = SYM_NONE;
                    if (const auto* uo_r = dyn_cast<UnaryOperator>(rhs_raw)) {
                        if (uo_r->getOpcode() == UO_AddrOf) {
                            pc.kind = 0;
                            pc.rhs_sym = S.intern(extract_expr_symbol(uo_r->getSubExpr()));
                            S.ptr_constraints.push_back(pc);
                        } else if (uo_r->getOpcode() == UO_Deref) {
                            pc.kind = 2;
                            pc.rhs_sym = S.intern(extract_expr_symbol(uo_r->getSubExpr()));
                            S.ptr_constraints.push_back(pc);
                        }
                    } else if (ak != AK_None && !is_pointee_write) {
                        pc.kind = 4;
                        const char* prefix = (ak == AK_CppNew) ? "heap_new@" : (ak == AK_CppNewArr) ? "heap_arr@" : (ak == AK_DynCastPtr) ? "heap@dyncast:" : "heap@";
                        pc.rhs_sym = S.intern(std::string(prefix) + std::to_string(S.tu_file_id) + ":" + std::to_string(sp.start_byte));
                        S.ptr_constraints.push_back(pc);
                    } else if (const auto* uo_l = dyn_cast<UnaryOperator>(bo->getLHS()->IgnoreParenImpCasts())) {
                        if (uo_l->getOpcode() == UO_Deref) {
                            pc.kind = 3;
                            pc.lhs_sym = S.intern(extract_expr_symbol(uo_l->getSubExpr()));
                            pc.rhs_sym = S.intern(extract_expr_symbol(rhs_raw));
                            S.ptr_constraints.push_back(pc);
                        }
                    } else if (bo->getLHS()->getType()->isPointerType()) {
                        const Expr* term_rhs = rhs_raw;
                        while (const auto* inner_bo = dyn_cast_or_null<BinaryOperator>(term_rhs)) {
                            if (inner_bo->getOpcode() == BO_Assign) {
                                term_rhs = inner_bo->getRHS()->IgnoreParenImpCasts();
                                while (const auto* ec2 = dyn_cast_or_null<ExplicitCastExpr>(term_rhs)) {
                                    term_rhs = ec2->getSubExpr()->IgnoreParenImpCasts();
                                }
                            } else {
                                break;
                            }
                        }
                        bool is_null_rhs = term_rhs && term_rhs->isNullPointerConstant(Ctx, Expr::NPC_ValueDependentIsNull);
                        std::string rs = is_null_rhs ? "__null" : extract_expr_symbol(term_rhs);
                        // An opaque return value must kill the last definite callback.
                        if (rs.empty() && bo->getLHS()->getType()->isFunctionPointerType()) {
                            pc.kind = 7;
                            if (const auto* member = dyn_cast<MemberExpr>(bo->getLHS()->IgnoreParenImpCasts())) {
                                pc.lhs_sym = S.intern(extract_expr_symbol(member->getBase()));
                                pc.field_sym = S.intern(member->getMemberDecl()->getNameAsString());
                            }
                            pc.rhs_sym = SYM_NONE;
                            S.ptr_constraints.push_back(pc);
                        } else if (!is_null_rhs && !rs.empty()) {
                            pc.kind = 1;
                            pc.rhs_sym = S.intern(rs);
                            S.ptr_constraints.push_back(pc);
                        } else if (is_null_rhs && bo->getLHS()->getType()->isFunctionPointerType()) {
                            pc.kind = 1;
                            pc.rhs_sym = S.intern("__null");
                            S.ptr_constraints.push_back(pc);
                        }
                        if (const auto* me_l = dyn_cast_or_null<MemberExpr>(bo->getLHS()->IgnoreParenImpCasts())) {
                            if (me_l->getMemberDecl() && !rs.empty() &&
                                (bo->getLHS()->getType()->isFunctionPointerType() || !is_null_rhs)) {
                                std::string bvar = extract_expr_symbol(me_l->getBase());
                                std::string fld = me_l->getMemberDecl()->getNameAsString();
                                if (!bvar.empty() && !fld.empty()) {
                                    PtrConstraint fpc{nid, current_fn, S.intern(bvar), S.intern(rs), S.intern(fld), 6, {}};
                                    S.ptr_constraints.push_back(fpc);
                                }
                            }
                        }
                    }
                }
            }
            return nid;
        }

        if (const auto* de = dyn_cast<CXXDeleteExpr>(E)) {
            bool is_arr = de->isArrayForm();
            uint32_t del_sym = S.intern(is_arr ? "delete[]" : "delete");
            uint32_t nid = S.add_node(NK_CallExpr, flags, del_sym, SYM_NONE, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            stmt_to_nid[E] = nid;
            visit_delete_destructor(de, parent_ast, sp);
            if (de->getArgument()) {
                visit_expr(de->getArgument(), nid, false);
                std::string vs = extract_expr_symbol(de->getArgument());
                if (!vs.empty()) {
                    GuardMeta gm{};
                    gm.const_val = is_arr ? 1 : 0;
                    gm.node_id = nid;
                    gm.enclosing_fn = current_fn;
                    gm.var_sym = S.intern(vs);
                    gm.aux_sym = del_sym;
                    gm.kind = 4;
                    gm.is_guarded = 0;
                    S.guard_metas.push_back(gm);
                }
            }
            return nid;
        }
        if (const auto* uo = dyn_cast<UnaryOperator>(E)) {
            uint32_t op_sym = S.intern(UnaryOperator::getOpcodeStr(uo->getOpcode()).str());
            uint32_t nid = S.add_node(NK_UnaryOp, flags, op_sym, ty_sym, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            expr_to_nid[E] = nid;
            if (uo->getOpcode() == UO_Deref) {
                std::string target = extract_expr_symbol(uo->getSubExpr());
                if (!target.empty()) {
                    uint8_t guarded = active_null_guards.count(target) ? 1 : 0;
                    GuardMeta gm{0, nid, current_fn, S.intern(target), SYM_NONE, 2, guarded, {}};
                    S.guard_metas.push_back(gm);
                }
            }
            if (uo->isIncrementDecrementOp()) {
                std::string target = extract_expr_symbol(uo->getSubExpr());
                if (!target.empty()) {
                    GuardMeta gm{3, nid, current_fn, S.intern(target), SYM_NONE, 7, 0, {}};
                    S.guard_metas.push_back(gm);
                    if ((uo->getOpcode() == UO_PreInc || uo->getOpcode() == UO_PostInc)
                        && uo->getSubExpr()->getType()->isUnsignedIntegerType()) {
                        active_null_guards.insert(target);
                    }
                }
            }
            const Expr* prev_addr_sub = addr_of_subexpr;
            if (uo->getOpcode() == UO_AddrOf && uo->getSubExpr()) {
                addr_of_subexpr = uo->getSubExpr()->IgnoreParens();
            }
            uint32_t sub = visit_expr(uo->getSubExpr(), nid, uo->isIncrementDecrementOp());
            addr_of_subexpr = prev_addr_sub;
            if (sub != SYM_NONE) S.edges_df.emplace_back(sub, nid);
            return nid;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(E)) {
            const ValueDecl* vd = dre->getDecl();
            std::string name = vd ? decl_unique_name(vd) : "";
            uint32_t sym = S.intern(name);
            uint32_t nid = S.add_node(NK_Identifier, flags, sym, ty_sym, sp);
            S.edges_ast.emplace_back(parent_ast, nid);

            if (vd) {
                auto it = decl_nodes.find(vd);
                if (it != decl_nodes.end()) S.edges_df.emplace_back(it->second, nid);
                if (const auto* var = dyn_cast<VarDecl>(vd)) {
                    QualType vt = var->getType();
                    bool is_tls = var->getTLSKind() != VarDecl::TLS_None;
                    bool is_atomic = vt->isAtomicType();
                    if (!is_atomic) {
                        std::string vts = vt.getAsString();
                        if (vts.find("std::atomic") != std::string::npos || vts.find("_Atomic") != std::string::npos) {
                            is_atomic = true;
                        }
                    }
                    // Exclude const-element arrays (e.g. `static const char table[]`) as well as const globals, TLS, and atomics.
                    bool is_const_arr = vt->isArrayType() && vt->getArrayElementTypeNoTypeQual() &&
                                        vt->getAsArrayTypeUnsafe()->getElementType().isConstQualified();
                    if (var->hasGlobalStorage() && !vt.isConstQualified() && !is_const_arr && !is_tls && !is_atomic) {
                        // Attach a declaration identity to the access itself. Do not
                        // substitute a spelling when USR generation fails: a bare name
                        // cannot establish that two translation units share storage.
                        if (vt->isFunctionPointerType()) {
                            const auto* decl = var->getCanonicalDecl();
                            llvm::SmallString<128> usr;
                            if (!generate_decl_usr(decl, usr) && !usr.empty()) {
                                SymbolUsrMeta id{};
                                id.node_id = nid;
                                id.usr_sym = S.intern(std::string(usr.str()));
                                id.scoped_sym = SYM_NONE;
                                id.is_static = !decl->isExternallyVisible();
                                S.symbol_usrs.push_back(id);
                            }
                        }
                        GlobalAccessMeta gm{nid, current_fn, sym, SYM_NONE, static_cast<uint8_t>(is_write_ctx ? 1 : 0), 1, {}};
                        S.global_accesses.push_back(gm);
                    }
                }
            }
            return nid;
        }

        if (const auto* me = dyn_cast<MemberExpr>(E)) {
            std::string full = extract_expr_symbol(me);
            uint32_t sym = S.intern(full);
            uint32_t nid = S.add_node(NK_MemberExpr, flags, sym, ty_sym, sp);
            expr_to_nid[me] = nid;
            S.edges_ast.emplace_back(parent_ast, nid);
            if (me->isArrow()) {
                std::string base_s = extract_expr_symbol(me->getBase());
                if (!base_s.empty()) {
                    uint8_t guarded = active_null_guards.count(base_s) ? 1 : 0;
                    GuardMeta gm{0, nid, current_fn, S.intern(base_s), sym, 2, guarded, {}};
                    S.guard_metas.push_back(gm);
                }
            }
            uint32_t base_nid = visit_expr(me->getBase(), nid, is_write_ctx);
            if (base_nid != SYM_NONE) S.edges_df.emplace_back(base_nid, nid);
            return nid;
        }

        if (const auto* ase = dyn_cast<ArraySubscriptExpr>(E)) {
            std::string base_s = extract_expr_symbol(ase->getBase());
            uint32_t sym = S.intern(base_s);
            uint32_t nid = S.add_node(NK_ArraySubscript, flags, sym, ty_sym, sp);
            expr_to_nid[ase] = nid;
            S.edges_ast.emplace_back(parent_ast, nid);
            if (ase != addr_of_subexpr && !base_s.empty() && ase->getBase() &&
                ase->getBase()->IgnoreParenCasts()->getType()->isPointerType()) {
                uint8_t guarded = active_null_guards.count(base_s) ? 1 : 0;
                GuardMeta gm{0, nid, current_fn, sym, SYM_NONE, 2, guarded, {}};
                S.guard_metas.push_back(gm);
            }
            uint32_t b = visit_expr(ase->getBase(), nid, is_write_ctx);
            visit_expr(ase->getIdx(), nid, false);
            if (b != SYM_NONE) S.edges_df.emplace_back(b, nid);
            return nid;
        }

        if (const auto* ce = dyn_cast<CastExpr>(E)) {
            if (isa<ImplicitCastExpr>(ce)) {
                return visit_expr(ce->getSubExpr(), parent_ast, is_write_ctx);
            }
            uint32_t cast_sym = SYM_NONE;
            if (ce->getType()->isPointerType() && ce->getType()->getPointeeType().isVolatileQualified()) {
                int64_t mmio_addr = eval_const_int(ce->getSubExpr(), Ctx);
                if (mmio_addr != NO_INT_VAL) {
                    char abuf[32];
                    std::snprintf(abuf, sizeof(abuf), "MMIO@0x%llx", static_cast<unsigned long long>(mmio_addr));
                    cast_sym = S.intern(abuf);
                }
            }
            uint32_t nid = S.add_node(NK_CastExpr, flags, cast_sym, ty_sym, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            uint32_t sub = visit_expr(ce->getSubExpr(), nid, is_write_ctx);
            if (sub != SYM_NONE) S.edges_df.emplace_back(sub, nid);
            return nid;
        }

        if (isa<IntegerLiteral>(E) || isa<FloatingLiteral>(E) || isa<StringLiteral>(E) ||
            isa<CharacterLiteral>(E) || isa<CXXBoolLiteralExpr>(E)) {
            std::string lit_s;
            if (const auto* sl = dyn_cast<StringLiteral>(E)) lit_s = safe_string_literal(sl);
            uint32_t nid = S.add_node(NK_Literal, flags, S.intern(lit_s), ty_sym, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            return nid;
        }

        if (const auto* co = dyn_cast<ConditionalOperator>(E)) {
            std::vector<std::string> tn, en, tb, eb;
            collect_cond_guards(co->getCond(), parent_ast, tn, en, tb, eb);
            visit_expr(co->getCond(), parent_ast, false);
            uint32_t cond_nid = S.add_node(NK_BlockStmt, flags, S.intern("ternary"), SYM_NONE, sp);
            S.edges_ast.emplace_back(parent_ast, cond_nid);
            auto saved_null = active_null_guards;
            auto saved_bounds = active_bounds_guards;
            for (const auto& g : tn) active_null_guards.insert(g);
            for (const auto& g : tb) active_bounds_guards.insert(g);
            uint32_t t_blk = S.add_node(NK_BlockStmt, NF_NONE, SYM_NONE, SYM_NONE, get_span(co->getTrueExpr()->getSourceRange()));
            S.edges_ast.emplace_back(cond_nid, t_blk);
            emit_path_conds(co->getCond(), cond_nid, t_blk, true);
            visit_expr(co->getTrueExpr(), t_blk, false);
            active_null_guards = saved_null;
            active_bounds_guards = saved_bounds;
            for (const auto& g : en) active_null_guards.insert(g);
            for (const auto& g : eb) active_bounds_guards.insert(g);
            uint32_t f_blk = S.add_node(NK_BlockStmt, NF_NONE, SYM_NONE, SYM_NONE, get_span(co->getFalseExpr()->getSourceRange()));
            S.edges_ast.emplace_back(cond_nid, f_blk);
            emit_path_conds(co->getCond(), cond_nid, f_blk, false);
            uint32_t res = visit_expr(co->getFalseExpr(), f_blk, false);
            active_null_guards = std::move(saved_null);
            active_bounds_guards = std::move(saved_bounds);
            return res;
        }

        if (const auto* le = dyn_cast<LambdaExpr>(E)) {
            for (const Expr* cap_init : le->capture_inits()) {
                if (cap_init) visit_expr(cap_init, parent_ast, false);
            }
            if (const CXXRecordDecl* lcls = le->getLambdaClass()) {
                for (const Decl* lsub : lcls->decls()) {
                    if (isa<CXXMethodDecl>(lsub) || isa<FunctionTemplateDecl>(lsub) ||
                        isa<RecordDecl>(lsub) || isa<ClassTemplateDecl>(lsub)) {
                        visit_decl(lsub, parent_ast);
                    }
                }
            } else if (const CXXMethodDecl* call_op = le->getCallOperator()) {
                visit_decl(call_op, parent_ast);
            } else if (const Stmt* lbody = le->getBody()) {
                visit_stmt(lbody, parent_ast, {}, SYM_NONE);
            }
            return SYM_NONE;
        }

        uint32_t last = SYM_NONE;
        for (const Stmt* child : E->children()) {
            if (const auto* cex = dyn_cast_or_null<Expr>(child)) {
                last = visit_expr(cex, parent_ast, false);
            }
        }
        return last;
    }

    uint32_t visit_decl(const Decl* D, uint32_t parent_ast) {
        if (!D) return SYM_NONE;
        // A synthesized final overrider is a real virtual delete target.
        if (D->isImplicit()) {
            const auto* dtor = dyn_cast<CXXDestructorDecl>(D);
            if (!dtor || !dtor->isVirtual() || !dtor->doesThisDeclarationHaveABody() ||
                dtor->isDependentContext() || dtor->isInvalidDecl()) return SYM_NONE;
        }
        if (is_system_loc(D->getLocation())) return SYM_NONE;
        if (!visited_decls.insert(D).second) return SYM_NONE;

        uint8_t flags = D->isImplicit() ? NF_IS_IMPLICIT : NF_NONE;
        if (D->getLocation().isMacroID()) flags |= NF_IS_MACRO_EXPANDED;
        Span sp = get_span(D->getSourceRange());

        if (const auto* ns = dyn_cast<NamespaceDecl>(D)) {
            uint32_t nid = S.add_node(NK_Namespace, flags, S.intern(ns->getQualifiedNameAsString()), SYM_NONE, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            for (const Decl* sub : ns->decls()) visit_decl(sub, nid);
            return nid;
        }

        if (const auto* rd = dyn_cast<RecordDecl>(D)) {
            if (rd->isThisDeclarationADefinition()) flags |= NF_IS_DEFINITION;
            std::string rname = rd->getQualifiedNameAsString();
            uint32_t rsym = S.intern(rname);
            uint32_t nid = S.add_node(NK_RecordDecl, flags, rsym, SYM_NONE, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            decl_nodes[rd] = nid;

            if (rd->isCompleteDefinition() &&
                !rd->isInvalidDecl() &&
                !rd->isDependentType() &&
                !Ctx.getDiagnostics().hasUncompilableErrorOccurred()) {
                const ASTRecordLayout& layout = Ctx.getASTRecordLayout(rd);
                TypeLayoutMeta tlm{};
                tlm.size_bytes = static_cast<uint64_t>(layout.getSize().getQuantity());
                tlm.align_bytes = static_cast<uint32_t>(layout.getAlignment().getQuantity());
                tlm.type_sym = rsym;
                tlm.base_sym = SYM_NONE;
                uint8_t tflags = rd->isUnion() ? (1 << 3) : 0;
                if (const auto* cxx_rd = dyn_cast<CXXRecordDecl>(rd)) {
                    if (cxx_rd->hasUserDeclaredDestructor() || cxx_rd->hasNonTrivialDestructor()) {
                        tflags |= (1 << 0);
                    }
                    if (!cxx_rd->bases().empty()) {
                        const auto& base = *cxx_rd->bases_begin();
                        tlm.base_sym = S.intern(base.getType().getAsString());
                    }
                }
                uint8_t rk = classify_raii_kind(rname);
                if (rk == 2) tflags |= (1 << 1);
                else if (rk == 1) tflags |= (1 << 2);
                tlm.flags = tflags;
                S.type_layouts.push_back(tlm);

                for (const FieldDecl* fd : rd->fields()) {
                    FieldLayoutMeta flm{};
                    flm.offset_bytes = layout.getFieldOffset(fd->getFieldIndex()) / 8;
                    uint32_t fsz = 0;
                    if (!fd->isInvalidDecl() && !fd->getType().isNull() &&
                        !fd->getType()->isIncompleteType() && !fd->getType()->isDependentType()) {
                        fsz = static_cast<uint32_t>(Ctx.getTypeSizeInChars(fd->getType()).getQuantity());
                    }
                    flm.size_bytes = fsz;
                    flm.owner_type_sym = rsym;
                    flm.field_sym = S.intern(fd->getNameAsString());
                    flm.field_type_sym = S.intern(fd->getType().getAsString());
                    S.field_layouts.push_back(flm);
                }
            }

            for (const Decl* sub : rd->decls()) {
                if (const auto* fd = dyn_cast<FieldDecl>(sub)) {
                    uint32_t fnid = S.add_node(
                        NK_FieldDecl,
                        NF_NONE,
                        S.intern(fd->getNameAsString()),
                        S.intern(fd->getType().getAsString()),
                        get_span(fd->getSourceRange())
                    );
                    S.edges_ast.emplace_back(nid, fnid);
                    decl_nodes[fd] = fnid;
                    // Default member initializers live on FieldDecl, not necessarily in
                    // any constructor body. Record the lexical initializer once here.
                    if (const Expr* init = fd->getInClassInitializer()) {
                        visit_expr(init, fnid, false);
                    }
                } else if (const auto* fr = dyn_cast<FriendDecl>(sub)) {
                    // Hidden friends are namespace functions nested lexically
                    // in the record. Type friends do not supply a callable.
                    const NamedDecl* target = fr->getFriendDecl();
                    if (target && (isa<FunctionDecl>(target) || isa<FunctionTemplateDecl>(target))) {
                        visit_decl(target, nid);
                    }
                } else if (isa<CXXMethodDecl>(sub) || isa<FunctionTemplateDecl>(sub) ||
                           isa<ClassTemplateDecl>(sub) || isa<RecordDecl>(sub)) {
                    visit_decl(sub, nid);
                }
            }
            return nid;
        }

        if (const auto* ctd = dyn_cast<ClassTemplateDecl>(D)) {
            if (const CXXRecordDecl* templ = ctd->getTemplatedDecl()) {
                visit_decl(templ, parent_ast);
            }
            for (const ClassTemplateSpecializationDecl* spec : ctd->specializations()) {
                if (spec && !spec->isImplicit()) {
                    visit_decl(spec, parent_ast);
                }
            }
            return SYM_NONE;
        }

        if (const auto* ftd = dyn_cast<FunctionTemplateDecl>(D)) {
            if (const FunctionDecl* templ = ftd->getTemplatedDecl()) {
                visit_decl(templ, parent_ast);
            }
            for (const FunctionDecl* spec : ftd->specializations()) {
                if (spec && !spec->isImplicit()) {
                    visit_decl(spec, parent_ast);
                }
            }
            return SYM_NONE;
        }

        if (const auto* fd = dyn_cast<FunctionDecl>(D)) {
            bool in_main_file = SM.isInMainFile(SM.getExpansionLoc(fd->getLocation()));
            if (!in_main_file) {
                if (!fd->doesThisDeclarationHaveABody()) {
                    return SYM_NONE;
                }
                if (SM.getFilename(SM.getExpansionLoc(fd->getLocation())).empty()) {
                    return SYM_NONE;
                }
            }
            bool is_method = isa<CXXMethodDecl>(fd);
            bool is_static_fn = !fd->isExternallyVisible();
            if (fd->isThisDeclarationADefinition()) flags |= NF_IS_DEFINITION;
            if (is_static_fn) flags |= NF_IS_STATIC;
            if (const auto* md = dyn_cast<CXXMethodDecl>(fd)) {
                if (md->isVirtual()) flags |= NF_IS_VIRTUAL;
            }
            std::string qname = fd->getQualifiedNameAsString();
            std::string scoped_fn = is_static_fn ? (S.tu_name + "::" + qname) : qname;
            uint32_t sym = S.intern(qname);
            uint32_t ty = S.intern(fd->getType().getAsString());
            uint32_t nid = S.add_node(is_method ? NK_MethodDecl : NK_FunctionDecl, flags, sym, ty, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            decl_nodes[fd] = nid;
            if (fd->isThisDeclarationADefinition()) {
                decl_nodes[fd->getCanonicalDecl()] = nid;
            }
            emit_usr(nid, fd->getCanonicalDecl(), scoped_fn, is_static_fn);

            if ((flags & NF_IS_DEFINITION) || func_nodes.find(qname) == func_nodes.end()) {
                func_nodes[qname] = nid;
            }

            if (const auto* md = dyn_cast<CXXMethodDecl>(fd)) {
                std::queue<const CXXMethodDecl*> ov_q;
                std::unordered_set<const CXXMethodDecl*> ov_seen;
                for (const CXXMethodDecl* bm : md->overridden_methods()) {
                    const CXXMethodDecl* canon_bm = bm->getCanonicalDecl();
                    if (ov_seen.insert(canon_bm).second) ov_q.push(bm);
                }
                while (!ov_q.empty()) {
                    const CXXMethodDecl* base_m = ov_q.front();
                    ov_q.pop();
                    InitBinding b{};
                    b.row_idx = -1;
                    b.col_idx = -1;
                    b.val_int = NO_INT_VAL;
                    b.table_sym = S.intern(base_m->getQualifiedNameAsString());
                    b.field_sym = S.intern(base_m->getNameAsString());
                    b.val_sym = sym;
                    b.node_id = nid;
                    b.is_func_ptr = 1;
                    S.init_bindings.push_back(b);
                    // Use the same TU-qualified keys as definitions and calls.
                    // Pure overrides and uninstantiated patterns are not concrete callees.
                    if (!pure_method(md) && !md->isDependentContext()) {
                        InitBinding ub{};
                        ub.row_idx = -2;
                        ub.col_idx = -1;
                        ub.val_int = NO_INT_VAL;
                        ub.table_sym = S.intern(linkage_usr(base_m->getCanonicalDecl(), base_m->getQualifiedNameAsString(), false));
                        ub.field_sym = S.intern(base_m->getNameAsString());
                        ub.val_sym = S.intern(linkage_usr(md->getCanonicalDecl(), scoped_fn, is_static_fn));
                        ub.node_id = nid;
                        ub.is_func_ptr = 1;
                        S.init_bindings.push_back(ub);
                    }
                    for (const CXXMethodDecl* parent_m : base_m->overridden_methods()) {
                        const CXXMethodDecl* canon_pm = parent_m->getCanonicalDecl();
                        if (ov_seen.insert(canon_pm).second) ov_q.push(parent_m);
                    }
                }
            }

            const auto* saved_function = active_function;
            active_function = fd;
            const auto saved_origin = active_origin;
            active_origin = template_origin(fd);
            uint32_t saved_fn = current_fn;
            std::string saved_fn_name = std::move(current_fn_name);
            auto saved_null = active_null_guards;
            auto saved_bounds = active_bounds_guards;
            auto saved_mul = active_mul_factors;
            auto saved_nzc = nonzero_const_vars;
            auto saved_mzv = maybe_zero_vars;
            auto saved_shadow_names = std::move(g_shadow_decl_names);
            auto saved_local_counts = std::move(fn_local_name_count);
            g_shadow_decl_names.clear();
            fn_local_name_count.clear();
            current_fn = nid;
            current_fn_name = scoped_fn;
            active_null_guards.clear();
            active_bounds_guards.clear();
            active_mul_factors.clear();
            nonzero_const_vars.clear();
            maybe_zero_vars.clear();

            auto saved_stmt_map = std::move(stmt_to_nid);
            auto saved_extra_map = std::move(stmt_extra_nids);
            stmt_to_nid.clear();
            stmt_extra_nids.clear();
            if (const auto* ctor = dyn_cast<CXXConstructorDecl>(fd)) {
                // Base and member constructors run whether or not their initializers are written.
                for (const CXXCtorInitializer* ci : ctor->inits()) {
                    if (ci && ci->getInit() &&
                        (ci->isWritten() || isa<CXXConstructExpr>(ci->getInit()->IgnoreImplicit()))) {
                        visit_expr(ci->getInit(), nid, false);
                    }
                }
                if (const auto* parent_rd = ctor->getParent()) {
                    std::string rname = parent_rd->getNameAsString();
                    if (!rname.empty()) {
                        for (const CXXCtorInitializer* ci : ctor->inits()) {
                            if (ci && ci->isMemberInitializer() && ci->getMember() && ci->getInit()) {
                                const FieldDecl* mfd = ci->getMember();
                                const Expr* minit = ci->getInit();
                                std::string fkey = rname + "::" + mfd->getNameAsString();
                                QualType mty = mfd->getType();
                                if (mty->isIntegerType() || mty->isEnumeralType()) {
                                    int64_t mcv = eval_const_int(minit, Ctx);
                                    bool mnz = (mcv != NO_INT_VAL && mcv != 0) || is_expr_provably_nonzero(minit, Ctx);
                                    std::string rsym = extract_expr_symbol(minit);
                                    GuardMeta igm{mnz ? 1 : 0, nid, nid, S.intern(fkey),
                                                  rsym.empty() ? SYM_NONE : S.intern(rsym), 16, static_cast<uint8_t>(mnz ? 1 : 0), {}};
                                    S.guard_metas.push_back(igm);
                                }
                            }
                        }
                    }
                }
            }
            for (const ParmVarDecl* p : fd->parameters()) {
                uint32_t pnid = S.add_node(
                    NK_ParamDecl,
                    NF_NONE,
                    S.intern(p->getNameAsString()),
                    S.intern(p->getType().getAsString()),
                    get_span(p->getSourceRange())
                );
                S.edges_ast.emplace_back(nid, pnid);
                decl_nodes[p] = pnid;
                if (!p->getNameAsString().empty()) fn_local_name_count[p->getNameAsString()]++;
                emit_usr(pnid, p, scoped_fn + "::" + p->getNameAsString(), false);
            }
            if (fd->doesThisDeclarationHaveABody()) {
                size_t cfg_edge_start = S.edges_cfg.size();
                visit_stmt(fd->getBody(), nid, {nid}, SYM_NONE);
                build_clang_cfg(fd, nid, cfg_edge_start);
            }
            stmt_to_nid = std::move(saved_stmt_map);
            stmt_extra_nids = std::move(saved_extra_map);
            active_origin = saved_origin;
            active_function = saved_function;
            unstable_pointers.erase(fd);
            current_fn = saved_fn;
            current_fn_name = std::move(saved_fn_name);
            active_null_guards = std::move(saved_null);
            active_bounds_guards = std::move(saved_bounds);
            active_mul_factors = std::move(saved_mul);
            nonzero_const_vars = std::move(saved_nzc);
            maybe_zero_vars = std::move(saved_mzv);
            g_shadow_decl_names = std::move(saved_shadow_names);
            fn_local_name_count = std::move(saved_local_counts);
            return nid;
        }

        if (const auto* vd = dyn_cast<VarDecl>(D)) {
            // A project header or an included implementation file can define
            // objects with dynamic initialization. Keep their calls, but skip
            // extern-only declarations and unresolved template definitions.
            if (current_fn == SYM_NONE && !SM.isInMainFile(SM.getExpansionLoc(vd->getLocation()))) {
                if (!vd->isFileVarDecl() || !vd->hasInit() || vd->isInvalidDecl() ||
                    vd->getType()->isDependentType() || vd->getInit()->isInstantiationDependent())
                    return SYM_NONE;
            }
            if (vd->hasGlobalStorage()) flags |= NF_IS_GLOBAL;
            bool is_static_var = (vd->getStorageClass() == SC_Static);
            if (is_static_var) flags |= NF_IS_STATIC;
            if (vd->getType().isConstQualified()) flags |= NF_IS_CONST;
            if (vd->hasInit()) flags |= NF_IS_DEFINITION;

            std::string base_vname = vd->getNameAsString();
            std::string vname = base_vname;
            if (current_fn != SYM_NONE && !vd->hasGlobalStorage() && !base_vname.empty()) {
                uint32_t cnt = ++fn_local_name_count[base_vname];
                if (cnt > 1) {
                    vname = base_vname + "#" + std::to_string(cnt);
                    g_shadow_decl_names[vd] = vname;
                }
            }
            std::string tname = vd->getType().getAsString();
            uint32_t sym = S.intern(vname);
            uint32_t ty = S.intern(tname);
            uint32_t nid = S.add_node(NK_VarDecl, flags, sym, ty, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            decl_nodes[vd] = nid;
            std::string scoped_var = (current_fn != SYM_NONE && !vd->hasGlobalStorage())
                ? (current_fn_name + "::" + vname)
                : (is_static_var ? (S.tu_name + "::" + vname) : vname);
            emit_usr(nid, vd, scoped_var, is_static_var);

            if (!raii_scopes.empty() && !vd->hasGlobalStorage()) {
                if (const auto* cxx_rd = vd->getType()->getAsCXXRecordDecl()) {
                    if (cxx_rd->hasUserDeclaredDestructor() || cxx_rd->hasNonTrivialDestructor()) {
                        raii_scopes.back().push_back(RaiiVarEntry{sym, ty, classify_raii_kind(tname)});
                    }
                } else {
                    uint8_t rk = classify_raii_kind(tname);
                    if (rk != 0) {
                        raii_scopes.back().push_back(RaiiVarEntry{sym, ty, rk});
                    }
                }
            }

            if (const auto* cat = Ctx.getAsConstantArrayType(vd->getType())) {
                QualType ety = cat->getElementType();
                if (!ety.isNull() && !ety->isIncompleteType() && !ety->isDependentType() &&
                    !Ctx.getDiagnostics().hasUncompilableErrorOccurred()) {
                    uint64_t elem_bytes = Ctx.getTypeSizeInChars(ety).getQuantity();
                    int64_t total_bytes = static_cast<int64_t>(safeZExt64(cat->getSize()) * elem_bytes);
                    GuardMeta gm{total_bytes, nid, current_fn, sym, SYM_NONE, 5, 0, {}};
                    S.guard_metas.push_back(gm);
                }
            }

            if (const Expr* init = vd->getInit()) {
                if (vd->hasGlobalStorage() && !vname.empty() && (vd->getType()->isIntegerType() || vd->getType()->isEnumeralType())) {
                    int64_t gcv = eval_const_int(init, Ctx);
                    if ((gcv != NO_INT_VAL && gcv != 0) || is_expr_provably_nonzero(init, Ctx)) {
                        GuardMeta igm{1, nid, current_fn, S.intern("global::" + vname), SYM_NONE, 16, 1, {}};
                        S.guard_metas.push_back(igm);
                    }
                } else if (vd->hasGlobalStorage() && !vname.empty()) {
                    const Expr* init_st = init->IgnoreParenImpCasts();
                    if (const auto* ile_g = dyn_cast_or_null<InitListExpr>(init_st)) {
                        if (vd->getType().isConstQualified() && vd->getType()->isConstantArrayType() && ile_g->getNumInits() > 0) {
                            bool all_nz = true;
                            for (unsigned ii = 0; ii < ile_g->getNumInits(); ++ii) {
                                int64_t ev = eval_const_int(ile_g->getInit(ii), Ctx);
                                if (ev == NO_INT_VAL || ev == 0) { all_nz = false; break; }
                            }
                            if (all_nz) {
                                GuardMeta igm{1, nid, current_fn, S.intern("global::" + vname), SYM_NONE, 16, 1, {}};
                                S.guard_metas.push_back(igm);
                            }
                        }
                        auto record_struct_ile = [&](const InitListExpr* sile, auto& self_ref, int depth) -> void {
                            if (!sile || depth > 3) return;
                            QualType sty = sile->getType().getCanonicalType();
                            if (const RecordDecl* rd_s = sty->getAsRecordDecl()) {
                                std::string rname = rd_s->getNameAsString();
                                if (rname.empty()) {
                                    if (const TypedefNameDecl* td = rd_s->getTypedefNameForAnonDecl()) rname = td->getNameAsString();
                                }
                                if (!rname.empty()) {
                                    unsigned fidx = 0;
                                    for (const FieldDecl* fdecl : rd_s->fields()) {
                                        if (fidx >= sile->getNumInits()) break;
                                        const Expr* finit = sile->getInit(fidx++);
                                        if (!finit) continue;
                                        QualType fty = fdecl->getType();
                                        if (fty->isIntegerType() || fty->isEnumeralType()) {
                                            int64_t fcv = eval_const_int(finit, Ctx);
                                            bool fnz = (fcv != NO_INT_VAL && fcv != 0) || is_expr_provably_nonzero(finit, Ctx);
                                            GuardMeta igm{fnz ? 1 : 0, nid, current_fn, S.intern(rname + "::" + fdecl->getNameAsString()), SYM_NONE, 16, static_cast<uint8_t>(fnz ? 1 : 0), {}};
                                            S.guard_metas.push_back(igm);
                                        } else if (const auto* sub_ile = dyn_cast<InitListExpr>(finit->IgnoreParenImpCasts())) {
                                            self_ref(sub_ile, self_ref, depth + 1);
                                        }
                                    }
                                }
                            } else if (sty->isArrayType()) {
                                for (unsigned ii = 0; ii < sile->getNumInits() && ii < 64; ++ii) {
                                    if (const auto* elem_ile = dyn_cast_or_null<InitListExpr>(sile->getInit(ii)->IgnoreParenImpCasts())) {
                                        self_ref(elem_ile, self_ref, depth + 1);
                                    }
                                }
                            }
                        };
                        record_struct_ile(ile_g, record_struct_ile, 0);
                    }
                }
                if (current_fn != SYM_NONE && !vd->hasGlobalStorage() && !vname.empty()) {
                    bool is_ptr_null_init = vd->getType()->isPointerType() &&
                        (init->isNullPointerConstant(Ctx, Expr::NPC_ValueDependentIsNotNull) != Expr::NPCK_NotNull);
                    GuardMeta rgm{0, nid, current_fn, sym, is_ptr_null_init ? S.intern("NULL") : SYM_NONE, 7, 0, {}};
                    S.guard_metas.push_back(rgm);
                    if (vd->getType()->isPointerType()) {
                        GuardMeta drgm{0, nid, current_fn, S.intern("*" + vname), SYM_NONE, 7, 0, {}};
                        S.guard_metas.push_back(drgm);
                    }
                    int64_t icv = eval_const_int(init, Ctx);
                    if ((icv != NO_INT_VAL && icv != 0) || is_expr_provably_nonzero(init, Ctx)) {
                        active_null_guards.insert(vname);
                        if (!maybe_zero_vars.count(vname)) nonzero_const_vars.insert(vname);
                    } else if (icv == 0) {
                        nonzero_const_vars.erase(vname);
                        maybe_zero_vars.insert(vname);
                    }
                }
                const Expr* stripped = init->IgnoreParenImpCasts();
                if (const auto* ile = dyn_cast<InitListExpr>(stripped)) {
                    extract_init_list(sym, nid, ile, -1, -1, 0);
                    uint32_t init_nid = visit_expr(init, nid, false);
                    if (init_nid != SYM_NONE) S.edges_df.emplace_back(init_nid, nid);
                } else {
                    std::string fn_name;
                    const bool fixed_factory = vd->getType()->isFunctionPointerType() &&
                                               fixed_callback_factory(init, fn_name);
                    if (fixed_factory || is_func_ref(init, fn_name)) {
                        InitBinding b{};
                        b.row_idx = -1;
                        b.col_idx = -1;
                        b.val_int = NO_INT_VAL;
                        b.table_sym = sym;
                        b.field_sym = SYM_NONE;
                        b.val_sym = S.intern(fn_name);
                        b.node_id = nid;
                        b.is_func_ptr = 1;
                        S.init_bindings.push_back(b);
                    }
                    // Also record Alloc PtrConstraint on `int* p = malloc(...)` / `new T(...)`
                    AllocKind ak = classify_alloc_expr(init);
                    if (fixed_factory) {
                        S.ptr_constraints.push_back(PtrConstraint{nid, current_fn, sym,
                            S.intern(fn_name), SYM_NONE, 0, {}});
                    } else if (ak != AK_None) {
                        const char* prefix = (ak == AK_CppNew) ? "heap_new@" : (ak == AK_CppNewArr) ? "heap_arr@" : (ak == AK_DynCastPtr) ? "heap@dyncast:" : "heap@";
                        PtrConstraint pc{nid, current_fn, sym,
                            S.intern(std::string(prefix) + std::to_string(S.tu_file_id) + ":" + std::to_string(sp.start_byte)),
                            SYM_NONE, 4, {}};
                        S.ptr_constraints.push_back(pc);
                    } else if (vd->getType()->isPointerType() &&
                               init->isNullPointerConstant(Ctx, Expr::NPC_ValueDependentIsNotNull) == Expr::NPCK_NotNull) {
                        const Expr* iraw = init->IgnoreParenCasts();
                        if (const auto* uo_r = dyn_cast_or_null<UnaryOperator>(iraw)) {
                            if (uo_r->getOpcode() == UO_AddrOf) {
                                std::string rs = extract_expr_symbol(uo_r->getSubExpr());
                                if (!rs.empty()) S.ptr_constraints.push_back(PtrConstraint{nid, current_fn, sym, S.intern(rs), SYM_NONE, 0, {}});
                            } else if (uo_r->getOpcode() == UO_Deref) {
                                std::string rs = extract_expr_symbol(uo_r->getSubExpr());
                                if (!rs.empty()) S.ptr_constraints.push_back(PtrConstraint{nid, current_fn, sym, S.intern(rs), SYM_NONE, 2, {}});
                            }
                        } else {
                            std::string rs = extract_expr_symbol(iraw);
                            if (!rs.empty()) S.ptr_constraints.push_back(PtrConstraint{nid, current_fn, sym, S.intern(rs), SYM_NONE, 1, {}});
                        }
                    }
                    std::string vname = vd->getNameAsString();
                    if (!vname.empty()) {
                        std::string init_sym = extract_expr_symbol(init);
                        if (!init_sym.empty() && active_null_guards.count(init_sym)) {
                            active_null_guards.insert(vname);
                        }
                        if (const auto* mul_bo = dyn_cast<BinaryOperator>(stripped)) {
                            if (mul_bo->getOpcode() == BO_Mul) {
                                std::string f1 = extract_expr_symbol(mul_bo->getLHS());
                                std::string f2 = extract_expr_symbol(mul_bo->getRHS());
                                std::vector<std::string> facs;
                                if (!f1.empty()) facs.push_back(f1);
                                if (!f2.empty()) facs.push_back(f2);
                                if (!facs.empty()) active_mul_factors[vname] = std::move(facs);
                            }
                        }
                    }
                    uint32_t init_nid = visit_expr(init, nid, false);
                    if (init_nid != SYM_NONE) S.edges_df.emplace_back(init_nid, nid);
                }
            }
            return nid;
        }

        if (const auto* sad = dyn_cast<StaticAssertDecl>(D)) {
            if (const Expr* ae = sad->getAssertExpr()) {
                visit_expr(ae, parent_ast, false);
            }
            return SYM_NONE;
        }

        if (const auto* ls = dyn_cast<LinkageSpecDecl>(D)) {
            for (const Decl* sub : ls->decls()) visit_decl(sub, parent_ast);
        }
        return SYM_NONE;
    }

public:
    CpgExtractorVisitor(ASTContext& ctx, ShardData& shard)
        : Ctx(ctx), SM(ctx.getSourceManager()), S(shard) {}

    void run(TranslationUnitDecl* TU) {
        uint32_t tu_node = S.add_node(
            NK_TranslationUnit,
            NF_IS_DEFINITION,
            S.intern(S.tu_name),
            SYM_NONE,
            Span{0, 0, 0}
        );
        for (const Decl* D : TU->decls()) {
            visit_decl(D, tu_node);
        }
        finish_member_calls();
    }
};

// Small helper on ShardData to look up interned string by ID
class CpgASTConsumer : public ASTConsumer {
    ShardData& S;
public:
    explicit CpgASTConsumer(ShardData& s) : S(s) {}
    void HandleTranslationUnit(ASTContext& Ctx) override {
        CpgExtractorVisitor visitor(Ctx, S);
        visitor.run(Ctx.getTranslationUnitDecl());
    }
};

class CpgFrontendAction : public ASTFrontendAction {
    ShardData& S;
public:
    explicit CpgFrontendAction(ShardData& s) : S(s) {}
    std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance&, StringRef) override {
        return std::make_unique<CpgASTConsumer>(S);
    }
};

template <typename T>
static bool write_vec(std::ofstream& out, const std::vector<T>& v) {
    if (v.size() > static_cast<size_t>(std::numeric_limits<uint32_t>::max())) {
        std::cerr << "Shard vector length exceeds u32::MAX\n";
        return false;
    }
    uint32_t len = static_cast<uint32_t>(v.size());
    out.write(reinterpret_cast<const char*>(&len), sizeof(len));
    if (len > 0) out.write(reinterpret_cast<const char*>(v.data()), static_cast<std::streamsize>(len) * sizeof(T));
    return out.good();
}

static bool write_u32(std::ofstream& out, uint32_t v) {
    out.write(reinterpret_cast<const char*>(&v), sizeof(v));
    return out.good();
}

static bool write_tushard_file(const std::string& out_path, const ShardData& S) {
    if (S.tu_name.size() > static_cast<size_t>(std::numeric_limits<uint32_t>::max())) {
        std::cerr << "tu_name length exceeds u32::MAX\n";
        return false;
    }
    std::string tmp_path = out_path + ".tmp";
    {
        std::ofstream out(tmp_path, std::ios::binary | std::ios::trunc);
        if (!out) return false;
        out.write(SHARD_MAGIC, 8);
        if (!write_u32(out, static_cast<uint32_t>(S.tu_name.size()))) return false;
        out.write(S.tu_name.data(), static_cast<std::streamsize>(S.tu_name.size()));

        if (!write_vec(out, S.str_offsets) ||
            !write_vec(out, S.str_bytes) ||
            !write_vec(out, S.node_kind) ||
            !write_vec(out, S.node_flags) ||
            !write_vec(out, S.node_sym) ||
            !write_vec(out, S.node_type) ||
            !write_vec(out, S.node_span)) {
            std::remove(tmp_path.c_str());
            return false;
        }

        std::vector<std::pair<uint32_t, const std::vector<std::pair<uint32_t, uint32_t>>*>> layers;
        if (!S.edges_ast.empty()) layers.push_back({EL_Ast, &S.edges_ast});
        if (!S.edges_cfg.empty()) layers.push_back({EL_Cfg, &S.edges_cfg});
        if (!S.edges_call.empty()) layers.push_back({EL_Call, &S.edges_call});
        if (!S.edges_df.empty()) layers.push_back({EL_DataFlow, &S.edges_df});
        if (!S.edges_cdg.empty()) layers.push_back({EL_Cdg, &S.edges_cdg});
        if (!S.edges_receiver.empty()) layers.push_back({EL_Receiver, &S.edges_receiver});

        if (!write_u32(out, static_cast<uint32_t>(layers.size()))) {
            std::remove(tmp_path.c_str());
            return false;
        }
        for (auto& kv : layers) {
            if (kv.second->size() > static_cast<size_t>(std::numeric_limits<uint32_t>::max())) {
                std::remove(tmp_path.c_str());
                return false;
            }
            write_u32(out, kv.first);
            write_u32(out, static_cast<uint32_t>(kv.second->size()));
            for (const auto& e : *kv.second) {
                uint32_t pair[2] = {e.first, e.second};
                out.write(reinterpret_cast<const char*>(pair), 8);
            }
        }

        if (!write_vec(out, S.init_bindings) ||
            !write_vec(out, S.call_sites) ||
            !write_vec(out, S.switch_cases) ||
            !write_vec(out, S.global_accesses) ||
            !write_vec(out, S.ptr_constraints) ||
            !write_vec(out, S.guard_metas) ||
            !write_vec(out, S.lock_events) ||
            !write_vec(out, S.type_layouts) ||
            !write_vec(out, S.field_layouts) ||
            !write_vec(out, S.raii_dtors) ||
            !write_vec(out, S.call_args) ||
            !write_vec(out, S.path_conds) ||
            !write_vec(out, S.symbol_usrs) ||
            !write_vec(out, S.ssa_blocks) ||
            !write_vec(out, S.ssa_edges) ||
            !write_vec(out, S.ssa_insts)) {
            std::remove(tmp_path.c_str());
            return false;
        }
        if (!write_u32(out, static_cast<uint32_t>(S.file_table.size()))) {
            std::remove(tmp_path.c_str());
            return false;
        }
        for (const auto& fp : S.file_table) {
            if (!write_u32(out, static_cast<uint32_t>(fp.size()))) {
                std::remove(tmp_path.c_str());
                return false;
            }
            out.write(fp.data(), static_cast<std::streamsize>(fp.size()));
        }
        if (!out.good()) {
            std::remove(tmp_path.c_str());
            return false;
        }
    }
    if (std::rename(tmp_path.c_str(), out_path.c_str()) != 0) {
        std::remove(tmp_path.c_str());
        return false;
    }
    return true;
}

static bool parse_u32_noexcept(const std::string& s, uint32_t& out) {
    if (s.empty()) return false;
    errno = 0;
    char* end = nullptr;
    unsigned long v = std::strtoul(s.c_str(), &end, 10);
    if (errno != 0 || end == s.c_str() || *end != '\0' ||
        v > static_cast<unsigned long>(std::numeric_limits<uint32_t>::max())) {
        return false;
    }
    out = static_cast<uint32_t>(v);
    return true;
}

static std::string unescape_tsv_field(const std::string& s) {
    std::string out;
    out.reserve(s.size());
    for (size_t i = 0; i < s.size(); ++i) {
        if (s[i] == '\\' && i + 1 < s.size()) {
            char next = s[++i];
            switch (next) {
                case 't': out.push_back('\t'); break;
                case 'n': out.push_back('\n'); break;
                case 'r': out.push_back('\r'); break;
                case '\\': out.push_back('\\'); break;
                default:
                    out.push_back('\\');
                    out.push_back(next);
                    break;
            }
        } else {
            out.push_back(s[i]);
        }
    }
    return out;
}

static std::string detect_clang_resource_dir() {
    if (const char* env = std::getenv("CPG_CLANG_RESOURCE_DIR")) {
        if (env[0] != '\0') return std::string(env);
    }
    std::error_code ec;
    // Probe standard LLVM clang resource directories (newest version first)
    std::string best;
    const std::vector<std::string> roots = {
        "/usr/lib/llvm-19/lib/clang",
        "/usr/lib/llvm-18/lib/clang",
        "/usr/lib/llvm-17/lib/clang",
        "/usr/lib/llvm-16/lib/clang",
        "/usr/lib/llvm-15/lib/clang",
        "/usr/lib/llvm-14/lib/clang",
        "/usr/lib/clang",
    };
    for (const auto& root : roots) {
        if (!std::filesystem::is_directory(root, ec)) continue;
        for (const auto& entry : std::filesystem::directory_iterator(root, ec)) {
            if (entry.is_directory(ec)) {
                auto inc = entry.path() / "include";
                if (std::filesystem::is_directory(inc, ec)) {
                    best = entry.path().string();
                    return best;
                }
            }
        }
    }
    return best;
}

} // namespace

static int run_single_tu(
    const std::string& source_file,
    const std::string& out_file,
    uint32_t tu_id,
    const std::vector<std::string>& extra_args
) {
    static const std::string detected_resource_dir = detect_clang_resource_dir();

    std::vector<std::string> clang_args;
    clang_args.reserve(extra_args.size() + 3);
    clang_args.push_back("-fsyntax-only");
    clang_args.push_back("-Wno-everything");
    bool has_resource_dir = false;
    for (const auto& a : extra_args) {
        if (a == "-resource-dir" || a.rfind("-resource-dir=", 0) == 0) {
            has_resource_dir = true;
            break;
        }
    }
    if (!has_resource_dir && !detected_resource_dir.empty()) {
        clang_args.push_back("-resource-dir=" + detected_resource_dir);
    }
    for (const auto& a : extra_args) clang_args.push_back(a);

    std::ifstream ifs(source_file, std::ios::binary);
    if (!ifs) {
        std::cerr << "Failed to open source file: " << source_file << "\n";
        return 2;
    }
    std::string code((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());

    ShardData shard;
    shard.tu_name = source_file;
    shard.tu_file_id = tu_id;
    shard.intern_file(source_file);

    auto action = std::make_unique<CpgFrontendAction>(shard);
    bool ok = tooling::runToolOnCodeWithArgs(std::move(action), code, clang_args, source_file);
    if (!ok) {
        std::cerr << "Warning: Clang reported parse/compile errors for: " << source_file << "\n";
        // Accuracy runs must never cache a partial AST as a successful TU.
        // Preserve best-effort extraction for interactive use.
        const char *strict = std::getenv("CPG_STRICT_CLANG");
        if (shard.node_kind.empty() || (strict && std::string(strict) == "1")) {
            return 4;
        }
    }

    if (!write_tushard_file(out_file, shard)) {
        std::cerr << "Failed to write output shard: " << out_file << "\n";
        return 3;
    }
    return 0;
}

int main(int argc, const char** argv) {
    if (argc == 3 && std::string(argv[1]) == "--batch") {
        std::ifstream bf(argv[2]);
        if (!bf) {
            std::cerr << "Failed to open batch file: " << argv[2] << "\n";
            return 1;
        }
        std::error_code cwd_ec;
        std::filesystem::path orig_cwd = std::filesystem::current_path(cwd_ec);
        std::string line;
        while (std::getline(bf, line)) {
            if (line.empty()) continue;
            std::vector<std::string> parts;
            size_t start = 0;
            while (true) {
                size_t tab = line.find('\t', start);
                if (tab == std::string::npos) {
                    parts.push_back(unescape_tsv_field(line.substr(start)));
                    break;
                }
                parts.push_back(unescape_tsv_field(line.substr(start, tab - start)));
                start = tab + 1;
            }
            if (parts.size() < 4) continue;
            uint32_t tu_id = 0;
            if (!parse_u32_noexcept(parts[0], tu_id)) {
                std::cerr << "Invalid tu_id in batch file: " << parts[0] << "\n";
                return 1;
            }
            const std::string& source_file = parts[1];
            const std::string& out_file = parts[2];
            const std::string& work_dir = parts[3];
            if (!work_dir.empty()) {
                std::error_code ec;
                std::filesystem::current_path(work_dir, ec);
            } else if (!cwd_ec) {
                std::error_code ec;
                std::filesystem::current_path(orig_cwd, ec);
            }
            std::vector<std::string> args(parts.begin() + 4, parts.end());
            int rc = run_single_tu(source_file, out_file, tu_id, args);
            if (!cwd_ec) {
                std::error_code ec;
                std::filesystem::current_path(orig_cwd, ec);
            }
            if (rc != 0) { std::error_code rm_ec; std::filesystem::remove(out_file, rm_ec); continue; }
        }
        return 0;
    }
    if (argc < 4) {
        std::cerr << "Usage: cpg-clang-extract <source> <out.tushard> <tu_id> [-- <clang_args...>]\n";
        return 1;
    }
    std::string source_file = argv[1];
    std::string out_file = argv[2];
    uint32_t tu_id = 0;
    if (!parse_u32_noexcept(argv[3], tu_id)) {
        std::cerr << "Invalid tu_id: " << argv[3] << "\n";
        return 1;
    }

    std::vector<std::string> extra_args;
    bool after_dash = false;
    for (int i = 4; i < argc; ++i) {
        std::string a = argv[i];
        if (!after_dash && a == "--") {
            after_dash = true;
            continue;
        }
        extra_args.push_back(a);
    }

    return run_single_tu(source_file, out_file, tu_id, extra_args);
}
