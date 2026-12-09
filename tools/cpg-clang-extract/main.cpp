// Native C++17 Clang LibTooling Direct Binary TUSHARD4 Extractor (v0.4 — High-Precision).
// Extracts:
// - Full AST, multi-exit CFG (return-aware), CDG, Call, and complete Def-Use / RHS->LHS / Arg->Call DataFlow
// - Canonical StructType::field normalization for Field-Sensitive Andersen Points-To & Indirect Calls
// - True CFG-dominated Null/Bounds guard tracking (including early-exit `if (!p) return;`)
// - Reassignment (`p = ...`) tracking for zero-FP CFG-based UAF/Double-Free analysis
// - Ordered Lock/Unlock events for Lockset & AB-BA Deadlock detection
// - Static InitListExpr / DesignatedInitExpr bindings for FnPtr tables, Ops structs, and 1D/2D STM tables

#include <clang/AST/ASTConsumer.h>
#include <clang/AST/ASTContext.h>
#include <clang/AST/Expr.h>
#include <clang/AST/ExprCXX.h>
#include <clang/AST/RecordLayout.h>
#include <clang/AST/Stmt.h>
#include <clang/AST/StmtCXX.h>
#include <clang/Basic/SourceManager.h>
#include <clang/Frontend/CompilerInstance.h>
#include <clang/Frontend/FrontendAction.h>
#include <clang/Index/USRGeneration.h>
#include <clang/Tooling/Tooling.h>
#include <llvm/ADT/SmallString.h>

#include <cerrno>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace clang;

namespace {

static constexpr char SHARD_MAGIC[8] = {'T','U','S','H','A','R','D','4'};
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
    uint8_t _pad[7];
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
    uint8_t kind; // 0=AddrOf, 1=Copy, 2=Load, 3=Store, 4=Alloc, 5=Field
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

static std::string extract_expr_symbol(const Expr* E) {
    E = strip_expr(E);
    if (!E) return "";
    if (const auto* dre = dyn_cast<DeclRefExpr>(E)) {
        if (const auto* d = dre->getDecl()) return d->getNameAsString();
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
        return sl->getString().str();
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

static int64_t eval_const_int(const Expr* E, const ASTContext& Ctx) {
    if (!E || E->isValueDependent()) return NO_INT_VAL;
    Expr::EvalResult res;
    if (E->EvaluateAsInt(res, Ctx)) {
        const llvm::APSInt& iv = res.Val.getInt();
        if (iv.isRepresentableByInt64()) {
            return iv.getExtValue();
        }
    }
    return NO_INT_VAL;
}

enum AllocKind { AK_None = 0, AK_NullableHeap = 1, AK_CppNew = 2 };

static AllocKind classify_alloc_expr(const Expr* E) {
    E = strip_expr(E);
    if (!E) return AK_None;
    if (isa<CXXNewExpr>(E)) return AK_CppNew;
    if (const auto* ce = dyn_cast<CallExpr>(E)) {
        if (const auto* dc = ce->getDirectCallee()) {
            std::string cn = dc->getNameAsString();
            if (cn == "malloc" || cn == "calloc" || cn == "realloc" ||
                cn == "strdup" || cn == "strndup" || cn == "aligned_alloc" ||
                cn == "valloc" || cn == "pvalloc" || cn == "memalign" ||
                cn == "xmalloc" || cn == "xcalloc" || cn == "xrealloc" ||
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

class CpgExtractorVisitor {
    ASTContext& Ctx;
    SourceManager& SM;
    ShardData& S;
    std::unordered_map<const Decl*, uint32_t> decl_nodes;
    std::unordered_map<std::string, uint32_t> func_nodes;
    uint32_t current_fn = SYM_NONE;
    std::string current_fn_name;
    uint32_t current_switch_cond = SYM_NONE;
    uint32_t lock_seq = 0;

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
        if (R.isInvalid()) return Span{S.tu_file_id, 0, 0};
        SourceLocation b = SM.getExpansionLoc(R.getBegin());
        SourceLocation e = SM.getExpansionLoc(R.getEnd());
        if (b.isInvalid()) return Span{S.tu_file_id, 0, 0};
        uint32_t off_b = SM.getFileOffset(b);
        uint32_t off_e = e.isValid() ? SM.getFileOffset(e) : off_b;
        uint32_t len = (off_e >= off_b) ? (off_e - off_b + 1) : 0;
        return Span{S.tu_file_id, off_b, len};
    }

    bool is_system_loc(SourceLocation loc) {
        if (loc.isInvalid()) return true;
        return SM.isInSystemHeader(SM.getExpansionLoc(loc));
    }

    void emit_usr(uint32_t nid, const Decl* D, const std::string& scoped_name, bool is_static) {
        llvm::SmallString<128> usr_buf;
        std::string usr_str;
        if (D && !clang::index::generateUSRForDecl(D, usr_buf)) {
            usr_str = std::string(usr_buf.str());
        } else {
            usr_str = scoped_name;
        }
        SymbolUsrMeta um{};
        um.node_id = nid;
        um.usr_sym = S.intern(usr_str);
        um.scoped_sym = S.intern(scoped_name);
        um.is_static = is_static ? 1 : 0;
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
            if (op == BO_NE || op == BO_EQ) {
                std::string l = extract_expr_symbol(bo->getLHS());
                std::string r = extract_expr_symbol(bo->getRHS());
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
                if (!l.empty() && rv != NO_INT_VAL) {
                    if (op == BO_GT && rv >= 0) then_bounds.push_back(l);
                    else if (op == BO_LE && rv <= 0) else_bounds.push_back(l);
                    else { then_bounds.push_back(l); else_bounds.push_back(l); }
                    GuardMeta gm{rv, if_nid, current_fn, S.intern(l), SYM_NONE, 1, 1, {}};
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
        if (!ILE || depth > 4) return;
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
            }
        }
    }

    void connect_cfg(const std::vector<uint32_t>& preds, uint32_t dst) {
        for (uint32_t p : preds) {
            if (p != SYM_NONE) S.edges_cfg.emplace_back(p, dst);
        }
    }

    /// Visits `St` and returns the list of non-terminating CFG exit nodes.
    std::vector<uint32_t> visit_stmt(
        const Stmt* St,
        uint32_t parent_ast,
        const std::vector<uint32_t>& prev_cfg,
        uint32_t cdg_ctrl
    ) {
        if (!St) return prev_cfg;

        uint8_t flags = NF_NONE;
        if (St->getBeginLoc().isMacroID()) flags |= NF_IS_MACRO_EXPANDED;
        Span sp = get_span(St->getSourceRange());

        if (const auto* cs = dyn_cast<CompoundStmt>(St)) {
            uint32_t nid = S.add_node(NK_BlockStmt, flags, SYM_NONE, SYM_NONE, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(prev_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);

            raii_scopes.emplace_back();
            auto saved_null = active_null_guards;
            auto saved_bounds = active_bounds_guards;
            std::vector<uint32_t> cur{nid};
            for (const Stmt* child : cs->body()) {
                cur = visit_stmt(child, nid, cur, cdg_ctrl);
            }
            if (!cur.empty() && !raii_scopes.back().empty()) {
                emit_raii_dtors_for_scope(raii_scopes.back(), cur.back());
            }
            raii_scopes.pop_back();
            active_null_guards = std::move(saved_null);
            active_bounds_guards = std::move(saved_bounds);
            return cur;
        }

        if (const auto* ifs = dyn_cast<IfStmt>(St)) {
            uint32_t nid = S.add_node(NK_IfStmt, flags, SYM_NONE, SYM_NONE, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(prev_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);

            std::vector<std::string> then_null, else_null, then_bounds, else_bounds;
            collect_cond_guards(ifs->getCond(), nid, then_null, else_null, then_bounds, else_bounds);
            visit_expr(ifs->getCond(), nid, false);

            // Then branch with positive guards
            auto base_null = active_null_guards;
            auto base_bounds = active_bounds_guards;
            for (const auto& g : then_null) active_null_guards.insert(g);
            for (const auto& g : then_bounds) active_bounds_guards.insert(g);
            auto then_exits = visit_stmt(ifs->getThen(), nid, {nid}, nid);
            if (!then_exits.empty()) {
                emit_path_conds(ifs->getCond(), nid, then_exits.front(), true);
            }
            bool then_exits_fn = stmt_definitely_exits(ifs->getThen()) || then_exits.empty();

            // Else branch with negative guards
            active_null_guards = base_null;
            active_bounds_guards = base_bounds;
            for (const auto& g : else_null) active_null_guards.insert(g);
            for (const auto& g : else_bounds) active_bounds_guards.insert(g);
            std::vector<uint32_t> else_exits;
            if (ifs->getElse()) {
                else_exits = visit_stmt(ifs->getElse(), nid, {nid}, nid);
                if (!else_exits.empty()) {
                    emit_path_conds(ifs->getCond(), nid, else_exits.front(), false);
                }
            } else {
                else_exits.push_back(nid);
                emit_path_conds(ifs->getCond(), nid, nid, false);
            }
            bool else_exits_fn = ifs->getElse() && (stmt_definitely_exits(ifs->getElse()) || else_exits.empty());

            // Restore base guards; if one branch definitely exited (`if (!p) return;`), promote the surviving branch's guards!
            active_null_guards = base_null;
            active_bounds_guards = base_bounds;
            if (then_exits_fn && !else_exits_fn) {
                for (const auto& g : else_null) active_null_guards.insert(g);
                for (const auto& g : else_bounds) active_bounds_guards.insert(g);
            } else if (else_exits_fn && !then_exits_fn) {
                for (const auto& g : then_null) active_null_guards.insert(g);
                for (const auto& g : then_bounds) active_bounds_guards.insert(g);
            }

            std::vector<uint32_t> merged;
            if (!then_exits_fn) merged.insert(merged.end(), then_exits.begin(), then_exits.end());
            if (!else_exits_fn) merged.insert(merged.end(), else_exits.begin(), else_exits.end());
            return merged;
        }

        if (const auto* sw = dyn_cast<SwitchStmt>(St)) {
            uint32_t cond_sym = S.intern(extract_expr_symbol(sw->getCond()));
            uint32_t nid = S.add_node(NK_SwitchStmt, flags, cond_sym, SYM_NONE, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(prev_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);
            visit_expr(sw->getCond(), nid, false);
            uint32_t saved_cond = current_switch_cond;
            current_switch_cond = cond_sym;
            auto exits = visit_stmt(sw->getBody(), nid, {nid}, nid);
            current_switch_cond = saved_cond;
            exits.push_back(nid);
            return exits;
        }

        if (const auto* cs = dyn_cast<CaseStmt>(St)) {
            int64_t val = eval_const_int(cs->getLHS(), Ctx);
            std::string sym_s = extract_expr_symbol(cs->getLHS());
            uint32_t csym = S.intern(sym_s);
            uint32_t nid = S.add_node(NK_CaseStmt, flags, csym, SYM_NONE, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(prev_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);

            SwitchCaseMeta scm{val, nid, current_fn, current_switch_cond, csym};
            S.switch_cases.push_back(scm);
            return visit_stmt(cs->getSubStmt(), nid, {nid}, nid);
        }

        if (isa<ForStmt>(St) || isa<WhileStmt>(St) || isa<DoStmt>(St) || isa<CXXForRangeStmt>(St)) {
            uint32_t nid = S.add_node(NK_LoopStmt, flags, SYM_NONE, SYM_NONE, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(prev_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);
            std::vector<uint32_t> body_exits;
            if (const auto* fs = dyn_cast<ForStmt>(St)) {
                if (fs->getInit()) visit_stmt(fs->getInit(), nid, {nid}, nid);
                if (fs->getCond()) visit_expr(fs->getCond(), nid, false);
                if (fs->getInc()) visit_expr(fs->getInc(), nid, false);
                body_exits = visit_stmt(fs->getBody(), nid, {nid}, nid);
            } else if (const auto* ws = dyn_cast<WhileStmt>(St)) {
                visit_expr(ws->getCond(), nid, false);
                body_exits = visit_stmt(ws->getBody(), nid, {nid}, nid);
            } else if (const auto* ds = dyn_cast<DoStmt>(St)) {
                body_exits = visit_stmt(ds->getBody(), nid, {nid}, nid);
                visit_expr(ds->getCond(), nid, false);
            } else if (const auto* rfs = dyn_cast<CXXForRangeStmt>(St)) {
                body_exits = visit_stmt(rfs->getBody(), nid, {nid}, nid);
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
            S.edges_ast.emplace_back(parent_ast, nid);
            connect_cfg(prev_cfg, nid);
            if (cdg_ctrl != SYM_NONE) S.edges_cdg.emplace_back(cdg_ctrl, nid);
            if (rs->getRetValue()) {
                uint32_t rv = visit_expr(rs->getRetValue(), nid, false);
                if (rv != SYM_NONE) S.edges_df.emplace_back(rv, nid);
            }
            for (auto sit = raii_scopes.rbegin(); sit != raii_scopes.rend(); ++sit) {
                emit_raii_dtors_for_scope(*sit, nid);
            }
            return {}; // Terminates CFG path!
        }

        if (isa<GotoStmt>(St) || isa<BreakStmt>(St) || isa<ContinueStmt>(St)) {
            return {};
        }

        if (const auto* ds = dyn_cast<DeclStmt>(St)) {
            std::vector<uint32_t> cur = prev_cfg;
            for (const Decl* d : ds->decls()) {
                uint32_t nid = visit_decl(d, parent_ast);
                if (nid != SYM_NONE) {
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

    uint32_t visit_expr(const Expr* E, uint32_t parent_ast, bool is_write_ctx) {
        if (!E) return SYM_NONE;
        E = E->IgnoreParens();
        uint8_t flags = NF_NONE;
        if (E->getBeginLoc().isMacroID()) flags |= NF_IS_MACRO_EXPANDED;
        Span sp = get_span(E->getSourceRange());
        uint32_t ty_sym = S.intern(E->getType().getAsString());

        if (const auto* ce = dyn_cast<CallExpr>(E)) {
            const FunctionDecl* direct = ce->getDirectCallee();
            bool is_indirect = (direct == nullptr);
            if (direct) {
                if (const auto* md = dyn_cast<CXXMethodDecl>(direct)) {
                    if (md->isVirtual()) is_indirect = true;
                }
            }
            if (is_indirect) flags |= NF_IS_INDIRECT;

            std::string callee_name;
            if (direct) {
                callee_name = direct->getQualifiedNameAsString();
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

            CallSiteMeta meta{};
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

            bool is_input_source = (!is_indirect && (
                callee_name == "read" || callee_name == "recv" || callee_name == "recvfrom" ||
                callee_name == "fread" || callee_name == "fgets" || callee_name == "recv_msg" ||
                callee_name == "xQueueReceive" || callee_name == "msgrcv"
            ));

            unsigned nargs = ce->getNumArgs();
            for (unsigned a = 0; a < nargs; ++a) {
                const Expr* arg = ce->getArg(a);
                std::string asym_s;
                uint32_t asym = SYM_NONE;
                int64_t aint = NO_INT_VAL;
                if (arg) {
                    std::string fn_arg;
                    bool fn_ref = is_func_ref(arg, fn_arg);
                    asym_s = fn_ref ? fn_arg : extract_expr_symbol(arg);
                    asym = S.intern(asym_s);
                    aint = fn_ref ? NO_INT_VAL : eval_const_int(arg, Ctx);
                    if (a == 0) { meta.arg0_sym = asym; meta.arg0_int = aint; }
                    else if (a == 1) { meta.arg1_sym = asym; meta.arg1_int = aint; }
                    else if (a == 2) { meta.arg2_sym = asym; meta.arg2_int = aint; }

                    // Emit interprocedural parameter-binding PtrConstraint (`param = actual_arg`)
                    if (direct && a < direct->getNumParams() && !asym_s.empty()) {
                        std::string pname = direct->getParamDecl(a)->getNameAsString();
                        if (!pname.empty() && (fn_ref || arg->getType()->isPointerType())) {
                            PtrConstraint pc{nid, current_fn, S.intern(pname), asym, SYM_NONE, static_cast<uint8_t>(fn_ref ? 0 : 1), {}};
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
                           callee_name.find("mtx_lock") != std::string::npos ||
                           callee_name.find("rwlock_wrlock") != std::string::npos ||
                           callee_name == "xSemaphoreTake") {
                    LockEventMeta lm{nid, current_fn, meta.arg0_sym, csym, lock_seq++, 0, {}};
                    S.lock_events.push_back(lm);
                } else if (callee_name.find("mutex_unlock") != std::string::npos ||
                           callee_name.find("spin_unlock") != std::string::npos ||
                           callee_name.find("mtx_unlock") != std::string::npos ||
                           callee_name.find("rwlock_wrunlock") != std::string::npos ||
                           callee_name == "xSemaphoreGive") {
                    LockEventMeta lm{nid, current_fn, meta.arg0_sym, csym, lock_seq++, 1, {}};
                    S.lock_events.push_back(lm);
                }
            }

            if (!is_indirect && direct) {
                const FunctionDecl* def = direct->getDefinition();
                const Decl* key = def ? static_cast<const Decl*>(def) : static_cast<const Decl*>(direct);
                auto dit = decl_nodes.find(key);
                if (dit != decl_nodes.end()) {
                    S.edges_call.emplace_back(nid, dit->second);
                } else if (!isa<CXXMethodDecl>(direct)) {
                    auto it = func_nodes.find(callee_name);
                    if (it != func_nodes.end()) S.edges_call.emplace_back(nid, it->second);
                }
            }
            if (is_indirect) visit_expr(ce->getCallee(), nid, false);
            return nid;
        }

        if (const auto* bo = dyn_cast<BinaryOperator>(E)) {
            uint32_t op_sym = S.intern(bo->getOpcodeStr().str());
            uint32_t nid = S.add_node(NK_BinaryOp, flags, op_sym, ty_sym, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            bool assign = bo->isAssignmentOp();

            if (((bo->getOpcode() == BO_Div || bo->getOpcode() == BO_DivAssign) &&
                 !bo->getType()->isFloatingType()) ||
                bo->getOpcode() == BO_Rem || bo->getOpcode() == BO_RemAssign) {
                std::string rhs_s = extract_expr_symbol(bo->getRHS());
                int64_t rhs_v = eval_const_int(bo->getRHS(), Ctx);
                uint8_t guarded = (active_null_guards.count(rhs_s) || active_bounds_guards.count(rhs_s)) ? 1 : 0;
                GuardMeta gm{rhs_v, nid, current_fn, S.intern(rhs_s), SYM_NONE, 3, guarded, {}};
                S.guard_metas.push_back(gm);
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
                // Wire RHS -> LHS Decl in DataFlow!
                if (rhs_nid != SYM_NONE) {
                    if (const ValueDecl* lvd = extract_base_decl(bo->getLHS())) {
                        auto it = decl_nodes.find(lvd);
                        if (it != decl_nodes.end()) S.edges_df.emplace_back(rhs_nid, it->second);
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
                bool is_pointee_write = false;
                if (const auto* uo_chk = dyn_cast<UnaryOperator>(bo->getLHS()->IgnoreParenImpCasts())) {
                    if (uo_chk->getOpcode() == UO_Deref) is_pointee_write = true;
                }
                if (!lhs_s.empty() && !is_pointee_write) {
                    GuardMeta gm{0, nid, current_fn, S.intern(lhs_s), SYM_NONE, 7, 0, {}};
                    S.guard_metas.push_back(gm);
                    if (bo->getOpcode() == BO_Assign) {
                        active_null_guards.erase(lhs_s);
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
                std::string rhs_fn;
                AllocKind ak = classify_alloc_expr(bo->getRHS());
                if (is_func_ref(bo->getRHS(), rhs_fn)) {
                    if (!canon_lhs.empty()) {
                        GlobalAccessMeta gm{nid, current_fn, S.intern(canon_lhs), S.intern(rhs_fn), 1, 0, {}};
                        S.global_accesses.push_back(gm);
                        PtrConstraint pc{nid, current_fn, S.intern(canon_lhs), S.intern(rhs_fn), SYM_NONE, 0, {}};
                        S.ptr_constraints.push_back(pc);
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
                    } else if (ak != AK_None) {
                        pc.kind = 4;
                        const char* prefix = (ak == AK_CppNew) ? "cppnew@" : "heap@";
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
                        std::string rs = extract_expr_symbol(rhs_raw);
                        if (!rs.empty()) {
                            pc.kind = 1;
                            pc.rhs_sym = S.intern(rs);
                            S.ptr_constraints.push_back(pc);
                        }
                    }
                }
            }
            return nid;
        }

        if (const auto* uo = dyn_cast<UnaryOperator>(E)) {
            uint32_t op_sym = S.intern(UnaryOperator::getOpcodeStr(uo->getOpcode()).str());
            uint32_t nid = S.add_node(NK_UnaryOp, flags, op_sym, ty_sym, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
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
                }
            }
            uint32_t sub = visit_expr(uo->getSubExpr(), nid, uo->isIncrementDecrementOp());
            if (sub != SYM_NONE) S.edges_df.emplace_back(sub, nid);
            return nid;
        }

        if (const auto* dre = dyn_cast<DeclRefExpr>(E)) {
            const ValueDecl* vd = dre->getDecl();
            std::string name = vd ? vd->getNameAsString() : "";
            uint32_t sym = S.intern(name);
            uint32_t nid = S.add_node(NK_Identifier, flags, sym, ty_sym, sp);
            S.edges_ast.emplace_back(parent_ast, nid);

            if (vd) {
                auto it = decl_nodes.find(vd);
                if (it != decl_nodes.end()) S.edges_df.emplace_back(it->second, nid);
                if (const auto* var = dyn_cast<VarDecl>(vd)) {
                    if (var->hasGlobalStorage() && !var->getType().isConstQualified()) {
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
            uint32_t sym = S.intern(extract_expr_symbol(ase->getBase()));
            uint32_t nid = S.add_node(NK_ArraySubscript, flags, sym, ty_sym, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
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
            if (const auto* sl = dyn_cast<StringLiteral>(E)) lit_s = sl->getString().str();
            uint32_t nid = S.add_node(NK_Literal, flags, S.intern(lit_s), ty_sym, sp);
            S.edges_ast.emplace_back(parent_ast, nid);
            return nid;
        }

        if (const auto* co = dyn_cast<ConditionalOperator>(E)) {
            std::vector<std::string> tn, en, tb, eb;
            collect_cond_guards(co->getCond(), parent_ast, tn, en, tb, eb);
            visit_expr(co->getCond(), parent_ast, false);
            auto saved_null = active_null_guards;
            auto saved_bounds = active_bounds_guards;
            for (const auto& g : tn) active_null_guards.insert(g);
            for (const auto& g : tb) active_bounds_guards.insert(g);
            visit_expr(co->getTrueExpr(), parent_ast, false);
            active_null_guards = saved_null;
            active_bounds_guards = saved_bounds;
            for (const auto& g : en) active_null_guards.insert(g);
            for (const auto& g : eb) active_bounds_guards.insert(g);
            uint32_t res = visit_expr(co->getFalseExpr(), parent_ast, false);
            active_null_guards = std::move(saved_null);
            active_bounds_guards = std::move(saved_bounds);
            return res;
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
        if (!D || D->isImplicit()) return SYM_NONE;
        if (is_system_loc(D->getLocation())) return SYM_NONE;

        uint8_t flags = NF_NONE;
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
                } else if (isa<CXXMethodDecl>(sub)) {
                    visit_decl(sub, nid);
                }
            }
            return nid;
        }

        if (const auto* fd = dyn_cast<FunctionDecl>(D)) {
            if (!SM.isInMainFile(SM.getExpansionLoc(fd->getLocation()))) {
                return SYM_NONE;
            }
            bool is_method = isa<CXXMethodDecl>(fd);
            bool is_static_fn = (fd->getStorageClass() == SC_Static);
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
            emit_usr(nid, fd, scoped_fn, is_static_fn);

            if ((flags & NF_IS_DEFINITION) || func_nodes.find(qname) == func_nodes.end()) {
                func_nodes[qname] = nid;
            }

            if (const auto* md = dyn_cast<CXXMethodDecl>(fd)) {
                for (const CXXMethodDecl* base_m : md->overridden_methods()) {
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
                }
            }

            uint32_t saved_fn = current_fn;
            std::string saved_fn_name = std::move(current_fn_name);
            auto saved_null = active_null_guards;
            auto saved_bounds = active_bounds_guards;
            auto saved_mul = active_mul_factors;
            current_fn = nid;
            current_fn_name = scoped_fn;
            active_null_guards.clear();
            active_bounds_guards.clear();
            active_mul_factors.clear();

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
                emit_usr(pnid, p, scoped_fn + "::" + p->getNameAsString(), false);
            }
            if (fd->hasBody()) {
                visit_stmt(fd->getBody(), nid, {nid}, SYM_NONE);
            }
            current_fn = saved_fn;
            current_fn_name = std::move(saved_fn_name);
            active_null_guards = std::move(saved_null);
            active_bounds_guards = std::move(saved_bounds);
            active_mul_factors = std::move(saved_mul);
            return nid;
        }

        if (const auto* vd = dyn_cast<VarDecl>(D)) {
            if (current_fn == SYM_NONE && !SM.isInMainFile(SM.getExpansionLoc(vd->getLocation()))) {
                return SYM_NONE;
            }
            if (vd->hasGlobalStorage()) flags |= NF_IS_GLOBAL;
            bool is_static_var = (vd->getStorageClass() == SC_Static);
            if (is_static_var) flags |= NF_IS_STATIC;
            if (vd->getType().isConstQualified()) flags |= NF_IS_CONST;
            if (vd->hasInit()) flags |= NF_IS_DEFINITION;

            std::string vname = vd->getNameAsString();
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
                    int64_t total_bytes = static_cast<int64_t>(cat->getSize().getZExtValue() * elem_bytes);
                    GuardMeta gm{total_bytes, nid, current_fn, sym, SYM_NONE, 5, 0, {}};
                    S.guard_metas.push_back(gm);
                }
            }

            if (const Expr* init = vd->getInit()) {
                const Expr* stripped = init->IgnoreParenImpCasts();
                if (const auto* ile = dyn_cast<InitListExpr>(stripped)) {
                    extract_init_list(sym, nid, ile, -1, -1, 0);
                } else {
                    std::string fn_name;
                    if (is_func_ref(init, fn_name)) {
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
                    if (ak != AK_None) {
                        const char* prefix = (ak == AK_CppNew) ? "cppnew@" : "heap@";
                        PtrConstraint pc{nid, current_fn, sym,
                            S.intern(std::string(prefix) + std::to_string(S.tu_file_id) + ":" + std::to_string(sp.start_byte)),
                            SYM_NONE, 4, {}};
                        S.ptr_constraints.push_back(pc);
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
            Span{S.tu_file_id, 0, 0}
        );
        for (const Decl* D : TU->decls()) {
            visit_decl(D, tu_node);
        }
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
            !out.good()) {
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

    auto action = std::make_unique<CpgFrontendAction>(shard);
    bool ok = tooling::runToolOnCodeWithArgs(std::move(action), code, clang_args, source_file);
    if (!ok) {
        std::cerr << "Warning: Clang reported parse/compile errors for: " << source_file << "\n";
        if (shard.node_kind.empty()) {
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
            if (rc != 0) return rc;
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
