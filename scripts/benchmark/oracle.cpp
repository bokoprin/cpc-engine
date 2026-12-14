// Project-relative expansion offsets, independently collected from Clang's AST.
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Mangle.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Frontend/FrontendActions.h"
#include "clang/Index/USRGeneration.h"
#include "clang/Tooling/CompilationDatabase.h"
#include "clang/Tooling/Tooling.h"
#include <filesystem>
#include <iostream>
using namespace clang;
namespace fs = std::filesystem;

static fs::path root;
static bool contexts = false;
static bool symbols = false;
static bool dispatchKinds = false;
static bool invalid = false;
struct Visitor : RecursiveASTVisitor<Visitor> {
  SourceManager &sm;
  std::string tu;
  std::string path(SourceLocation loc) {
    auto name = sm.getFilename(loc);
    if (name.empty())
      return {};
    auto rel = fs::weakly_canonical(name.str()).lexically_relative(root);
    if (rel.empty() || *rel.begin() == "..")
      return {};
    return rel.generic_string();
  }
  explicit Visitor(SourceManager &s) : sm(s) {
    tu = path(sm.getLocForStartOfFile(sm.getMainFileID()));
    if (tu.empty())
      invalid = true;
    std::cout << "tu\t" << tu << '\n';
  }
  bool shouldVisitTemplateInstantiations() const { return true; }
  bool emit(SourceLocation b, const char *kind, FunctionDecl *f) {
    auto loc = sm.getExpansionLoc(b);
    if (!loc.isValid() || sm.isInSystemHeader(loc))
      return true;
    auto file = path(loc);
    if (file.empty())
      return true;
    llvm::SmallString<128> usr;
    if (index::generateUSRForDecl(f->getCanonicalDecl(), usr) || usr.empty()) {
      std::cerr << "Missing USR in " << file << ":"
                << sm.getExpansionLineNumber(loc) << "\n";
      invalid = true;
      return true;
    }
    if (f->getDescribedFunctionTemplate() || (isa<CXXMethodDecl>(f) && cast<CXXMethodDecl>(f)->getParent()->isLambda())) {
      auto t = sm.getExpansionLoc(f->getCanonicalDecl()->getLocation());
      if (t.isValid()) {
        usr += "#" + path(t) + "@" + std::to_string(sm.getFileOffset(t));
      }
    }
    std::cout << kind << "\t" << file << "\t" << sm.getFileOffset(loc) << "\t"
              << (f->isExternallyVisible() ? "" : tu) << "\t" << usr.str().str()
              << "\n";
    return true;
  }
  bool TraverseUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr *e) {
    if (e->getKind() == UETT_SizeOf && !e->isArgumentType() &&
        !e->getArgumentExpr()->getType()->isVariablyModifiedType()) return true;
    return RecursiveASTVisitor<Visitor>::TraverseUnaryExprOrTypeTraitExpr(e);
  }
  bool VisitLambdaExpr(LambdaExpr *e) {
    auto *op = e->getCallOperator();
    if (!symbols && !dispatchKinds && op && op->doesThisDeclarationHaveABody())
      return emit(op->getBeginLoc(), "def", op);
    return true;
  }
  unsigned templateDepth = 0;
  bool generated = false;
  bool TraverseTemplateArgumentLoc(const TemplateArgumentLoc &arg) {
    ++templateDepth;
    bool ok = RecursiveASTVisitor<Visitor>::TraverseTemplateArgumentLoc(arg);
    --templateDepth;
    return ok;
  }
  bool VisitFunctionDecl(FunctionDecl *f) {
    if (dispatchKinds) return true;
    if (symbols) {
      if (f->isImplicit() || !f->doesThisDeclarationHaveABody() ||
          f->isDependentContext() || isa<CXXConstructorDecl>(f) ||
          f->isInvalidDecl())
        return true;
      auto loc = sm.getExpansionLoc(f->getBeginLoc());
      if (loc.isInvalid() || sm.isInSystemHeader(loc)) return true;
      auto file = path(loc);
      if (file.empty()) return true;
      std::unique_ptr<MangleContext> mc(f->getASTContext().createMangleContext());
      auto output = [&](GlobalDecl decl) {
        std::string name;
        llvm::raw_string_ostream out(name);
        if (mc->shouldMangleDeclName(f)) mc->mangleName(decl, out);
        else out << f->getNameAsString();
        std::cout << "symbol\t" << file << "\t" << sm.getFileOffset(loc)
                  << "\t" << sm.getExpansionLineNumber(loc) << "\t" << out.str() << '\n';
      };
      if (auto *dtor = dyn_cast<CXXDestructorDecl>(f)) {
        output(GlobalDecl(dtor, Dtor_Base));
        output(GlobalDecl(dtor, Dtor_Complete));
        if (dtor->isVirtual()) output(GlobalDecl(dtor, Dtor_Deleting));
      } else {
        output(GlobalDecl(f));
      }
      return true;
    }
    if (contexts && !generated && f->isDefaulted() &&
        f->doesThisDeclarationHaveABody() && f->getBody()) {
      generated = true;
      bool ok = TraverseStmt(f->getBody());
      generated = false;
      if (!ok) return false;
    }
    if (!f->isImplicit() && f->doesThisDeclarationHaveABody())
      return emit(f->getBeginLoc(), "def", f);
    return true;
  }
  bool TraverseDecltypeTypeLoc(DecltypeTypeLoc){ return true; }
  bool TraverseDecltypeType(DecltypeType*){ return true; }
  // Describe the expression only. A parameter can receive both local and
  // external targets. This does not determine its legal target set.
  static const char *dispatchKind(CallExpr *c) {
    if (auto *f = c->getDirectCallee()) {
      auto *m = dyn_cast<CXXMethodDecl>(f);
      return m && m->isVirtual() ? "virtual" : "direct";
    }
    const Expr *e = c->getCallee()->IgnoreParenImpCasts();
    if (e->isTypeDependent() || c->isTypeDependent() ||
        isa<OverloadExpr, CXXDependentScopeMemberExpr, DependentScopeDeclRefExpr>(e))
      return "dependent";
    if (auto *u = dyn_cast<UnaryOperator>(e); u && u->getOpcode() == UO_Deref)
      e = u->getSubExpr()->IgnoreParenImpCasts();
    if (auto *r = dyn_cast<DeclRefExpr>(e)) {
      if (isa<ParmVarDecl>(r->getDecl())) return "parameter";
      if (auto *v = dyn_cast<VarDecl>(r->getDecl()))
        return v->hasGlobalStorage() ? "static_storage" : "local";
    }
    if (isa<MemberExpr>(e)) return "member";
    if (isa<ArraySubscriptExpr>(e)) return "index";
    return "expression";
  }
  bool VisitCallExpr(CallExpr *c) {
    if (dispatchKinds) {
      auto loc = sm.getExpansionLoc(c->getBeginLoc());
      if (loc.isInvalid() || sm.isInSystemHeader(loc)) return true;
      auto file = path(loc);
      if (file.empty()) return true;
      std::cout << "kind\t" << file << "\t" << sm.getFileOffset(loc)
                << "\t" << dispatchKind(c) << '\n';
      return true;
    }
    auto f = c->getDirectCallee();
    auto m = dyn_cast_or_null<CXXMethodDecl>(f);
    if (symbols) {
      if (f && !(m && m->isVirtual())) return true;
      auto loc = sm.getExpansionLoc(c->getBeginLoc());
      if (loc.isInvalid() || sm.isInSystemHeader(loc)) return true;
      auto file = path(loc);
      if (file.empty()) return true;
      auto expr = sm.getExpansionLoc(c->getExprLoc());
      std::cout << "site\t" << file << "\t" << sm.getFileOffset(loc)
                << "\t" << sm.getExpansionLineNumber(loc) << "\t"
                << sm.getExpansionColumnNumber(expr) << '\n';
      return true;
    }
    if (!f || (m && m->isVirtual()))
      return true;
    const char *kind = "call";
    if (contexts) {
      if (templateDepth) kind = "template";
      else if (generated) kind = "defaulted";
      else return true;
    }
    return emit(c->getSourceRange().getBegin(), kind, f);
  }
};
struct Consumer : ASTConsumer {
  void HandleTranslationUnit(ASTContext &c) override {
    Visitor v(c.getSourceManager());
    v.TraverseDecl(c.getTranslationUnitDecl());
  }
};
struct Action : ASTFrontendAction {
  std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &,
                                                 llvm::StringRef) override {
    return std::make_unique<Consumer>();
  }
};
int main(int argc, char **argv) {
  contexts = argc == 3 && std::string(argv[2]) == "--contexts";
  symbols = argc == 3 && std::string(argv[2]) == "--symbols";
  dispatchKinds = argc == 3 && std::string(argv[2]) == "--dispatch-kinds";
  if (argc != 2 && !contexts && !symbols && !dispatchKinds)
    return 2;
  root = fs::canonical(argv[1]);
  std::string err;
  auto db = tooling::CompilationDatabase::loadFromDirectory(root.string(), err);
  if (!db || db->getAllFiles().empty()) {
    std::cerr << err;
    return 1;
  }
  tooling::ClangTool t(*db, db->getAllFiles());
  int rc = t.run(tooling::newFrontendActionFactory<Action>().get());
  return rc ? rc : (invalid ? 3 : 0);
}
