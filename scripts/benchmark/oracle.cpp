// Project-relative expansion offsets, independently collected from Clang's AST.
#include "clang/AST/RecursiveASTVisitor.h"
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
    if (op && op->doesThisDeclarationHaveABody())
      return emit(op->getBeginLoc(), "def", op);
    return true;
  }
  bool VisitFunctionDecl(FunctionDecl *f) {
    if (!f->isImplicit() && f->doesThisDeclarationHaveABody())
      return emit(f->getBeginLoc(), "def", f);
    return true;
  }
  bool TraverseDecltypeTypeLoc(DecltypeTypeLoc){ return true; }
  bool TraverseDecltypeType(DecltypeType*){ return true; }
  bool VisitCallExpr(CallExpr *c) {
    auto f = c->getDirectCallee();
    auto m = dyn_cast_or_null<CXXMethodDecl>(f);
    if (!f || (m && m->isVirtual()))
      return true;
    return emit(c->getSourceRange().getBegin(), "call", f);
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
  if (argc != 2)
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
