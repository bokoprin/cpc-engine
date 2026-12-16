// Independent source-offset reference. Does not consume CPC nodes or names.
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Analysis/CFG.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Frontend/FrontendActions.h"
#include "clang/Tooling/CompilationDatabase.h"
#include "clang/Tooling/Tooling.h"
#include <filesystem>
#include <iostream>
#include <set>
using namespace clang;
namespace fs = std::filesystem;
static fs::path root;

struct Lifetime : RecursiveASTVisitor<Lifetime> {
    ASTContext &ctx;
    SourceManager &sm;
    explicit Lifetime(ASTContext &c) : ctx(c), sm(c.getSourceManager()) {}
    bool shouldVisitTemplateInstantiations() const { return true; }
    std::string path(SourceLocation l) {
        if (l.isInvalid() || sm.isInSystemHeader(l) || sm.getFilename(l).empty()) return {};
        auto rel = fs::weakly_canonical(sm.getFilename(l).str()).lexically_relative(root);
        if (rel.empty() || *rel.begin() == "..") return {};
        return rel.generic_string();
    }
    void edge(SourceLocation loc, const FunctionDecl *callee, const char *kind) {
        if (!callee || !callee->getDefinition()) return;
        auto from = sm.getExpansionLoc(loc);
        auto to = sm.getExpansionLoc(callee->getDefinition()->getBeginLoc());
        auto a = path(from), b = path(to);
        if (!a.empty() && !b.empty())
            std::cout << a << '\t' << sm.getFileOffset(from) << '\t' << b << '\t'
                      << sm.getFileOffset(to) << '\t' << kind << '\n';
    }
    // Follow only compiler-generated wrappers to the written definitions.
    void generated(SourceLocation loc, const FunctionDecl *fn, unsigned depth = 0) {
        if (!fn || depth > 16 || !fn->getDefinition()) return;
        if (auto *ctor = dyn_cast<CXXConstructorDecl>(fn->getDefinition())) {
            if (ctor->isUserProvided()) return edge(loc, ctor, "base-construction");
            for (auto *i : ctor->inits()) {
                auto *init = i->getInit();
                if (auto *sub = dyn_cast_or_null<CXXConstructExpr>(init ? init->IgnoreImplicit() : nullptr))
                    generated(loc, sub->getConstructor(), depth + 1);
            }
        } else if (auto *d = dyn_cast<CXXDestructorDecl>(fn->getDefinition())) {
            if (d->isUserProvided()) return edge(loc, d, "subobject-destruction");
            if (d->isTrivial() || !d->getBody()) return;
            CFG::BuildOptions options;
            options.AddImplicitDtors = true;
            auto sub = CFG::buildCFG(d, d->getBody(), &ctx, options);
            if (!sub) return;
            for (auto *block : *sub) for (auto e : *block) {
                QualType type;
                if (auto field = e.getAs<CFGMemberDtor>()) type = field->getFieldDecl()->getType();
                if (auto base = e.getAs<CFGBaseDtor>()) type = base->getBaseSpecifier()->getType();
                if (type.isNull() || type->isReferenceType()) continue;
                const auto *rd = ctx.getBaseElementType(type)->getAsCXXRecordDecl();
                if (rd && rd->hasDefinition()) generated(loc, rd->getDefinition()->getDestructor(), depth + 1);
            }
        }
    }
    bool VisitCXXConstructExpr(CXXConstructExpr *e) {
        if (!e->getConstructor()->isUserProvided()) generated(e->getBeginLoc(), e->getConstructor());
        else edge(e->getBeginLoc(), e->getConstructor(), "construct");
        return true;
    }
    bool VisitFunctionDecl(FunctionDecl *f) {
        if (!f->doesThisDeclarationHaveABody() || f->isDependentContext() || f->isInvalidDecl()
            || path(sm.getExpansionLoc(f->getLocation())).empty()) return true;
        CFG::BuildOptions opts;
        opts.AddImplicitDtors = opts.AddTemporaryDtors = true;
        auto graph = CFG::buildCFG(f, f->getBody(), &ctx, opts);
        if (!graph) return true;
        std::set<const CFGBlock*> seen;
        std::vector<const CFGBlock*> todo{&graph->getEntry()};
        while (!todo.empty()) {
            const auto *block = todo.back();
            todo.pop_back();
            if (!seen.insert(block).second) continue;
            for (auto next : block->succs())
                if (auto *target = next.getReachableBlock()) todo.push_back(target);
            for (auto el : *block) {
                if (auto d = el.getAs<CFGAutomaticObjDtor>()) {
                    if (auto *trigger = d->getTriggerStmt())
                        edge(trigger->getEndLoc(), d->getDestructorDecl(ctx), "automatic");
                } else if (auto d = el.getAs<CFGTemporaryDtor>()) {
                    auto *expr = d->getBindTemporaryExpr();
                    const auto *destructor = d->getDestructorDecl(ctx);
                    if (destructor && !destructor->isUserProvided()) generated(expr->getEndLoc(), destructor);
                    else edge(expr->getEndLoc(), destructor, "temporary");
                } else if (auto d = el.getAs<CFGDeleteDtor>()) {
                    edge(d->getDeleteExpr()->getBeginLoc(), d->getDestructorDecl(ctx), "delete");
                } else if (auto d = el.getAs<CFGMemberDtor>()) {
                    edge(f->getBody()->getEndLoc(), d->getDestructorDecl(ctx), "field");
                } else if (auto d = el.getAs<CFGBaseDtor>()) {
                    edge(f->getBody()->getEndLoc(), d->getDestructorDecl(ctx), "base");
                }
            }
        }
        return true;
    }
};
struct Consumer : ASTConsumer {
    void HandleTranslationUnit(ASTContext &c) override {
        Lifetime v(c);
        v.TraverseDecl(c.getTranslationUnitDecl());
    }
};
struct Action : ASTFrontendAction {
    std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &, llvm::StringRef) override {
        return std::make_unique<Consumer>();
    }
};
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    root = fs::canonical(argv[1]);
    std::string err;
    auto db = tooling::CompilationDatabase::loadFromDirectory(root.string(), err);
    if (!db || db->getAllFiles().empty()) { std::cerr << err; return 1; }
    tooling::ClangTool t(*db, db->getAllFiles());
    return t.run(tooling::newFrontendActionFactory<Action>().get());
}
