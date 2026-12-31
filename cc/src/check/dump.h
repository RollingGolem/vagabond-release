// Development aid: prints the typed syntax tree. Only with -DFTL_CHECK_DUMP
#pragma once
#include "front/ast.h"
namespace Ftl::Check {
struct Dump {
    const Program& prog;
    static const char* kind(ExprKind k) {
        static const char* const n[] = {"Int", "Float", "Str", "Var", "FuncRef", "Neg", "BitNot", "LogNot", "Deref", "AddrOf", "Add", "Sub", "Mul",
            "Div", "Rem", "Shl", "Shr", "BitAnd", "BitOr", "BitXor", "Eq", "Ne", "Lt", "Le", "Gt", "Ge", "LogAnd", "LogOr", "Assign", "Cond", "Call",
            "Cast", "Comma", "Member", "PreInc", "PostInc", "Syscall", "Sqrt", "Fma", "FRound", "InitList", "Desig", "StmtExpr", "Ovf"};
        return n[int(k)];
    }
    static const char* kind(StmtKind k) {
        static const char* const n[] = {"Block", "Expr", "Decl", "If", "While", "DoWhile", "For", "Return", "Break", "Continue", "Switch", "Case", "Empty",
            "Try", "Goto", "Label"};
        return n[int(k)];
    }
    static String nm(u32 n) { return String(interner().name(n)); }
    static String var(const Var* v) { return nm(v->name) + "#" + cfmt("%x", unsigned(usize(v) >> 4 & 0xffff)); }
    void ex(const Expr* e, int d) const {
        if (!e) return;
        std::fprintf(stderr, "%*s%s <%s> %d:%d", d, "", kind(e->kind), Types::str(e->ty).c_str(), e->loc.line, e->loc.col);
        switch (e->kind) {
            case ExprKind::Int: std::fprintf(stderr, " %lld", (long long)e->ival); break;
            case ExprKind::Float: std::fprintf(stderr, " %g", e->fval); break;
            case ExprKind::Str: std::fprintf(stderr, " \"%.40s\"", (*prog.strings)[e->ival].c_str()); break;
            case ExprKind::Var: std::fprintf(stderr, " %s%s%s%s", var(e->var).c_str(), e->var->global ? " global" : "", e->var->alias ? (" alias " + var(e->var->alias)).c_str() : "",
                                             e->var->at_ptr ? (" at " + var(e->var->at_ptr)).c_str() : ""); break;
            case ExprKind::Call: std::fprintf(stderr, " %s%s ival=%lld%s", e->fn ? nm(e->fn->name).c_str() : "?", e->fn && e->fn->runtime ? " (rt)" : "",
                                              (long long)e->ival, e->fn && e->fn->dispatcher ? cfmt(" dispatcher fp_id=%d", e->fn->fp_id).c_str() : ""); break;
            case ExprKind::FuncRef: std::fprintf(stderr, " %s", e->fn ? nm(e->fn->name).c_str() : "?"); break;
            default: if (e->ival) std::fprintf(stderr, " ival=%lld", (long long)e->ival); break;
        }
        if (e->bit_width) std::fprintf(stderr, " bits=%d@%d", e->bit_width, e->bit_offset);
        if (e->in_union) std::fprintf(stderr, " in_union");
        if (e->lv_comma) std::fprintf(stderr, " lv_comma");
        std::fprintf(stderr, "\n");
        ex(e->a, d + 1), ex(e->b, d + 1), ex(e->third(), d + 1);
        for (const Expr* x : e->args()) ex(x, d + 1);
        if (e->body_stmt()) st(e->body_stmt(), d + 1);
    }
    void st(const Stmt* s, int d) const {
        if (!s) return;
        std::fprintf(stderr, "%*s[%s] %d:%d", d, "", kind(s->kind), s->loc.line, s->loc.col);
        if (s->kind == StmtKind::Decl && s->var) {
            const Var* v = s->var;
            std::fprintf(stderr, " %s <%s>%s%s%s%s%s", var(v).c_str(), Types::str(v->ty).c_str(), v->global ? " global" : "", v->is_temp ? " temp" : "",
                         v->alias ? (" alias " + var(v->alias)).c_str() : "", v->at_ptr ? (" at " + var(v->at_ptr)).c_str() : "", v->in_return_slot ? " retslot" : "");
            if (v->const_init) std::fprintf(stderr, " const=%lld", (long long)v->const_value);
            if (v->const_agg) std::fprintf(stderr, " const_agg");
        }
        if (s->kind == StmtKind::Case) std::fprintf(stderr, " %lld%s", (long long)s->case_value, s->is_default ? " default" : "");
        if (s->kind == StmtKind::Goto || s->kind == StmtKind::Label) std::fprintf(stderr, " %lld", (long long)s->label);
        if (s->is_default) std::fprintf(stderr, " is_default");
        std::fprintf(stderr, "\n");
        if (s->init) st(s->init, d + 1);
        ex(s->expr, d + 1);
        if (s->step_expr()) std::fprintf(stderr, "%*sstep\n", d, ""), ex(s->step_expr(), d + 1);
        if (s->kind != StmtKind::Switch) for (const Stmt* c : s->clist()) st(c, d + 1);
        st(s->body, d + 1);
        if (s->else_stmt()) std::fprintf(stderr, "%*selse\n", d, ""), st(s->else_stmt(), d + 1);
    }
    void fn(const Func* f) const {
        std::fprintf(stderr, "== %s id=%d <%s>%s%s%s%s vslot=%d", nm(f->name).c_str(), f->id, Types::str(f->ty).c_str(), f->runtime ? " runtime" : "", f->c_runtime ? " c_runtime" : "",
                     f->user_def ? " user_def" : "", f->implicit ? " implicit" : "", f->vslot);
        for (const Var* p : f->params) std::fprintf(stderr, " %s<%s>", var(p).c_str(), Types::str(p->ty).c_str());
        std::fprintf(stderr, " %d:%d\n", f->loc.line, f->loc.col);
        st(f->body, 1);
    }
    void all(const char* what) const {
        for (const Func* f : prog.funcs) {
            StringView n = interner().name(f->name);
            if (*what ? n.find(what) != StringView::npos : !f->runtime) fn(f);
        }
        if (!*what || *what == '@') for (const Var* g : prog.globals)
            if (g && !nm(g->name).starts_with("__ftl")) std::fprintf(stderr, "global %s <%s> data=%zu relocs=%zu const=%d %lld\n", var(g).c_str(), Types::str(g->ty).c_str(),
                g->cdata().size(), g->crelocs().size(), g->const_init, (long long)g->const_value);
    }
};
}
