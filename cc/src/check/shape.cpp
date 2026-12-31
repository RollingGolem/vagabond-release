// What shows without running the program: code that does nothing, code that nothing leads to, and comments which say that
// something is not finished. None of it has to go wrong, so it is reported as -Wchecked-style, which can be switched off
// alone. Nothing is said about what a macro made, or about headers.

#include "check/exec.h"

namespace Ftl::Check {

namespace {

struct Shape {
    const Program& prog;
    const Lines& skipped;
    bool whole;
    const Facts& facts;
    Vec<Finding>& found;
    bool quiet = false;
    const Func* in = nullptr;
    UnorderedSet<u64> told;
    enum Use : u8 { Read = 1, Written = 2, Init = 4, Called = 1, Taken = 2 };
    UnorderedMap<const Var*, u8> uses;
    UnorderedMap<const Func*, u8> calls;
    UnorderedMap<const Var*, const Expr*> begins;  // what a variable gets where it is declared
    Vec<Pair<const Var*, const Var*>> passed;      // a variable, and the parameter that it is passed for
    Vec<Pair<const Var*, const Func*>> locals;
    Vec<Pair<const Var*, const Func*>> readers, writers;  // of global variables
    struct FieldUse {
        const StructDef* sd;
        u32 offset;
        u8 how = 0;
        SrcLoc at{};         // of the first time that something is stored in it
    };
    Vec<FieldUse> fields;
    UnorderedMap<u64, u32> field_at;
    UnorderedSet<const StructDef*> spread;         // somebody else can look into these
    struct Cond {
        const Stmt *s, *list;  // the condition, and the block that it stands in
        usize at;
        const Func* in = nullptr;
    };
    Vec<Cond> conds;
    const Stmt* list = nullptr;
    usize list_at = 0;
    const Stmt* next = nullptr;           // what comes after it
    Vec<const Stmt*> loops;               // around what is looked at
    UnorderedSet<const Var*> clocks;      // variables that hold the time

    bool report(int cwe, SrcLoc at, String text, Vec<Pair<SrcLoc, String>> notes = {}) {
        if (quiet || !at.line || diag_line_in_header(at.line) || macro_start_at(at)) return false;
        if (!told.insert(u64(at.line) << 32 | at.col).second) return false;
        Finding f;
        f.cwe = cwe, f.at = at, f.text = std::move(text), f.sort = Finding::Style, f.notes = std::move(notes);
        found.push_back(std::move(f));
        return true;
    }

    // ---- the text ----

    static char at_loc(SrcLoc at) {
        StringView s;
        return diag_source_line(at.line, &s) && at.col && at.col <= s.size() ? s[at.col - 1] : 0;
    }
    // The next character after at that is neither blank nor part of a comment
    static char next_char(SrcLoc at) {
        bool comment = false;
        for (u32 line = at.line; line < at.line + 200; ++line) {
            StringView s;
            if (!diag_source_line(line, &s)) return 0;
            for (usize k = line == at.line ? at.col : 0; k < s.size(); ++k) {
                bool pair = k + 1 < s.size();
                if (comment) {
                    if (s[k] == '*' && pair && s[k + 1] == '/') comment = false, ++k;
                } else if (s[k] == '/' && pair && s[k + 1] == '*') {
                    comment = true, ++k;
                } else if (s[k] == '/' && pair && s[k + 1] == '/') {
                    break;
                } else if (s[k] != ' ' && s[k] != '\t' && s[k] != '\r' && s[k] != '\f' && s[k] != '\v') {
                    return s[k];
                }
            }
        }
        return 0;
    }
    static bool first_on_line(SrcLoc at) {
        StringView s;
        return diag_source_line(at.line, &s) && s.find_first_not_of(" \t") + 1 == at.col;
    }
    // Braces with nothing in between, not even something that the preprocessor took out
    static bool hollow_block(const Stmt* s) {
        return s && s->kind == StmtKind::Block && s->is_default && s->clist().empty() && at_loc(s->loc) == '{' && next_char(s->loc) == '}';
    }
    static bool hollow(const Stmt* s) { return hollow_block(s) || (s && s->kind == StmtKind::Empty && !s->expr && at_loc(s->loc) == ';'); }

    // ---- expressions ----

    // Evaluating it changes nothing
    static bool pure(const Expr* e) {
        if (!e) return true;
        switch (e->kind) {
            case ExprKind::Assign: case ExprKind::Call: case ExprKind::PreInc: case ExprKind::PostInc: case ExprKind::Syscall:
            case ExprKind::StmtExpr: case ExprKind::InitList: case ExprKind::Desig: case ExprKind::Ovf: return false;
            default: break;
        }
        return !is_volatile(e) && pure(e->a) && pure(e->b) && pure(e->third());
    }
    static const Expr* bare(const Expr* e) {
        while (e && e->kind == ExprKind::Cast && e->a) e = e->a;
        return e;
    }

    // a[i] of an array that is a variable itself. What i is made of is looked at
    const Var* element_of(const Expr* p) {
        const Expr* at = p;
        while (at->kind == ExprKind::Cast || at->kind == ExprKind::Add || at->kind == ExprKind::Sub) at = at->a;
        if (at->kind != ExprKind::AddrOf || at->a->kind != ExprKind::Var || at->a->ty->kind != TypeKind::Array) return nullptr;
        for (; p != at; p = p->a)
            if (p->kind != ExprKind::Cast) look(p->b);
        return at->a->var;
    }
    FieldUse* field(const Expr* e) {
        const Type* t = e->a->ty;
        if (!t || !t->is_struct() || !t->sd || !t->sd->user_class || t->sd->is_union || !t->sd->bases.empty() || t->sd->tmpl) return nullptr;
        auto [it, fresh] = field_at.emplace(u64(usize(t->sd)) * 0x9e3779b97f4a7c15ull + u64(e->ival), u32(fields.size()));
        if (fresh) fields.push_back({t->sd, u32(e->ival)});
        return &fields[it->second];
    }
    // The pointer in e goes to code that is not looked at, or is taken for a pointer to something else
    void spreads(const Expr* e) {
        const Type* t = e->ty && e->ty->is_ptr() ? e->ty->base : nullptr;
        if (t && t->is_struct() && t->sd) spread.insert(t->sd);
    }
    void look(const Expr* e, bool target = false) {
        if (!e) return;
        switch (e->kind) {
            case ExprKind::Var:
                uses[e->var] |= target ? Written : Read;
                if (e->var->global && in)
                    if (auto& who = target ? writers : readers; who.empty() || who.back() != Pair<const Var*, const Func*>{e->var, in}) who.push_back({e->var, in});
                return;
            case ExprKind::Assign:
                if (e->a->kind == ExprKind::Var && e->a->var->is_temp && e->b->kind == ExprKind::Var && e->ty->is_aggregate())
                    return passed.push_back({e->b->var, e->a->var});  // the copy that a function gets
                if (e->a->kind == ExprKind::Var && calls_one(e->b, {"time"})) clocks.insert(e->a->var);
                look(e->a, true), look(e->b);
                return;
            case ExprKind::PreInc:
            case ExprKind::PostInc: look(e->a), look(e->a, true); return;
            case ExprKind::Member:
                if (FieldUse* f = field(e)) {
                    f->how |= target ? Written : Read;
                    if (target && !f->at.line && !quiet) f->at = e->loc;
                }
                if (e->a->kind == ExprKind::Member) look(e->a);
                else look(e->a, target);  // a part of it is written
                return;
            case ExprKind::Deref:
                if (const Var* array = target ? element_of(e->a) : nullptr) uses[array] |= Written;
                else look(e->a);
                return;
            case ExprKind::Cast:
                if (e->ty && e->ty->is_ptr() && e->a->ty->is_ptr() && e->ty->base != e->a->ty->base && e->a->kind != ExprKind::Call) spreads(e->a);
                break;
            case ExprKind::Call: {
                const Func* f = e->fn;
                if (!f) break;
                calls[f] |= Called;
                while (f->link) f = f->link;
                if (f->runtime && !e->args().empty() && interner().name(f->name) == "time")
                    if (const Expr* x = bare(e->args()[0]); x->kind == ExprKind::AddrOf && x->a->kind == ExprKind::Var) clocks.insert(x->a->var);
                if (!f->body && !f->runtime && !e->args().empty()) {
                    StringView n = interner().name(f->name);
                    bool turns = (n == "SystemTimeToFileTime" || n == "FileTimeToLocalFileTime") && e->args().size() == 2 && tells_time(e->args()[0]);
                    if (turns || n == "GetSystemTime" || n == "GetLocalTime" || n == "GetSystemTimeAsFileTime")
                        if (const Expr* x = bare(e->args()[turns]); x->kind == ExprKind::AddrOf && x->a->kind == ExprKind::Var) clocks.insert(x->a->var);
                }
                // a pointer can lead to a function of another file, and so can a virtual call
                bool follow = f->body && !f->runtime && (whole || !(f->dispatcher || f->dispatch_of()));
                bool gone = e->ival == 5 || e->ival == 6;  // delete
                usize n = 0;
                for (const Expr* x : e->args()) {
                    const Expr* y = bare(x);
                    if (follow && y->kind == ExprKind::Comma) look(y->a), x = y = bare(y->b);  // a copy of a struct
                    if (follow && y->kind == ExprKind::AddrOf) y = y->a;
                    if (follow && n < f->params.size() && y->kind == ExprKind::Var && !y->var->global) passed.push_back({y->var, f->params[n]});
                    else if (gone) look(y);
                    else look(x);
                    if (!follow && !gone) spreads(y);
                    ++n;
                }
                look(e->b);
                return;
            }
            case ExprKind::FuncRef:
                if (e->fn) calls[e->fn] |= Taken;
                break;
            case ExprKind::Int:
                if (e->ty && e->ty->is_ptr() && e->ival >= 4096 && e->ival < i64{1} << 47 && e->ty->base->kind != TypeKind::Func && !points_to_vol(e))
                    report(587, e->loc, "this pointer is a fixed address: what is there, if anything, differs from machine to machine and from run to run");
                return;
            default: break;
        }
        look(e->a), look(e->b), look(e->third());
        for (const Expr* x : e->args()) look(x);
        if (e->body_stmt()) visit(e->body_stmt());
    }

    // A condition that its types decide, such as int < INT_MIN
    void decided(const Expr* c) {
        if (!c || c->kind < ExprKind::Eq || c->kind > ExprKind::Ge) {
            if (c && (c->kind == ExprKind::LogAnd || c->kind == ExprKind::LogOr)) decided(c->a), decided(c->b);
            if (c && c->kind == ExprKind::LogNot) decided(c->a);
            return;
        }
        const Expr *l = c->a, *r = c->b;
        ExprKind op = c->kind;
        if (l->kind == ExprKind::Int && r->kind != ExprKind::Int) {
            std::swap(l, r);
            op = op == ExprKind::Lt ? ExprKind::Gt : op == ExprKind::Gt ? ExprKind::Lt : op == ExprKind::Le ? ExprKind::Ge : op == ExprKind::Ge ? ExprKind::Le : op;
        }
        if (!l->ty->is_integer() || l->ty->is_enum || l->kind == ExprKind::Int) return;
        int always = -1;
        if (r->kind == ExprKind::Int) {
            Rng have = type_range(l->ty);
            i128 v = math(r->ival, r->ty);
            // what it was before it was made larger to be compared
            while (l->kind == ExprKind::Cast && l->a->ty->is_integer() && !l->a->ty->is_enum) {
                Rng in = type_range(l->a->ty);
                if (in.lo < have.lo || in.hi > have.hi) break;
                have = in, l = l->a;
            }
            if (l->ty->kind == TypeKind::Bool || l->ty->bitw) return;
            // whether a long long fits a long, or a size_t: where they have other sizes it does not always
            if (l->ty->size == 8 && std::isalpha(u8(at_loc(r->loc)))) return;
            bool below = v < have.lo, above = v > have.hi, low = v == have.lo, high = v == have.hi;
            switch (op) {
                case ExprKind::Eq: always = below || above ? 0 : -1; break;
                case ExprKind::Ne: always = below || above ? 1 : -1; break;
                case ExprKind::Lt: always = above ? 1 : below || low ? 0 : -1; break;
                case ExprKind::Le: always = above || high ? 1 : below ? 0 : -1; break;
                case ExprKind::Gt: always = below ? 1 : above || high ? 0 : -1; break;
                case ExprKind::Ge: always = below || low ? 1 : above ? 0 : -1; break;
                default: break;
            }
        } else if (op == ExprKind::Eq || op == ExprKind::Ne) {
            // n == n - 1
            if (r->kind != ExprKind::Add && r->kind != ExprKind::Sub) std::swap(l, r);
            if ((r->kind == ExprKind::Add || r->kind == ExprKind::Sub) && r->b->kind == ExprKind::Int && r->b->ival != 0 && l->kind == ExprKind::Var
                && r->a->kind == ExprKind::Var && l->var == r->a->var && !is_volatile(l))
                always = op == ExprKind::Ne;
        }
        if (always < 0) return;
        report(always ? 571 : 570, c->loc, always ? "this comparison is always true: '" + Types::display(l->ty) + "' has no other values"
                                                  : "this comparison is always false: '" + Types::display(l->ty) + "' has no such values");
    }

    // ---- logic bombs ----

    static const Expr* calls_one(const Expr* e, std::initializer_list<StringView> names) {
        if (!e) return nullptr;
        if (e->kind == ExprKind::Call && e->fn && (e->fn->runtime || !e->fn->body))
            for (StringView n : names)
                if (interner().name(e->fn->name) == n) return e;
        for (const Expr* x : {e->a, e->b, e->third()})
            if (const Expr* c = calls_one(x, names)) return c;
        for (const Expr* x : e->args())
            if (const Expr* c = calls_one(x, names)) return c;
        return nullptr;
    }
    static const Expr* calls_one(const Stmt* s, std::initializer_list<StringView> names) {
        if (!s) return nullptr;
        if (const Expr* c = calls_one(s->expr, names)) return c;
        if (s->kind == StmtKind::Block)
            for (const Stmt* x : s->clist())
                if (const Expr* c = calls_one(x, names)) return c;
        return nullptr;
    }
    static bool counts(const Expr* e, const Var* v) {
        if (!e) return false;
        if ((e->kind == ExprKind::PreInc || e->kind == ExprKind::PostInc) && e->a->kind == ExprKind::Var && e->a->var == v) return true;
        if (e->kind == ExprKind::Assign && e->a->kind == ExprKind::Var && e->a->var == v && bare(e->b)->kind == ExprKind::Add) return true;
        return counts(e->a, v) || counts(e->b, v) || counts(e->third(), v);
    }
    static bool counts(const Stmt* s, const Var* v) {
        if (!s) return false;
        if (counts(s->expr, v) || counts(s->step_expr(), v) || counts(s->body, v) || counts(s->else_stmt(), v)) return true;
        if (s->kind == StmtKind::Block)
            for (const Stmt* c : s->clist())
                if (counts(c, v)) return true;
        return false;
    }
    // &t, where t holds the time
    bool tells_time(const Expr* p) const { return (p = bare(p)) && p->kind == ExprKind::AddrOf && p->a->kind == ExprKind::Var && clocks.contains(p->a->var); }
    // What a condition waits for: a number that comes up at random, a day, or the end of a count
    const char* waits_for(const Expr* c) {
        if (c->kind == ExprKind::LogAnd) {
            const char* a = waits_for(c->a);
            return a ? a : waits_for(c->b);
        }
        if (c->kind < ExprKind::Eq || c->kind > ExprKind::Ge) return nullptr;
        const Expr *x = bare(c->a), *y = bare(c->b);
        if (x->kind == ExprKind::Int) std::swap(x, y);
        if (y->kind != ExprKind::Int) return nullptr;
        if (x->kind == ExprKind::Member && x->a->ty->is_struct() && Types::str(x->a->ty) == "struct tm") return "a certain day has come";
        if (const Expr* q = y->ival ? calls_one(x, {"CompareFileTime"}) : nullptr; q && q->args().size() == 2 && (tells_time(q->args()[0]) || tells_time(q->args()[1])))
            return "a certain time has come";
        if (y->ival == 0 || y->ival == -1) return nullptr;
        if (calls_one(x, {"rand", "random"})) return "a random number has a certain value";
        if (calls_one(x, {"time"}) || (x->kind == ExprKind::Var && clocks.contains(x->var))) return "a certain time has come";
        if (x->kind == ExprKind::Var && !loops.empty() && counts(loops.back()->body, x->var)) return "a counter has reached a certain value";
        return nullptr;
    }
    // if (rand() == 20000) unlink("important");
    void bomb(const Stmt* s) {
        const char* when = waits_for(s->expr);
        if (!when) return;
        const Expr* act = calls_one(s->body, {"unlink", "remove", "rmdir", "system", "kill", "execl", "execlp", "execv", "execvp", "truncate",
                                              "_unlink", "_wunlink", "_wremove", "_wsystem", "DeleteFileA", "DeleteFileW", "WinExec"});
        if (!act || act->args().empty()) return;
        const Expr* what = bare(act->args()[0]);
        if (what->kind != ExprKind::AddrOf || what->a->kind != ExprKind::Str) return;
        report(511, act->loc, String("'") + String(interner().name(act->fn->name)) + "' of something fixed, once " + when + ": this is how a logic bomb works");
    }

    // ---- statements ----

    // Is this the question whether something went wrong?
    static bool asks_for_failure(const Expr* c) {
        c = bare(c);
        if (!c) return false;
        if (c->kind == ExprKind::LogNot) return bare(c->a)->ty->is_ptr() || asks_for_failure(c->a);
        if (c->kind == ExprKind::LogAnd || c->kind == ExprKind::LogOr) return asks_for_failure(c->a) || asks_for_failure(c->b);
        if (c->kind < ExprKind::Eq || c->kind > ExprKind::Ge) return false;
        for (const Expr* side : {c->a, c->b}) {
            const Expr *x = bare(side), *other = bare(side == c->a ? c->b : c->a);
            if (other->kind != ExprKind::Int && !(other->kind == ExprKind::Neg && other->a->kind == ExprKind::Int)) continue;
            if (x->ty->is_ptr() && c->kind == ExprKind::Eq) return true;
            if (x->kind == ExprKind::Var && interner().name(x->var->name) == "errno") return true;
            if (x->kind == ExprKind::Call && x->fn && (x->fn->runtime || x->fn->c_runtime || !x->fn->body)) return true;
            if (x->ty->is_integer() && other->kind == ExprKind::Int
                && ((other->ival == -1 && c->kind == ExprKind::Eq) || (other->ival == 0 && c->kind == ExprKind::Lt)))
                return true;
        }
        return false;
    }

    // The variables of the function that an expression changes. false: it does more than that
    static bool only_counts(const Expr* e, Vec<const Var*>& changed) {
        if (!e) return true;
        const Expr* t = e->kind == ExprKind::Assign || e->kind == ExprKind::PreInc || e->kind == ExprKind::PostInc ? e->a : nullptr;
        if (t) {
            if (t->kind != ExprKind::Var || t->var->global || t->var->addr_taken || is_volatile(t)) return false;
            changed.push_back(t->var);
            return only_counts(e->b, changed);
        }
        switch (e->kind) {
            case ExprKind::Call: case ExprKind::Syscall: case ExprKind::StmtExpr: case ExprKind::InitList: case ExprKind::Desig: return false;
            default: return !is_volatile(e) && only_counts(e->a, changed) && only_counts(e->b, changed) && only_counts(e->third(), changed);
        }
    }
    static bool reads(const Expr* e, const Vec<const Var*>& vars) {
        if (!e) return false;
        if (e->kind == ExprKind::Var) return std::find(vars.begin(), vars.end(), e->var) != vars.end();
        if (e->kind == ExprKind::Assign && e->a->kind == ExprKind::Var) return reads(e->b, vars);
        if (reads(e->a, vars) || reads(e->b, vars) || reads(e->third(), vars)) return true;
        for (const Expr* x : e->args())
            if (reads(x, vars)) return true;
        return e->body_stmt() && reads(e->body_stmt(), vars, nullptr);
    }
    static bool reads(const Stmt* s, const Vec<const Var*>& vars, const Stmt* except) {
        if (!s || s == except) return false;
        if (reads(s->init, vars, except) || reads(s->expr, vars) || reads(s->step_expr(), vars) || reads(s->body, vars, except)
            || reads(s->else_stmt(), vars, except))
            return true;
        if (s->kind != StmtKind::Switch)
            for (const Stmt* c : s->clist())
                if (reads(c, vars, except)) return true;
        return false;
    }

    void loop(const Stmt* s) {
        if (!hollow(s->body)) return;
        Vec<const Var*> changed;
        if (!s->expr || s->expr->kind == ExprKind::Int || !only_counts(s->expr, changed) || !only_counts(s->step_expr(), changed) || changed.empty()) return;
        if (reads(in->body, changed, s)) return;
        report(398, s->loc, "this loop only counts, and nobody looks at the number: it does nothing");
    }

    // case 1: break;
    void cases(const Stmt* s) {
        for (const Stmt* c : s->clist())
            if (c->is_default) return;  // then it is there to keep a value away from the default
        const Expr* v = bare(s->expr);
        if (!s->body || s->body->kind != StmtKind::Block || !v || v->ty->is_enum) return;
        const Stmt* before = nullptr;
        for (const Stmt* x : s->body->clist()) {
            bool falls = before && before->kind != StmtKind::Break && before->kind != StmtKind::Return && before->kind != StmtKind::Continue && before->kind != StmtKind::Goto;
            before = x;
            if (x->kind != StmtKind::Block || x->is_default || x->clist().size() != 2) continue;
            const Stmt *label = x->clist()[0], *does = x->clist()[1];
            before = does;
            if (label->kind == StmtKind::Case && does->kind == StmtKind::Break && !falls)
                report(398, label->loc, "nothing happens in this case, just as without it");
        }
    }

    // A label needs a statement that is not a declaration after it, and a case may have nothing to do
    bool works_next() const {
        if (!next) return false;
        StmtKind k = next->kind;
        return k == StmtKind::Expr || k == StmtKind::If || k == StmtKind::While || k == StmtKind::For || k == StmtKind::DoWhile;
    }
    void visit(const Stmt* s, const Stmt* before = nullptr, bool in_list = false) {
        if (!s) return;
        bool labelled = before && (before->kind == StmtKind::Case || before->kind == StmtKind::Label) && !works_next();
        switch (s->kind) {
            case StmtKind::Expr:
                if (s->expr && s->expr->ty && s->expr->ty->kind != TypeKind::Void && in_list && pure(s->expr)) {
                    // what a constructor does before its own code stands at its ':' or '{', and an empty class has nothing to copy
                    bool own = at_loc(s->loc) != ':' && at_loc(s->loc) != '{' && !(s->expr->ty->is_struct() && s->expr->ty->sd && s->expr->ty->sd->fields.empty());
                    if (s->expr->kind == ExprKind::Eq) report(482, s->loc, "this only compares, and nobody looks at the answer: was '=' meant?");
                    else if (own) report(398, s->loc, "nothing happens here: the value is computed and thrown away");
                }
                break;
            case StmtKind::Empty:
                if (in_list && !labelled && !s->expr && at_loc(s->loc) == ';' && first_on_line(s->loc) && at_loc({s->loc.line, s->loc.col + 1}) != ';')
                    report(398, s->loc, "this ';' stands alone and does nothing");
                return;  // what it holds is not evaluated
            case StmtKind::Block:
                // what the compiler adds to a function or a handler stands around the user's own block, and around a case and what is next to it
                if (in_list && !labelled && hollow_block(s) && (list->is_default || (before && before->kind == StmtKind::Case))) report(398, s->loc, "this block is empty");
                break;
            case StmtKind::If: {
                const Stmt* no = s->else_stmt();
                decided(s->expr);
                if (!quiet) conds.push_back({s, list, list_at, in}), bomb(s);
                if (hollow(s->body) && (!no || hollow(no))) {
                    if (asks_for_failure(s->expr)) report(390, s->loc, "this looks whether something went wrong, and then does nothing about it");
                    else if (pure(s->expr)) report(398, s->loc, "nothing depends on this condition");
                } else if (hollow_block(s->body) && !(no && no->kind == StmtKind::If)) {
                    report(398, s->body->loc, "nothing happens when the condition is true: turn it around");
                } else if (no && hollow_block(no)) {
                    report(398, no->loc, "this 'else' is empty");
                }
                break;
            }
            case StmtKind::While: case StmtKind::DoWhile: case StmtKind::For:
                decided(s->expr);
                loop(s);
                break;
            case StmtKind::Switch: cases(s); break;
            case StmtKind::Decl:
                if (s->var && !quiet) locals.push_back({s->var, in});
                break;
            default: break;
        }
        visit(s->init);
        if (const Expr* x = s->expr; s->kind == StmtKind::Decl && s->var && x && !s->var->global) {
            // the first value of a variable is not a change of it
            bool set = x->kind == ExprKind::Assign && x->a->kind == ExprKind::Var && x->a->var == s->var;
            begins[s->var] = set ? x->b : x;
            uses[s->var] |= set || x->kind == ExprKind::InitList || x->kind == ExprKind::Str ? Init : 0;
            look(set ? x->b : x);
        } else {
            look(s->expr);
        }
        look(s->step_expr());
        if (s->kind != StmtKind::Switch) {
            const Stmt* last = nullptr;
            const Stmt* outer = exchange(list, s->kind == StmtKind::Block ? s : list);
            const Stmt* outer_next = next;
            usize outer_at = list_at, k = 0, n = s->clist().size();
            for (const Stmt* c : s->clist()) {
                if (s->kind == StmtKind::Block) list_at = k;
                next = ++k < n ? s->clist()[k] : s->is_default ? nullptr : outer_next;  // a label and its statement are a block of their own
                visit(c, last, s->kind == StmtKind::Block), last = c;
            }
            list = outer, list_at = outer_at, next = outer_next;
        }
        bool loop = s->kind == StmtKind::While || s->kind == StmtKind::DoWhile || s->kind == StmtKind::For;
        if (loop) loops.push_back(s);
        visit(s->body);
        if (loop) loops.pop_back();
        visit(s->else_stmt());
    }

    // ---- functions and variables ----

    // __attribute__((unused)) and the like
    static bool marked(SrcLoc at) {
        for (u32 line = at.line > 1 ? at.line - 1 : 1; line <= at.line; ++line)
            for (const char* w : {"used", "__used__", "unused", "__unused__", "maybe_unused", "constructor", "__constructor__", "destructor", "__destructor__",
                                  "weak", "__weak__", "section", "__section__"})
                if (diag_source_find_word(line, w)) return true;
        return false;
    }
    static bool ordinary(const Func* f) {
        if (f->runtime || f->c_runtime || !f->body || f->dispatcher || f->implicit || f->defaulted || f->tmpl_inst || f->inst_depth || !f->loc.line) return false;
        for (const Type* c = f->cls; c && c->is_struct() && c->sd; c = c->sd->outer)
            if (c->sd->tmpl) return false;
        return true;
    }
    // The user's own: at that place in the user's text is that name
    static bool written_at(u32 name, SrcLoc at) {
        StringView line, n = interner().name(name);
        if (usize k = n.rfind(':'); k != StringView::npos) n.remove_prefix(k + 1);
        n = n.substr(0, n.find('.'));
        return at.line && at.col && diag_source_line(at.line, &line) && at.col <= line.size() && line.substr(at.col - 1).starts_with(n);
    }
    static String shown(u32 name) {
        String s(interner().name(name));
        return s.substr(0, s.find('.'));
    }

    static bool does_nothing(const Stmt* s) {
        if (s->kind == StmtKind::Empty) return !s->expr;
        if (s->kind != StmtKind::Block) return false;
        for (const Stmt* c : s->clist())
            if (!does_nothing(c)) return false;
        return true;
    }

    void function(const Func* f) {
        bool taken = f->id >= 0 || (calls.contains(f) && calls[f] & Taken);
        if (f == prog.main || f == prog.unit_main || taken || f->is_virtual || f->is_ctor || f->attrs & FnAttr::Weak || marked(f->loc)) return;
        StringView n = interner().name(f->method ? f->method : f->name);
        if (n.empty() || n.find('~') != StringView::npos || n.find("operator") != StringView::npos) return;
        if (f->attrs & FnAttr::Internal && !f->referenced && !f->cls) {
            report(561, f->loc, "nothing calls the function '" + shown(f->name) + "', and nothing outside of this file can");
            return;
        }
        if (calls.contains(f) && !f->cls && f->ty->base->kind == TypeKind::Void && hollow_block(f->body))
            report(398, f->loc, "the function '" + shown(f->name) + "' does nothing");
        if (f->cls || does_nothing(f->body)) return;
        for (const Var* p : f->params) {
            if (!p->name || uses.contains(p) || p->referenced) continue;
            // the parameter has no place of its own: it is the word after the function's name
            StringView n = interner().name(p->name);
            for (u32 line = f->loc.line; line < f->loc.line + 20 && line <= f->body->loc.line; ++line)
                if (u32 col = diag_source_find_word(line, n); col && (line > f->loc.line || col > f->loc.col)) {
                    report(563, {line, col}, "nobody uses the parameter '" + String(n) + "'");
                    break;
                }
        }
    }

    void unread() {
        // what is passed on is used when the function does something with its parameter
        UnorderedSet<const Var*> handed;
        for (const auto& p : passed) handed.insert(p.first);
        for (bool more = true; more;) {
            more = false;
            for (const auto& [v, p] : passed)
                if (uses.contains(p) && uses[p] && !(uses[v] & Read)) uses[v] |= Read, more = true;
        }
        for (const auto& [v, f] : locals) {
            auto u = uses.find(v);
            u8 how = u == uses.end() ? 0 : u->second;
            if (how & Read || v->is_temp || v->global || v->alias || v->at_ptr || v->in_return_slot || !v->name || is_volatile(v) || !written_at(v->name, v->loc)) continue;
            // FTLC itself warns about numbers and pointers that are never mentioned
            bool known = !how && !handed.contains(v) && (v->referenced || v->ty->is_scalar());
            // an object without members is there for its functions
            known |= v->ty->is_struct() && v->ty->sd && v->ty->sd->fields.empty();
            if (v->is_const || v->cv & Var::obj_const || known || v->ty->kind == TypeKind::Ref || marked(v->loc)) continue;
            String n = shown(v->name);
            report(563, v->loc, how ? "what is stored in '" + n + "' is never used" : "nobody uses the variable '" + n + "'");
        }
    }

    // What is stored in a private member, and nobody reads that member
    void members() {
        for (const FieldUse& f : fields) {
            if (f.how != Written || !f.at.line || spread.contains(f.sd)) continue;
            for (const Field& m : f.sd->fields) {
                if (m.offset != f.offset || !m.name || m.is_volatile || m.anon_of) continue;
                bool hidden = std::any_of(f.sd->nonpub.begin(), f.sd->nonpub.end(), [&](const auto& n) { return n.first == m.name; });
                if (hidden && written_at(m.name, f.at)) report(563, f.at, "nobody reads the member '" + shown(m.name) + "': what is stored in it is never used");
            }
        }
    }

    // Every function that reads the variable also sets it. When one relies on others to have set it, the first value is
    // there for the time before that
    bool its_own(const Var* v) const {
        return std::all_of(readers.begin(), readers.end(), [&](const auto& r) { return r.first != v || std::find(writers.begin(), writers.end(), r) != writers.end(); });
    }
    // Values that nobody looks at, on any way through the program
    void values() {
        for (const Def& d : facts.defs) {
            if (d.used || !d.at.line || (d.f ? !ordinary(d.f) || facts.partly.contains(d.f) : !facts.partly.empty())) continue;
            if (d.var && (facts.apart.contains(d.var) || facts.touched.contains(d.var))) continue;
            // when the variable is never read at all, that is what was said already
            if (auto u = uses.find(d.var); d.var && (u == uses.end() || !(u->second & Read))) continue;
            Vec<Pair<SrcLoc, String>> notes;
            if (d.over && d.over_at.line) notes.push_back({d.over_at, "something else is stored in its place here"});
            if (d.kind == Def::Stored) {
                bool ends = d.f && interner().name(d.f->name).find('~') != StringView::npos;
                // int n = f();  or  n = f();
                bool first = d.var && d.over && written_at(d.var->name, d.at) && at_loc(d.at) != '=';
                if (first) {
                    SrcLoc end = d.at;
                    end.col += u32(shown(d.var->name).size()) - 1;
                    if (next_char(end) != '=') continue;
                }
                if ((at_loc(d.at) != '=' && !first) || (ends && !d.over)) continue;
                report(563, d.at, "nobody uses the value that '" + d.name + "' gets here", std::move(notes));
            } else if (d.over && d.over_at.line && d.kind == Def::Passed) {
                report(563, d.over_at, "nobody uses the value that is passed for '" + shown(d.var->name) + "': it is replaced here");
            } else if (d.over && d.kind == Def::Initial && written_at(d.var->name, d.at) && its_own(d.var)) {
                SrcLoc end = d.at;
                end.col += u32(shown(d.var->name).size()) - 1;
                if (char c = next_char(end); c == '=' || c == '(' || c == '{') report(563, d.at, "nobody uses the value that '" + shown(d.var->name) + "' starts with", std::move(notes));
            }
        }
    }

    // ---- conditions that never change ----

    static bool same_place(const Expr* a, const Expr* b) {
        if (a->kind != b->kind || a->ival != b->ival) return false;
        if (a->kind == ExprKind::Var) return a->var == b->var;
        return (a->kind == ExprKind::Member || a->kind == ExprKind::Deref) && same_place(a->a, b->a);
    }
    // Is what e reads set right before the condition, to something that is always the same?
    bool set_before(const Expr* e, const Cond& c, int depth) {
        for (usize k = c.at; c.list && k-- > 0;) {
            const Stmt* s = c.list->clist()[k];
            if (s->kind == StmtKind::Empty) continue;
            if (s->kind == StmtKind::Decl && s->var && s->var->ty->is_scalar() && (!s->expr || pure(s->expr))) continue;
            if (s->kind != StmtKind::Expr || !s->expr || s->expr->kind != ExprKind::Assign || !pure(s->expr->b)) return false;
            const Expr* to = s->expr->a;
            if (same_place(to, e)) return fixed(s->expr->b, c, depth + 1);
            if (to->kind != ExprKind::Var && !(to->kind == ExprKind::Member && e->kind == ExprKind::Member && to->ival != e->ival)) return false;
        }
        return false;
    }
    bool fixed_var(const Var* v, const Cond& c, int depth) {
        if (is_volatile(v) || v->is_temp || v->alias || v->at_ptr || v->undefined || v->ty->kind == TypeKind::Ref) return false;
        auto u = uses.find(v);
        u8 how = u == uses.end() ? 0 : u->second;
        if (how & Written) return false;
        if (v->ty->is_scalar() && v->addr_taken) return false;
        if (v->global) return whole || v->is_const || v->cv & Var::obj_const;
        auto b = begins.find(v);
        return b != begins.end() && fixed(b->second, c, depth + 1);
    }
    // Nothing that happens while the program runs can change what e is
    bool fixed(const Expr* e, const Cond& c, int depth = 0) {
        if (!e) return true;
        if (depth > 20 || (e->loc.line && macro_start_at(e->loc))) return false;
        switch (e->kind) {
            case ExprKind::Int: case ExprKind::Float: case ExprKind::Str: return true;
            case ExprKind::Var:
                if (e->ty->kind == TypeKind::Array && !e->ty->base->is_scalar()) return false;
                return fixed_var(e->var, c, depth) || (e->ty->is_scalar() && !e->var->addr_taken && set_before(e, c, depth));
            case ExprKind::Member: return e->ty->is_scalar() && set_before(e, c, depth);
            case ExprKind::AddrOf: return e->a->ty->kind == TypeKind::Array && (e->a->kind == ExprKind::Var || e->a->kind == ExprKind::Str) && fixed(e->a, c, depth + 1);
            case ExprKind::Cast: case ExprKind::Neg: case ExprKind::BitNot: case ExprKind::LogNot: return fixed(e->a, c, depth + 1);
            case ExprKind::InitList:
                for (const Expr* x : e->args())
                    if (!fixed(x, c, depth + 1)) return false;
                return true;
            case ExprKind::Call: {
                const Func* f = e->fn;
                while (f && f->link) f = f->link;
                if (!f || f->is_virtual) return false;
                if (f->runtime || !f->body) {
                    static const StringView same[] = {"strcmp", "strncmp", "strlen", "wcscmp", "wcsncmp", "wcslen"};
                    StringView n = interner().name(f->name);
                    if (std::none_of(std::begin(same), std::end(same), [&](StringView x) { return x == n; })) return false;
                    for (const Expr* x : e->args())
                        if (!fixed(x, c, depth + 1)) return false;
                    return true;
                }
                const Stmt* b = f->body;
                while (b && b->kind == StmtKind::Block && b->clist().size() == 1) b = b->clist()[0];
                return b && b->kind == StmtKind::Return && b->expr && fixed(b->expr, Cond{nullptr, nullptr, 0}, depth + 1);
            }
            default: return e->kind >= ExprKind::Add && e->kind <= ExprKind::LogOr && fixed(e->a, c, depth + 1) && fixed(e->b, c, depth + 1);
        }
    }
    static bool has_name(const Expr* e) {
        return e && (e->kind == ExprKind::Var || e->kind == ExprKind::Call || e->kind == ExprKind::Member || has_name(e->a) || has_name(e->b));
    }
    // done = true; if (!done) { ...; done = true; }
    const Stmt* guard(const Cond& c) const {
        const Expr* x = c.s->expr;
        while (x && (x->kind == ExprKind::LogNot || x->kind == ExprKind::Cast || (x->kind >= ExprKind::Eq && x->kind <= ExprKind::Ge))) x = x->a;
        if (!x || !c.list || (x->kind != ExprKind::Var && x->kind != ExprKind::Member)) return nullptr;
        auto sets = [&](const Stmt* s) {
            const Expr* e = s->kind == StmtKind::Expr ? s->expr : nullptr;
            return e && e->kind == ExprKind::Assign && same_place(e->a, x) && bare(e->b)->kind == ExprKind::Int ? e : nullptr;
        };
        const Stmt* first = nullptr;
        for (usize k = c.at; k-- > 0 && !first;)
            if (sets(c.list->clist()[k])) first = c.list->clist()[k];
        if (!first || !c.s->body || c.s->body->kind != StmtKind::Block) return nullptr;
        for (const Stmt* s : c.s->body->clist())
            if (const Expr* e = sets(s); e && bare(e->b)->ival == bare(first->expr->b)->ival) return first;
        return nullptr;
    }
    void constant_conditions() {
        for (const Cond& c : conds) {
            auto k = facts.conds.find(c.s);
            if (k == facts.conds.end() || (k->second != 1 && k->second != 2) || !has_name(c.s->expr) || !fixed(c.s->expr, c)) continue;
            if (const Stmt* first = k->second == 1 ? guard(c) : nullptr) {
                report(665, c.s->expr->loc, "what depends on this condition never runs: the variable that says that it was done already is set right before",
                       {{first->loc, "it is set here"}});
                continue;
            }
            // code that the preprocessor left out may do that
            u32 from = c.in && c.in->body ? c.in->body->loc.line : 0, to = c.s->expr->loc.line;
            if (from && std::any_of(skipped.begin(), skipped.end(), [&](const auto& s) { return from < s.first && s.first < to; })) continue;
            report(k->second == 2 ? 571 : 570, c.s->expr->loc, k->second == 2 ? "this condition is always true: nothing changes what it looks at"
                                                                             : "this condition is always false: nothing changes what it looks at");
        }
    }

    void globals() {
        for (const Var* g : prog.globals) {
            if (!g || !g->name || g->undefined || is_volatile(g) || g->tls || !written_at(g->name, g->loc)) continue;
            auto u = uses.find(g);
            u8 how = u == uses.end() ? 0 : u->second;
            // of a constant only the value may be left, wherever it was used
            if (how & Read || g->addr_taken || g->is_const || g->cv & Var::obj_const || (!how && g->referenced) || marked(g->loc)) continue;
            String n = shown(g->name);
            if (n.starts_with("__")) continue;
            report(563, g->loc, how ? "what is stored in '" + n + "' is never used" : "nobody uses the variable '" + n + "'");
        }
    }

    // ---- comments ----

    // The word is there to be found: it is the first one of its line, or a colon or a bracket follows. Not just any word
    static bool marks(StringView text, usize at, usize n) {
        if (is_ident_char(text[at - 1]) || (at + n < text.size() && is_ident_char(text[at + n]))) return false;
        if (at + n < text.size() && (text[at + n] == ':' || text[at + n] == '(')) return true;
        for (usize k = at; k-- > 0 && text[k] != '\n';)
            if (!std::strchr(" \t/*!<-", text[k])) return false;
        return true;
    }

    // Is the password in this comment, maybe without the signs at its ends? Not when it could be any word
    static bool tells(StringView text, StringView w) {
        while (!w.empty() && !is_ident_char(w.front())) w.remove_prefix(1);
        while (!w.empty() && !is_ident_char(w.back())) w.remove_suffix(1);
        auto digit = [](char c) { return c >= '0' && c <= '9'; };
        if (w.size() < 6 || std::none_of(w.begin(), w.end(), digit) || std::all_of(w.begin(), w.end(), digit)) return false;
        for (usize p = text.find(w); p != StringView::npos; p = text.find(w, p + 1))
            if (!is_ident_char(text[p - 1]) && (p + w.size() == text.size() || !is_ident_char(text[p + w.size()]))) return true;
        return false;
    }

    void comments() {
        static const StringView words[] = {"TODO", "FIXME", "BUG", "HACK", "XXX", "LATER"};
        StringView all = diag_source_all();
        if (facts.passwords.empty() && std::none_of(std::begin(words), std::end(words), [&](StringView w) { return all.find(w) != StringView::npos; })) return;
        const char *lo = all.data(), *q = lo, *e = lo + all.size();
        u32 line = 1;
        const char* line_begin = lo;
        while (q < e) {
            char c = *q;
            if (c == '\n') {
                ++q, ++line, line_begin = q;
                continue;
            }
            if (c != '/' && c != '"' && c != '\'') {
                ++q;
                continue;
            }
            const char* t = Lit::skip_token(lo, q, e);
            if (!t || t == q) {
                ++q;
                continue;
            }
            SrcLoc at{line, u32(q - line_begin + 1)};
            StringView text(q, usize(t - q));
            auto left_out = [&] { return std::any_of(skipped.begin(), skipped.end(), [&](const auto& s) { return diag_text_line(s.first) < line && line < diag_text_line(s.second); }); };
            if (c == '/' && std::any_of(facts.passwords.begin(), facts.passwords.end(), [&](const String& w) { return tells(text, w); }) && !left_out())
                report(615, at, "this comment tells the password that the program uses: everybody who sees the source knows it");
            if (c == '/')
                for (StringView w : words) {
                    usize p = text.find(w);
                    while (p != StringView::npos && !marks(text, p, w.size())) p = text.find(w, p + 1);
                    if (p == StringView::npos) continue;
                    if (!left_out()) report(546, at, "this comment says that something here is not as it should be: '" + String(w) + "'");
                    break;
                }
            for (; q < t; ++q)
                if (*q == '\n') ++line, line_begin = q + 1;
        }
    }

    void run() {
        for (const Func* f : prog.funcs) {
            if (!f->body || f->runtime) continue;
            in = f, quiet = !ordinary(f);
            visit(f->body);
        }
        quiet = false;
        in = nullptr;
        for (const Var* g : prog.globals)
            for (const Var::Reloc& r : g->crelocs())
                if (r.target) uses[r.target] |= Read | Written;
        constant_conditions();
        unread();
        for (const Func* f : prog.funcs)
            if (ordinary(f)) function(f);
        if (whole) globals(), members(), values();
        comments();
    }
};

}

void shape(const Program& prog, const Lines& skipped, bool whole, const Facts& facts, Vec<Finding>& found) { Shape{prog, skipped, whole, facts, found}.run(); }

}
