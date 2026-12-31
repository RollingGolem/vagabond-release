// Expressions, statements and calls. See exec.h

#include "check/exec.h"
#include "ir/lower.h"

namespace Ftl::Check {

bool Exec::step([[maybe_unused]] SrcLoc at) {
#ifdef FTL_CHECK_DUMP
    if (!frames.empty()) ++spent[frames.back().f];
    if (at.line && halt == Halt::No) last_at = at;
#endif
    if (++steps > max_steps) return exhausted = true, end_way(), false;
    if (lib() && ++lib_steps > 60000) return halt = Halt::Library, false;
    return true;
}

// A value that was never set is used
bool Exec::use(Val& v, const Expr* e) {
    used(v);
    if (v.k != VK::Undef) return false;
    u32 w = v.why, from_when = v.origin, tied_to = v.tied;
    v = Val::unk();
    if (!w || w >= undefs.size() || undefs[w].told) return true;
    UndefAt& u = undefs[w];
    u.told = true;
    SrcLoc at = e ? e->loc : SrcLoc{};
    if (u.no_return) {
        On on(*this, from_when, tied_to);
        Notes notes;
        if (u.e && u.e->loc.line && !lib()) {
            if (u.e->loc.line != at.line) notes.push_back({at, "it is used here"});
            at = u.e->loc;
        }
        notes.push_back({u.no_return->loc, "that function is here"});
        report(758, at, "this uses the result of '" + String(interner().name(u.no_return->name)) + "', which can end without returning one", std::move(notes));
        return true;
    }
    Obj& o = obj(u.obj);
    if (o.kind == OK::Other || o.shared) return true;
    // once is enough for the same bytes
    if (!o.scalar) turn(o, u.at, u.n, BUndef, BUndef, BUnk);
    else if (o.v.k == VK::Undef) o.v = v;
    On on(*this, from_when, tied_to);
    SrcLoc from = user_loc(u.e && !lib() ? u.e->loc : at), seen;
    String n = u.e ? text(u.e) : String();
    Notes notes;
    if (at.line && !lib() && (at.line != from.line || at.col != from.col)) notes.push_back({at, "it is used here"});
    seen = blame(max(o.since, o.began), from, notes);
    if (seen.line != from.line) n.clear();
    if (o.kind == OK::Heap) notes.push_back({o.made, "the memory comes from here, with no particular contents"});
    else if (o.var && o.var->loc.line && o.var->is_temp != Var::more_args) notes.push_back({o.var->loc, "it is declared here"});
    report(457, seen, (n.empty() ? name(Val::ptr(u.obj)) : "'" + n + "'") + " is used before it was given a value", std::move(notes));
    return true;
}

// ---- places ---------------------------------------------------------------------------------------------------------

Val Exec::addr(const Expr* e) {
    if (halt != Halt::No) return {};
    auto inside = [&](Val p, const Type* t) {  // an array in a larger object ends before the object does
        if (p.k == VK::Ptr && !p.sym && t->kind == TypeKind::Array && t->size && p.i >= 0) {
            const Obj& o = obj(p.obj);
            i64 end = p.i + i64(t->size);
            if (end <= UINT32_MAX && o.size > i64(t->size)) p.blo = u32(p.i), p.bhi = u32(end), p.member = false;
        }
        return p;
    };
    switch (e->kind) {
        case ExprKind::Var: return var_addr(e->var);
        case ExprKind::Deref: {
            const Expr* outer = exchange(reached, e->a);
            Val p = eval(e->a);
            reached = outer;
            if (halt != Halt::No) return {};
            if (p.k == VK::Undef) use(p, e);
            return p;
        }
        case ExprKind::Member: {
            Val p = addr(e->a);
            if (halt != Halt::No) return {};
            if (p.k == VK::Int && p.cint()) {
                const Expr* s = e->a;
                while (s->kind == ExprKind::Member || s->kind == ExprKind::Cast || s->kind == ExprKind::Deref) s = s->a;
                bool offset = s->kind == ExprKind::Int;  // &((struct s *)0)->member is how far it is from the start
                if (p.i == 0 && e->ival && !offset) return usable(p, Acc::Read, e), Val();  // the member of nothing
                p.i += e->ival;
                return p;
            }
            if (p.k == VK::Unk && place_of(p)) p.i += e->ival;
            if (p.k != VK::Ptr) return p;
            p.i += e->ival;
            p.blo = p.bhi = 0, p.member = false;
            if (e->ty->kind == TypeKind::Array && e->a->ty->is_struct() && !e->in_union) {
                // the last member of memory from the heap may go on past its declared end
                const Obj& o = obj(p.obj);
                bool last = e->ival + i64(e->ty->size) + i64(e->a->ty->align) > i64(e->a->ty->size) && o.kind == OK::Heap;
                if (!last) return inside(p, e->ty);
            }
            return p;
        }
        case ExprKind::Comma: plain = true, eval(e->a); return addr(e->b);
        case ExprKind::Str: return Val::ptr(text_obj(e->ival, e->ty->size));
        case ExprKind::StmtExpr:
        case ExprKind::Cond:
        case ExprKind::Assign:
        case ExprKind::Call: return eval(e);
        default: return e->ty->is_aggregate() ? eval(e) : Val();
    }
}

// In a packed struct, the number that a bit-field is a part of can go on past the end of the struct
// What is read and written when a bit field of a type is
static const Type* unit_of(const Type* t) { return t->size == 1 ? Types::uchar_type : t->size == 2 ? Types::ushort_type : t->size == 4 ? Types::uint_type : Types::ulong_type; }

bool Exec::sticks_out(const Val& p, const Type* unit) {
    i64 at;
    const Obj* o = p.k == VK::Ptr ? target(p, &at) : nullptr;
    return o && o->size >= 0 && at >= 0 && at < o->size && at + i64(unit->size) > o->size;
}

// The number that a member of a union holds, and something else is stored over a part of it: what the whole of it is then
// depends on the order of the bytes and on the layout
static bool in_union(const Expr* e) {
    for (; e && e->kind == ExprKind::Member; e = e->a)
        if (e->in_union) return true;
    return false;
}

void Exec::union_store(const Val& p, const Expr* e) {
    i64 at, n = e->ty->size;
    Obj* o = p.k == VK::Ptr ? target(p, &at) : nullptr;
    if (!o || !e->ty->is_scalar()) return;
    if (o->whole && at >= o->whole_at && at + n <= o->whole_at + o->whole && n < o->whole) {
        if (!o->torn.line) o->torn = user_loc(e->loc);
    } else if (n > 1) {
        o->whole = u8(n), o->whole_at = at, o->torn = {};
    }
}

void Exec::whole_read(const Val& p, const Expr* e) {
    i64 at;
    Obj* o = p.k == VK::Ptr ? target(p, &at) : nullptr;
    if (!o || !o->torn.line || at != o->whole_at || e->ty->size != o->whole) return;
    String n = text(e);
    hint(188, o->torn, "this changes a part of " + (n.empty() ? String("a number") : "'" + n + "'") + " through another member of the union: what the whole of it is then "
                           + "depends on the order of the bytes and on where the compiler puts the members", {{user_loc(e->loc), "the whole of it is read here"}});
    o->torn = {};
}

// *(p + 2) where p is a char*, but points to an array of larger numbers
void Exec::misstep(const Val& p, const Expr* e) {
    const Expr* s = e->a;
    while (s->kind == ExprKind::Cast) s = s->a;
    if (s->kind != ExprKind::Add || s->b->kind != ExprKind::Int || !s->b->ival || s->a->kind != ExprKind::Var || p.k != VK::Ptr || p.sym || e->ty != Types::char_type) return;
    const Obj& o = obj(p.obj);
    if (!o.ty || o.ty->kind != TypeKind::Array || !o.var || p.i < 0 || p.i >= o.size) return;
    const Type* t = o.ty->elem();
    if (!t->is_integer() || t->size < 2 || p.i % t->size == 0) return;
    hint(468, s->loc.line ? s->loc : e->loc, "this moves by " + size_text(s->b->ival) + ", not by that many elements of " + name(p) + ", which have " + size_text(t->size)
                                                 + " each: it ends up in the middle of one");
}

// ---- expressions ----------------------------------------------------------------------------------------------------

Val Exec::eval(const Expr* e) {
    bool copy = exchange(plain, false);  // nobody looks at the value here
    if (halt != Halt::No || !step(e->loc)) return {};
    switch (e->kind) {
        case ExprKind::Int:
            if (e->var && e->var == prog.of_number(e->ival)) return Val::ptr(global_obj(e->var));
            return e->ty->is_float() ? Val::flt(f64(e->ival)) : Val::num(e->ival);
        case ExprKind::Float: return Val::flt(e->ty->kind == TypeKind::Float ? f64(f32(e->fval)) : e->fval);
        case ExprKind::Str: return Val::ptr(text_obj(e->ival, e->ty->size));
        case ExprKind::Var:
        case ExprKind::Deref:
        case ExprKind::Member: {
            if (e->kind == ExprKind::Member && e->bit_width) {
                Val p = addr(e), v;
                if (halt != Halt::No) return {};
                const Type* unit = unit_of(e->ty);
                if (sticks_out(p, unit)) region(p, Val::num((e->bit_offset + e->bit_width + 7) / 8), Acc::Read, e);
                else v = load(p, unit, e);
                if (halt != Halt::No) return {};
                return v.k == VK::Undef ? v : field_in(v, e, unit);
            }
            if (e->kind == ExprKind::Var && e->var->name == error_name && e->var->global) {
                if (!lib()) pending.clear();
                new_error(e->var);
            }
            Val p = addr(e);
            if (halt != Halt::No) return {};
            if (e->ty->is_aggregate()) {
                if (e->kind == ExprKind::Deref && p.k == VK::Int) usable(p, Acc::Read, e);
                return p;
            }
            Val v = load(p, e->ty, e);
            if (!copy) used(v);
            if (!lib()) {
                if (e->kind == ExprKind::Member && in_union(e)) whole_read(p, e);
                else if (e->kind == ExprKind::Deref && e->ty->size == 1) misstep(p, e);
            }
            return v;
        }
        case ExprKind::AddrOf: {
            Val p = addr(e->a);
            if (p.k == VK::Ptr) obj(p.obj).pointed = true;
            if (e->a->kind == ExprKind::Member && !e->a->in_union && e->a->ty->is_scalar() && p.k == VK::Ptr && !p.sym && p.i >= 0 && !p.bhi && !lib()) {
                i64 end = p.i + i64(e->a->ty->size);
                if (end <= UINT32_MAX) p.blo = u32(p.i), p.bhi = u32(end), p.member = true;
            }
            return p;
        }
        case ExprKind::Neg: {
            Val v = eval(e->a);
            if (halt != Halt::No) return {};
            use(v, e);
            return negate(v, e->ty, e);
        }
        case ExprKind::BitNot: {
            Val v = eval(e->a);
            if (halt != Halt::No) return {};
            use(v, e);
            if (v.k != VK::Int) return Val::unk(v.from);
            if (!v.sym) return Val::num(wrap_to(~v.i, e->ty));
            Val r = linear(v, -1, -1, e->ty, e->loc);
            r.mixed = true;
            return r;
        }
        case ExprKind::LogNot: {
            Val v = eval(e->a);
            if (halt != Halt::No) return {};
            use(v, e);
            int k = known(v, e->a->ty);
            if (k >= 0) return Val::num(!k);
            if (v.k == VK::Unk) return Val::unk(v.from);
            return derived(SOp::Not, Types::int_type, {0, 1}, true, v, e->a->ty, Val(), e->loc);
        }
        case ExprKind::Add: case ExprKind::Sub: case ExprKind::Mul: case ExprKind::Div: case ExprKind::Rem:
        case ExprKind::Shl: case ExprKind::Shr: case ExprKind::BitAnd: case ExprKind::BitOr: case ExprKind::BitXor: {
            Val a = eval(e->a);
            if (e->ty->is_ptr() && e->b->kind != ExprKind::Int) {  // the compiler makes a long of an index
                const Expr* x = e->b;
                while (x->kind == ExprKind::Mul) x = x->a;
                if (x->kind == ExprKind::Cast) no_loss = x;
            }
            Val b = eval(e->b);
            if (halt != Halt::No) return {};
            use(a, e), use(b, e);
            return arith(e->kind, a, b, e->ty, e);
        }
        case ExprKind::Eq: case ExprKind::Ne: case ExprKind::Lt: case ExprKind::Le: case ExprKind::Gt: case ExprKind::Ge: {
            look_before(e->a);
            Val a = eval(e->a);
            look_before(e->b);
            Val b = eval(e->b);
            if (halt != Halt::No) return {};
            use(a, e), use(b, e);
            Val r = compare(e->kind, a, b, e->a->ty, e);
            r.origin = older(so_since(a), so_since(b)), r.tied = rather(rather(rests_on(a), null_since(a)), rather(rests_on(b), null_since(b)));
            if (r.cint()) r.tied = rather(r.tied, rather(rules_out(a), rules_out(b)));
            return r;
        }
        case ExprKind::LogAnd:
        case ExprKind::LogOr: {
            usize open = guesses.size(), asked_so_far = made.size();
            Val r = Val::num(truth(e));
            in_macro(asked_so_far, e->loc);
            if (r.i == (e->kind == ExprKind::LogOr) && ends(e->b)) no_guess(open);
            if (guesses.size() > open) r.tied = tied(), settle(open, nullptr);
            return r;
        }
        case ExprKind::Assign: {
            Val v = eval_assign(e, copy);
            if (!copy) used(v);
            return v;
        }
        case ExprKind::Cond: {
            if (e->b->kind == ExprKind::Call && e->b->fn == prog.ubsan && prog.ubsan) {
                // a check of -fchecked, see ub_check_expr. What it looks for shows in the access that follows
                i64 how = !e->b->args().empty() ? e->b->args()[0]->ival & 0xff : 0;
                if (how == 12) return eval(e->c);
                Val v = eval(e->a);
                if (halt != Halt::No) return {};
                int k = known(v, e->a->ty);
                bool real = v.k == VK::Int && v.sym && syms[v.sym].op == SOp::Cmp && ends_real(syms[v.sym].x);
                if (k == 1 || (k < 0 && real)) report(129, e->loc, "the length of this array can be zero or negative");
                if (k == 1) return end_way(), Val();
                if (k < 0 && !assume_not0(v, e->a->ty, false)) return end_way(), Val();
                return eval(e->c);
            }
            usize open = guesses.size(), asked_so_far = made.size();
            u32 before = exchange(rests, 0), outer = exchange(since, 0);
            bool yes = truth(e->a);
            in_macro(asked_so_far, e->loc);
            u32 on = exchange(rests, before);
            bool odd = strange(exchange(since, outer));
            if (halt != Halt::No) return {};
            u32 last = stranger;
            if (ends(yes ? e->c : e->b)) no_guess(open);
            plain = copy;
            usize deep = under.size();
            if (on) under.push_back({on, frames.empty() ? 0 : frames.back().epoch});
            Val v = eval(yes ? e->b : e->c);
            under.resize(deep);
            if (stranger != last || odd) {
                if (!v.origin) v.origin = epoch;
                came_back = ++epoch;
            }
            v.tied = rather(v.tied, on);
            if (guesses.size() > open) v.tied = rather(v.tied, tied()), settle(open, nullptr);
            // dynamic_cast gives a null pointer when the object is of another class. Who does not look knows that it is not
            if (const Expr* zero = yes ? e->b : e->c; v.tied && v.zero() && e->ty->is_ptr() && zero->kind == ExprKind::Int && zero->loc.line == e->loc.line && zero->loc.col == e->loc.col) v.tied = several;
            return v;
        }
        case ExprKind::Call: return eval_call(e, copy);
        case ExprKind::Cast: return eval_cast(e, copy);
        case ExprKind::Comma:
            plain = true, eval(e->a);
            plain = copy;
            return eval(e->b);
        case ExprKind::PreInc:
        case ExprKind::PostInc: return eval_incdec(e);
        case ExprKind::Syscall: return eval_syscall(e);
        case ExprKind::Sqrt: {
            Val v = eval(e->a);
            if (halt != Halt::No) return {};
            use(v, e);
            if (v.k != VK::Flt) return Val::unk(v.from);
            if (!v.sym && v.f < 0) return fails(e->loc, {}, "there is no square root of a negative number: this gives NaN and sets errno, which nobody looks at"), Val();
            if (!v.sym) return Val::flt(std::sqrt(v.f));
            const Sym s = syms[v.sym];
            return derived_fp(SOp::FSqrt, e->ty, s.flo > 0 ? std::sqrt(s.flo) : 0, s.fhi > 0 ? std::sqrt(s.fhi) : 0, s.wide, v, e->a->ty, Val(), e->loc);
        }
        case ExprKind::Fma: {
            Src from = 0;
            for (const Expr* a : e->args()) from |= eval(a).from;
            return Val::unk(from);
        }
        case ExprKind::FRound: {
            Val v = eval(e->a);
            if (halt != Halt::No) return {};
            use(v, e);
            if (!v.cflt()) return v.k == VK::Flt ? derived_fp(SOp::FRound, e->ty, syms[v.sym].flo, syms[v.sym].fhi, syms[v.sym].wide, v, e->ty, Val(), e->loc) : Val::unk(v.from);
            int m = int(e->ival & 7);
            f64 x = v.f;
            return Val::flt(e->ival & 16 ? std::round(x) : m == 1 ? std::floor(x) : m == 2 ? std::ceil(x) : m == 3 ? std::trunc(x) : std::nearbyint(x));
        }
        case ExprKind::InitList: return {};
        case ExprKind::StmtExpr: {
            Flow f = exec(e->stmt);
            if (halt != Halt::No || f != Flow::Next) return {};
            if (!e->a) return {};
            plain = copy;
            return eval(e->a);
        }
        case ExprKind::Ovf: {
            Val a = eval(e->a), b = eval(e->b);
            if (halt != Halt::No) return {};
            if (a.k != VK::Int || b.k != VK::Int) return Val::unk(a.from | b.from);
            const Type* t = e->a->ty;
            Rng x = range(a, t), y = range(b, t), tr = type_range(t), r{0, 0};
            int op = int(e->ival & 3);
            if (op == 0) r = {x.lo + y.lo, x.hi + y.hi};
            else if (op == 1) r = {x.lo - y.hi, x.hi - y.lo};
            else {
                i128 c[4] = {x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi};
                r = {min(min(c[0], c[1]), min(c[2], c[3])), max(max(c[0], c[1]), max(c[2], c[3]))};
            }
            if (r.lo >= tr.lo && r.hi <= tr.hi) return Val::num(0);
            if (r.lo > tr.hi || r.hi < tr.lo) return Val::num(1);
            return fresh(Types::int_type, a.from | b.from, false, e->loc, 0, 1);
        }
        default: return {};
    }
}

// The question behind a number that is only the answer to one, or null
static const Expr* question_in(const Expr* e) {
    while (e->kind == ExprKind::Cast && e->ty->is_integer() && e->a->ty->is_integer()) e = e->a;
    return (e->kind >= ExprKind::Eq && e->kind <= ExprKind::Ge) || e->kind == ExprKind::LogNot || e->kind == ExprKind::LogAnd || e->kind == ExprKind::LogOr ? e : nullptr;
}

bool Exec::truth(const Expr* e) {
    if (halt != Halt::No) return false;
    // (p == 0) != (q == 0): from then on the program knows of both, or it knows that they are the same
    if (e->kind == ExprKind::Eq || e->kind == ExprKind::Ne)
        if (const Expr *a = question_in(e->a), *b = question_in(e->b); a && b) {
            const bool left = truth(a), right = truth(b);
            return halt == Halt::No && (left == right) == (e->kind == ExprKind::Eq);
        }
    switch (e->kind) {
        case ExprKind::LogAnd: case ExprKind::LogOr: {
            usize open = guesses.size(), nulls = nulled.size();
            bool left = truth(e->a);
            const usize nulls_left = nulled.size();
            if (halt != Halt::No) return false;
            if (left == (e->kind == ExprKind::LogAnd)) {
                usize deep = under.size();
                if (rests && guesses.size() == open) under.push_back({rests, frames.empty() ? 0 : frames.back().epoch});
                bool right = truth(e->b);
                under.resize(deep);
                if (halt == Halt::No && right != left) perhaps_null(nulls, nulls_left);
                return right;
            }
            // a guess decided that the rest is not looked at
            if (guesses.size() > open) tie_changes(all_changes_of(e->b), tied());
            if (known_yet(e->b) != !left) perhaps_null(nulls, nulls_left);
            return left;
        }
        case ExprKind::LogNot: {
            bool v = truth(e->a);
            return halt == Halt::No && !v;
        }
        case ExprKind::Comma: eval(e->a); return truth(e->b);
        default: {
            look_before(e);
            Val v = eval(e);
            if (halt != Halt::No) return false;
            use(v, e);
            if (e->kind != ExprKind::Int) ++asked;
            if (in_loop_test && v.cint() && !(e->kind >= ExprKind::Eq && e->kind <= ExprKind::Ge)) to_go = math(v.i, e->ty), to_go = to_go < 0 ? i128(INT64_MAX) : to_go;
            rests = rather(rests, rather(rests_on(v), null_since(v))), since = older(since, so_since(v));
            return branch(v, e->ty, e);
        }
    }
}

// What pointer was last read or stored there, if that is known without looking at it now
Val Exec::seen_at(const Expr* e) {
    if (!e->ty->is_ptr()) return {};
    while (e->kind == ExprKind::Cast && e->ty->is_ptr() && e->a->ty->is_ptr()) e = e->a;
    const Type* t = e->ty;
    i64 off = 0;
    for (; e->kind == ExprKind::Member && !e->bit_width; e = e->a) off += e->ival;
    Val p;
    if (e->kind == ExprKind::Deref) p = located(seen_at(e->a));
    else if (e->kind == ExprKind::Var && !e->var->global && !e->var->alias && !e->var->at_ptr && !e->var->in_return_slot) p = Val::ptr(local_obj(e->var));
    if (p.k != VK::Ptr || p.sym) return {};
    p.i += off;
    const Obj& o = obj(p.obj);
    if (o.scalar) return p.i ? Val() : o.v;
    if (const Spot* s = spot_at(p, t); s && s->ver == o.ver) return s->v;
    if (p.i < 0 || usize(p.i) + target_ptr_size > o.s.size() || o.s[usize(p.i)] != BSide) return {};
    u32 k;
    std::memcpy(&k, o.b.data() + p.i, 4);
    return k < o.side.size() && o.side[k].n == target_ptr_size ? o.side[k].v : Val();
}
// The answer to a question about pointers, if it is known without looking at them now: 0, 1, or -1
int Exec::known_yet(const Expr* e) {
    if (e->kind == ExprKind::Cast && e->ty->is_integer() && e->a->ty->is_integer()) return known_yet(e->a);
    const auto not_ = [](int k) { return k < 0 ? k : !k; };
    if (e->kind == ExprKind::LogNot) return not_(known_yet(e->a));
    if (e->kind == ExprKind::Eq || e->kind == ExprKind::Ne) {
        const Expr* b = e->b;
        while (b->kind == ExprKind::Cast) b = b->a;
        const Expr* a = e->a;
        while (a->kind == ExprKind::Cast && a->ty->size == target_ptr_size) a = a->a;
        if (b->kind != ExprKind::Int || b->ival || !a->ty->is_ptr()) return -1;
        const int k = known_yet(a);
        return e->kind == ExprKind::Eq ? not_(k) : k;
    }
    return e->ty->is_ptr() ? known(seen_at(e), e->ty) : -1;
}

// p == 0 && q == 0 is false: when p is not null it would be, too. So that p is null, which was only a guess, does not show
// in what the program does next, and nothing says that it can be so. p != 0 && q == 0 is no such question when q is null
void Exec::perhaps_null(usize from, usize to) {
    for (; from < to; ++from)
        for (u32 id : nulled[from])
            if (id) syms[id].r = {0, 1}, syms[id].asked = true, syms[id].tied = syms[id].bound = 0;
    if (from && from <= nulled.size() && !lib() && !made.empty() && !macro_start_at(made.back().loc)) syms[nulled[from - 1][0]].doubted = made.back().loc, syms[nulled[from - 1][0]].used_in = frames.back().id;
}

// p == q, where neither is written as a null pointer
static bool compares_two(const Expr* e) {
    while (e->kind == ExprKind::Cast || e->kind == ExprKind::LogNot) e = e->a;
    if (e->kind != ExprKind::Eq && e->kind != ExprKind::Ne) return false;
    for (const Expr* side : {e->a, e->b}) {
        while (side->kind == ExprKind::Cast) side = side->a;
        if (side->kind == ExprKind::Int || !side->ty->is_ptr()) return false;
    }
    return true;
}

// Whether it says that a pointer is null, or that it is not
bool Exec::asks_null(const Val& v) const {
    if (!v.sym) return v.nul;
    const Sym& s = syms[v.sym];
    return s.isnull || (s.op == SOp::Cmp && ((s.y.zero() && s.x.nul) || (s.x.zero() && s.y.nul)));
}

// Which answer to the question v means that there is no memory left, or -1 when it does not ask that
int Exec::poor(const Val& v) const {
    if (v.nul) return syms[v.nul].nomem ? 0 : -1;
    if (!v.sym || syms[v.sym].op != SOp::Cmp || !asks_null(v)) return -1;
    const Sym& s = syms[v.sym];
    if (!syms[s.x.nul ? s.x.nul : s.y.nul].nomem) return -1;
    return v.mul * (s.cmp == ExprKind::Eq) + v.i != 0;
}

// The number that v was counted up from, and by how much: up is left as it is when v is something else
u32 Exec::counted(Val v, i128& up) const {
    if (v.k == VK::Int && v.sym && syms[v.sym].op == SOp::Cmp) {
        const Sym& s = syms[v.sym];
        if (!s.x.cint() && !s.y.cint()) return 0;
        v = s.x.cint() ? s.y : s.x;
    }
    i128 sum = 0;
    for (int depth = 0; depth < 12 && v.k == VK::Int && v.sym && v.mul == 1; ++depth) {
        const Sym& s = syms[v.sym];
        sum += v.i;
        if (s.op != SOp::Convert || s.x.k != VK::Int || !s.x.sym) return s.op == SOp::None ? up = sum, v.sym : 0;
        v = s.x;
    }
    return 0;
}

static bool counts_down(const Expr* e) {
    while (e->kind == ExprKind::LogNot || e->kind == ExprKind::Cast || (e->kind >= ExprKind::Eq && e->kind <= ExprKind::Ge)) e = e->a;
    return e->kind == ExprKind::PreInc && e->ival < 0;
}

// n == last, where last is a variable: that something unknown is just this number may never happen. With n == 5 the program says that it does
static bool by_chance(const Expr* e, bool yes) {
    for (; e->kind == ExprKind::LogNot || e->kind == ExprKind::Cast; e = e->a) yes ^= e->kind == ExprKind::LogNot;
    if (e->kind != (yes ? ExprKind::Eq : ExprKind::Ne) || !e->a->ty->is_integer()) return false;
    for (const Expr* side : {e->a, e->b}) {
        while (side->kind == ExprKind::Cast) side = side->a;
        if (side->kind == ExprKind::Int || (side->kind == ExprKind::Var && side->var->is_const)) return false;
    }
    return true;
}

bool Exec::branch(const Val& v, const Type* t, const Expr* site) {
    int k = known(v, t);
    if (v.moot && v.nul) syms[v.nul].asked = true;
    sure = k >= 0, chosen = 0;
    if (k >= 0) return question(v.cint() ? u64(v.i) : u64(k)), k;
    if (v.sym && (v.from & (FromInput | FromRand))) {
        const Sym& s = syms[v.sym];
        sure = s.op == SOp::Cmp ? ends_real(s.x) && ends_real(s.y) : bool(s.wide), chosen = sure ? source(v) : 0;
    }
    if (!sure) last_open = epoch;
#ifdef FTL_CHECK_DUMP
    if (std::getenv("VASK")) {
        auto show = [&](auto&& self, const Val& x, int depth) -> void {
            Rng r = x.k == VK::Int ? range(x, Types::long_type) : Rng{0, 0};
            std::fprintf(stderr, "(k%d %ld*s%u+%ld nul%u from%u [%ld,%ld]", int(x.k), long(x.mul), x.sym, long(x.i), x.nul, unsigned(x.from), long(r.lo), long(r.hi));
            if (x.sym && depth < 3 && syms[x.sym].op != SOp::None) std::fprintf(stderr, " op%d", int(syms[x.sym].op)), self(self, syms[x.sym].x, depth + 1), self(self, syms[x.sym].y, depth + 1);
            std::fprintf(stderr, ")");
        };
        std::fprintf(stderr, "ask way %d at %s in %s: ", ways, diag_where(last_at).c_str(), frames.empty() ? "-" : String(interner().name(frames.back().f->name)).c_str());
        show(show, v, 0), std::fprintf(stderr, "\n");
    }
#endif
    bool guess = lost(v), yes = fork(site, poor(v));
    if (guess) guessed(site), made.back().heard = heard(v), made.back().loc = user_loc(site->loc), made.back().null = asks_null(v), two = compares_two(site);
    if (guess)
        if (const Rng was = before(v); yes ? was.one() && !was.lo : !was.has(0)) against(made.back(), v), far_fetched |= made.back().aside && !made.back().against;
    if (guess && makes_sense(v)) made.back().changed = made.back().aside = true;
    if (guess && v.sym && by_chance(site, yes)) made.back().idle = true;
#ifdef FTL_CHECK_DUMP
    trail.push_back({user_loc(site->loc), site->loc, frames.empty() ? nullptr : frames.back().f, yes});
#endif
    deduced = rests_on(v);
    // Who counts something up does not begin below zero. When it is zero after that because it did, it is no count of owners
    // that has come to its end
    i128 up = -1;
    const u32 count = guess ? counted(v, up) : 0;
    const bool counts = count && (up > 0 || (!up && counts_down(site))) && syms[count].r.hi > -up;
    if ((v.k != VK::Unk || v.nul) && !assume_not0(v, t, yes)) end_way();
    if (guess && halt == Halt::No && made.back().null && !two) {
        const u32 cmp = v.nul ? 0 : v.sym, id = v.nul ? v.nul : syms[cmp].x.nul ? syms[cmp].x.nul : syms[cmp].y.nul;
        if (const Sym& s = syms[id]; id && !s.r.hi && !s.wide && !s.nomem && !s.count) nulled.push_back({id, cmp});
    }
    if (counts && syms[count].r.hi == -up) far_fetched = true;
    two = false, deduced = 0;
    for (u32 id : answers_used) answer(id);
    return halt == Halt::No && yes;
}

void Exec::init_list(const Val& base, const Type* ty, const Expr* list) {
    const Vec<Expr*>& items = list->cargs();
    for (usize i = 0; i < items.size() && halt == Halt::No; ++i) {
        const Type* et;
        i64 off;
        const Field* fl = nullptr;
        if (ty->kind == TypeKind::Array) et = ty->base, off = i64(i) * et->size;
        else if (ty->is_struct() && ty->sd && i < ty->sd->fields.size()) fl = &ty->sd->fields[i], et = fl->ty, off = fl->offset;
        else return;
        const Expr* a = items[i];
        Val at = base;
        if (at.k == VK::Ptr) at.i += off;
        if (a->kind == ExprKind::InitList) {
            init_list(at, et, a);
        } else if (a->kind == ExprKind::Str && et->kind == TypeKind::Array) {
            u32 s = text_obj(a->ival, a->ty->size);
            copy_agg(at, Val::ptr(s), min<i64>(et->size, obj(s).size), a);
        } else if (et->is_aggregate()) {
            Val src = eval(a);
            if (halt == Halt::No && !et->empty_class()) copy_agg(at, src, et->size, a);
        } else if (fl && fl->bit_width) {
            Expr m;
            m.kind = ExprKind::Member, m.ty = fl->ty, m.bit_width = fl->bit_width, m.bit_offset = fl->bit_offset;
            Val v = eval(a);
            if (halt != Halt::No) return;
            const Type* unit = unit_of(et);
            if (sticks_out(at, unit)) {
                blur(at.obj, at.i, (fl->bit_offset + fl->bit_width + 7) / 8, v.from);
                continue;
            }
            Val old = load(at, unit, a);
            u64 mask = (~0ull >> (64 - fl->bit_width)) << fl->bit_offset;
            store(at, unit, old.cint() && v.cint() ? Val::num(wrap_to(i64((u64(old.i) & ~mask) | ((u64(v.i) << fl->bit_offset) & mask)), unit)) : Val::unk(v.from), a);
        } else {
            Val v = eval(a);
            if (halt == Halt::No) store(at, et, v, a);
        }
    }
}

static bool mentions(const Expr* e, const Var* v) {
    if (!e) return false;
    if (e->kind == ExprKind::Var) return e->var == v;
    if (mentions(e->a, v) || mentions(e->b, v) || mentions(e->third(), v)) return true;
    for (const Expr* x : e->cargs())
        if (mentions(x, v)) return true;
    return false;
}

// Whether somebody looks at the value later is worth knowing. Not of what a variable gets where it is declared, of a
// null pointer, or of x = x + 1
bool Exec::tracked(const Expr* e, const Val& v) {
    const Expr *t = e->a, *from = e->b;
    if (v.def || v.k == VK::Undef || !e->loc.line || !t->ty->is_scalar() || is_volatile(t)) return false;
    if (t->ty->is_ptr() && v.zero()) return false;
    while (from->kind == ExprKind::Cast) from = from->a;
    if (e == decl_init && (from->kind == ExprKind::Int || from->kind == ExprKind::Float || from->kind == ExprKind::Str || from->kind == ExprKind::AddrOf)) return false;
    const Expr* root = t;
    while (root->kind == ExprKind::Member || root->kind == ExprKind::Cast || root->kind == ExprKind::Deref || root->kind == ExprKind::Add) {
        if (is_volatile(root)) return false;
        if (root->kind == ExprKind::Deref && points_to_vol(root->a)) return false;
        root = root->a;
    }
    if (root->kind != ExprKind::Var || root->var->is_temp || is_volatile(root)) return false;
    return !mentions(from, root->var) || root->var->name == S_this;
}

// copy: nobody looks at the value here
Val Exec::eval_assign(const Expr* e, bool copy) {
    if (e->b->kind == ExprKind::InitList) {
        Val d = addr(e->a);
        if (halt != Halt::No) return {};
        i64 at;
        if (e->a->ty->empty_class()) return d;  // it can lie in the same place as other fields
        if (d.k == VK::Ptr && !region(d, Val::num(e->a->ty->size), Acc::Write, e)) return d;
        if (d.k == VK::Ptr && target(d, &at)) {
            Obj& o = obj(d.obj);
            changed(o);
            if (o.scalar) o.v = e->a->ty->is_float() ? Val::flt(0) : Val::num(0);
            else if (!o.opaque) set_state(o, at, e->a->ty->size, BKnown);
        }
        init_list(d, e->a->ty, e->b);
        return d;
    }
    if (e->ty->is_aggregate()) {
        Val s = eval(e->b);
        Val d = addr(e->a);
        if (halt != Halt::No) return {};
        if (!e->ty->empty_class()) copy_agg(d, s, e->ty->size, e);
        return d;
    }
    plain = true;
    Val v = eval(e->b);
    if (e->a->kind == ExprKind::Member && e->a->bit_width) {
        used(v), v.def = 0;
        Val p = addr(e->a);
        if (halt != Halt::No) return v;
        use(v, e);
        put_field(p, e->a, v, e);
        return v;
    }
    Val p = addr(e->a);
    if (halt != Halt::No) return {};
    if (!lib()) {
        if (e->a->kind == ExprKind::Var && e->a->var->name == error_name) tried.clear();
        if (auto it = def_of.find(e); it != def_of.end()) {
            if (!v.def && v.k != VK::Undef) v.def = it->second;
        } else if (tracked(e, v)) {
            const Expr* root = e->a;
            while (root->kind == ExprKind::Member) root = root->a;
            if (String n = text(e->a); !n.empty())
                v.def = new_def(e, Def::Stored, root->kind == ExprKind::Var ? root->var : nullptr, e->loc, std::move(n));
        }
        store_at = e->loc;
        if (e->a->kind == ExprKind::Member && in_union(e->a)) union_store(p, e->a);
        if (!handlers.empty()) written_under_handler(p, e->a->ty->size, e);
    }
    if (!copy && nameless(v) && e->a->ty->is_scalar()) v = with_name(v, e->a->ty, e);  // what is asked about it here is known of the variable, too
    store(p, e->a->ty, v, e->a);
    return v;
}

// What a bit field holds, when the unit that it is a part of holds whole
Val Exec::field_in(const Val& whole, const Expr* m, const Type* unit) {
    const u32 width = m->bit_width;
    const bool uns = m->ty->bit_unsigned();
    if (whole.cint()) {
        u64 x = u64(whole.i) >> m->bit_offset << (64 - width);
        return Val::num(uns ? i64(x >> (64 - width)) : i64(x) >> (64 - width));
    }
    const i128 end = i128{1} << (width - !uns);
    if (whole.k != VK::Int || width >= 63) return fresh(m->ty, whole.from, false, m->loc, uns ? 0 : -end, end - 1);
    const Type *t = Types::ulong_type, *l = Types::long_type;
    Val x = arith(ExprKind::BitAnd, arith(ExprKind::Shr, convert(whole, unit, t, m), Val::num(m->bit_offset), t, m), Val::num(i64(~0ull >> (64 - width))), t, m);
    if (!uns) x = arith(ExprKind::Sub, arith(ExprKind::BitXor, convert(x, t, l, m), Val::num(i64(end)), l, m), Val::num(i64(end)), l, m);
    x = convert(x, uns ? t : l, m->ty, m);
    x.origin = whole.origin, x.tied = rests_on(whole);
    return x;
}

// v goes into the bit field m at p
void Exec::put_field(const Val& p, const Expr* m, const Val& v, const Expr* e) {
    const Type* unit = unit_of(m->ty);
    i64 at;
    Obj* o = target(p, &at);
    if (sticks_out(p, unit)) {
        Val n = Val::num((m->bit_offset + m->bit_width + 7) / 8);
        if (region(p, n, Acc::Write, e)) blur(p.obj, at, n.i, v.from);
        return;
    }
    Val old = Val::num(0), x;
    if (p.k == VK::Unk || (o && !o->opaque && state(*o, at) != BUndef)) old = load(p, unit, e);
    if (halt != Halt::No) return;
    const u64 mask = (~0ull >> (64 - m->bit_width)) << m->bit_offset;
    const Type* t = Types::ulong_type;
    if (old.cint() && v.cint()) {
        x = Val::num(wrap_to(i64((u64(old.i) & ~mask) | ((u64(v.i) << m->bit_offset) & mask)), unit));
    } else if (old.k == VK::Int && v.k == VK::Int && !v.from) {
        Val in = arith(ExprKind::BitAnd, convert(v, Types::long_type, t, e), Val::num(i64(mask >> m->bit_offset)), t, e);
        in = arith(ExprKind::Shl, in, Val::num(m->bit_offset), t, e);
        x = convert(arith(ExprKind::BitOr, arith(ExprKind::BitAnd, convert(old, unit, t, e), Val::num(i64(~mask)), t, e), in, t, e), t, unit, e);
    } else {
        x = Val::unk(Src(v.from | old.from));
    }
    x.origin = v.origin, x.tied = rests_on(v);
    store(p, unit, x, e);
}

Val Exec::eval_incdec(const Expr* e) {
    Val p = addr(e->a);
    if (halt != Halt::No) return {};
    const Type* t = e->ty;
    if (e->a->kind == ExprKind::Member && e->a->bit_width) {
        Val old = eval(e->a);
        if (halt != Halt::No) return {};
        Val nv = old.k == VK::Int ? arith(ExprKind::Add, old, Val::num(e->ival), Types::long_type, e) : Val::unk(old.from);
        put_field(p, e->a, nv, e);
        return e->kind == ExprKind::PostInc ? old : nv.k == VK::Int ? eval(e->a) : nv;
    }
    Val old = load(p, t, e->a);
    if (halt != Halt::No) return {};
    if (use(old, e)) return store(p, t, old, e->a), old;
    old.def = 0;
    Val nv;
    if (t->is_float()) nv = arith_fp(ExprKind::Add, old, Val::flt(e->fval), t, e);
    else if (old.k == VK::Ptr) nv = arith(ExprKind::Add, old, Val::num(e->ival), Types::long_type, e);
    else if (old.k != VK::Int) nv = t->is_ptr() ? arith(ExprKind::Add, old, Val::num(e->ival), t, e) : Val::unk(old.from);
    else {
        Rng r = range(old, t), tr = type_range(t);
        r.lo += e->ival, r.hi += e->ival;
        bool certain = r.lo > tr.hi || r.hi < tr.lo;
        if ((certain || (r.hi > tr.hi && ends(old).hi) || (r.lo < tr.lo && ends(old).lo)) && t->is_integer() && t->kind != TypeKind::Bool && !lib()
            && !(is_uns(t) && (in_loop_test || old.mixed || t->size < 4 || e == counts)))
            overflow(old, Val(), r, t, e, e->ival < 0 ? "counting down" : "counting up", certain);
        if (!certain && old.sym && t->size >= 4 && !is_uns(t)) limit(old, t, tr.lo - e->ival, tr.hi - e->ival);  // from here on it did not
        nv = linear(old, 1, e->ival, t, e->loc);
        nv.from = old.from, nv.mixed = old.mixed;
    }
    nv.origin = old.origin, nv.tied = old.tied;
    store(p, t, nv, e->a);
    return e->kind == ExprKind::PreInc ? nv : old;
}

// Whether an address of something is part of a number, as in the way to the text of a string
static bool uses_address(const Expr* e) {
    if (!e) return false;
    if (e->kind == ExprKind::Cast && e->a->ty->is_ptr() && e->ty->is_integer()) return true;
    return uses_address(e->a) || uses_address(e->b);
}

Val Exec::eval_cast(const Expr* e, bool copy) {
    plain = copy && e->ty->kind != TypeKind::Void;  // (void)x says that x is meant to be unused
    Val v = eval(e->a);
    if (halt != Halt::No) return {};
    if (e->ty->kind == TypeKind::Void) return {};
    if (v.k == VK::Undef) return v;
    const Type *from = e->a->ty, *to = e->ty;
    if (to->is_ptr() && from->is_integer() && v.cint() && !lib() && !uses_address(e->a)) {
        u64 a = u64(v.i);
        if (a >= 4096 && a < 0xffffffffffff0000ull && to->base->kind != TypeKind::Func)
            hint(587, e->loc, "this pointer gets a fixed address, " + cfmt("0x%llx", static_cast<unsigned long long>(a))
                                    + ", which is only by chance the right one");
    }
    if (from->is_aggregate() || to->is_aggregate()) return v;
    if (to->is_ptr() && from->is_ptr()) {
        if (v.k == VK::Ptr && v.bhi && (to->base->is_struct() || (v.member && to->base->kind == TypeKind::Void))) v.blo = v.bhi = 0, v.member = false;
        return v;
    }
    Val r = convert(v, from, to, e);
    r.def = v.def, r.origin = v.origin, r.tied = rests_on(v);
    return r;
}

Val Exec::eval_syscall(const Expr* e) {
    Vec<Val> v;
    if (asm_kind(e) == AsmOp::ConstantP) return Val::num(0);  // only asks, without looking
    for (const Expr* a : e->args()) {
        v.push_back(eval(a));
        if (halt != Halt::No) return {};
    }
    // what is written to an atomic variable tells whoever reads it that all that was done before is done
    if (v.size() > 1 && asm_kind(e) == AsmOp::AtomicLoad && !lib_own(v[1])) ++watches, watched = v[1];
    bool meets = threads && v.size() > 1 && meeting(v[1]);
    if (meets) takes_over(v[1]), atomic = true;
    Val r = syscall_result(e, v);
    if (meets) atomic = false, hands_on(v[1]);
    return r;
}

Val Exec::syscall_result(const Expr* e, Vec<Val>& v) {
    i64 n = asm_arg(e);
    const Type* t = n == 1 ? Types::char_type : n == 2 ? Types::short_type : n == 4 ? Types::int_type : Types::long_type;
    switch (asm_kind(e)) {
        case AsmOp::AtomicLoad: return v.size() > 1 ? load(v[1], t, e) : Val();
        case AsmOp::AtomicStore:
        case AsmOp::AtomicXchg:
        case AsmOp::AtomicXadd: {
            if (v.size() < 3) return {};
            Val old = asm_kind(e) == AsmOp::AtomicStore ? Val() : load(v[1], t, e);
            Val nv = v[2];
            if (asm_kind(e) == AsmOp::AtomicXadd) nv = old.cint() && nv.cint() ? Val::num(wrap_to(i64(u64(old.i) + u64(nv.i)), t)) : Val::unk();
            store(v[1], t, nv, e);
            return old;
        }
        case AsmOp::AtomicAnd:
        case AsmOp::AtomicOr:
        case AsmOp::AtomicXor:
        case AsmOp::AtomicNand: {
            if (v.size() < 3) return {};
            Val old = load(v[1], t, e);
            AsmOp k = asm_kind(e);
            Val nv = old.k != VK::Int || v[2].k != VK::Int || k == AsmOp::AtomicNand
                ? Val::unk(old.from | v[2].from)
                : arith(k == AsmOp::AtomicAnd ? ExprKind::BitAnd : k == AsmOp::AtomicOr ? ExprKind::BitOr : ExprKind::BitXor, old, v[2], t, e);
            store(v[1], t, nv, e);
            return old;
        }
        case AsmOp::AtomicCas: {  // what is expected there, where, and what to put there if it is
            if (v.size() < 3) return {};
            Val old = load(v[1], t, e);
            bool test = exchange(in_loop_test, false);
            int same = known(compare(ExprKind::Eq, old, v[0], t, e), Types::int_type);
            in_loop_test = test;
            if (same != 0) store(v[1], t, same > 0 ? v[2] : Val::unk(), e);
            if (same < 0) escapes(v[2]);
            return old;
        }
        case AsmOp::Trap: end_way(); return {};
        case AsmOp::Pause: case AsmOp::Barrier: case AsmOp::Nop: case AsmOp::Mfence: case AsmOp::Lfence: case AsmOp::Sfence:
            return {};
        default:  // minus the number of an error, or something else
            for (const Val& p : v) havoc(p);
            return fresh(Types::long_type, 0, false, e->loc, -4095, INT64_MAX);
    }
}

// ---- calls ----------------------------------------------------------------------------------------------------------

bool Exec::set_flag(const Var* v, i64 value) {
    if (!v) return false;
    Obj& o = obj(global_obj(v));
    i64 old = o.scalar && o.v.cint() ? o.v.i : 0;
    o.scalar = true, o.v = Val::num(value);
    return old != 0;
}

// What an exception takes with it on its way out of an expression
void Exec::unwind(const Expr* cleanup) {
    if (!cleanup || cleanup->kind == ExprKind::Int) return;
    halt = Halt::No;
    Val o, t;
    if (prog.exc_obj) o = obj(global_obj(prog.exc_obj)).v;
    if (prog.exc_type) t = obj(global_obj(prog.exc_type)).v;
    set_flag(prog.exc_active, 0);
    usize outer = exchange(cleanup_in, frames.size());
    eval(cleanup);
    cleanup_in = outer;
    if (halt == Halt::Ended) return;
    halt = Halt::Thrown;
    set_flag(prog.exc_active, 1);
    if (prog.exc_obj) obj(global_obj(prog.exc_obj)).v = o;
    if (prog.exc_type) obj(global_obj(prog.exc_type)).v = t;
}

Val Exec::eval_call(const Expr* e, bool copy) {
    const Func* f = e->fn;
    if (!f) return {};
    while (f->link) f = f->link;
    // a function that is followed only gets a copy of the arguments
    bool followed = f->body && !(f->runtime && native(f).fn);
    // the compiler turns some operators into calls, and converts what they are given
    bool made_here = f->runtime && interner().name(f->name).starts_with("__ftl_");
    Vec<Val> args;
    const usize n = e->args().size(), last = n > 1 && IR::right_side_first(e) ? n - 1 : 0;
    args.resize(n);
    bool test = exchange(in_loop_test, false);
    for (usize k = 0; k < n; ++k) {
        const usize at = !last ? k : k ? k - 1 : last;
        const Expr* a = e->args()[at];
        plain = followed;
        if (made_here && a->kind == ExprKind::Cast) no_loss = a;
        args[at] = eval(a);
        if (halt != Halt::No) return plain = false, Val();
    }
    in_loop_test = test;
    Val r = call(f, args, e);
    if (halt == Halt::Thrown) unwind(e->b);
    if (halt != Halt::No) return {};
    if (!copy) used(r);
    return r;
}

#ifdef FTL_CHECK_DUMP
static void show(const Exec& x, const Val& v, int depth = 0) {
    static const char* const kinds[] = {"unk", "undef", "int", "flt", "ptr"};
    std::fprintf(stderr, "%*s%s i=%lld mul=%lld sym=%u obj=%u nul=%u from=%u origin=%u tied=%u def=%u", depth * 2, "", kinds[int(v.k)], (long long)v.i, (long long)v.mul, v.sym, v.obj,
                 v.nul, v.from, v.origin, v.tied, v.def);
    if (v.sym) std::fprintf(stderr, " [%s, %s] op=%d wide=%d from=%d", num_text(x.syms[v.sym].r.lo).c_str(), num_text(x.syms[v.sym].r.hi).c_str(), int(x.syms[v.sym].op), x.syms[v.sym].wide.lo + 2 * x.syms[v.sym].wide.hi, x.syms[v.sym].from);
    if (v.nul) std::fprintf(stderr, " nul [%s, %s]", num_text(x.syms[v.nul].r.lo).c_str(), num_text(x.syms[v.nul].r.hi).c_str());
    std::fprintf(stderr, "\n");
    if (v.k != VK::Ptr || depth > 3) return;
    const Obj& o = x.obj(v.obj);
    std::fprintf(stderr, "%*skind=%d size=%lld scalar=%d opaque=%d freed=%d ended=%d fill=%d tied=%u ", depth * 2 + 1, "", int(o.kind), (long long)o.size, o.scalar, o.opaque, o.freed, o.ended, o.fill, o.tied);
    if (o.size < 0) std::fprintf(stderr, "vsize: "), show(x, o.vsize, 0);
    if (o.scalar) return std::fprintf(stderr, "\n"), show(x, o.v, depth + 1);
    for (usize k = 0; k < min<usize>(o.s.size(), 64); ++k) std::fprintf(stderr, "%s%d:%02x", k % 8 ? " " : " | ", o.s[k], o.b[k]);
    std::fprintf(stderr, "\n");
    for (usize k = 0; k < min<usize>(o.side.size(), 20); ++k) std::fprintf(stderr, "%*s#%zu n=%d ", depth * 2 + 1, "", k, o.side[k].n), show(x, o.side[k].v, depth + 1);
}
#endif

// while (1); stops the program there, for whoever looks at it
static bool does_nothing(const Stmt* s) {
    if (!s || s->kind == StmtKind::Empty) return !s || !s->expr;
    if (s->kind == StmtKind::Expr) {  // (void)0
        const Expr* e = s->expr;
        while (e && e->kind == ExprKind::Cast) e = e->a;
        return !e || e->kind == ExprKind::Int;
    }
    if (s->kind != StmtKind::Block) return false;
    for (const Stmt* c : s->clist())
        if (!does_nothing(c)) return false;
    return true;
}

// Nothing, or return 0;
static bool does_little(const Stmt* s) {
    while (s && s->kind == StmtKind::Block && s->clist().size() == 1) s = s->clist().front();
    if (!s || s->kind != StmtKind::Return) return does_nothing(s);
    const Expr* e = s->expr;
    while (e && e->kind == ExprKind::Cast) e = e->a;
    return !e || e->kind == ExprKind::Int || e->kind == ExprKind::Float;
}

// A virtual function is found by the number that each object has for its class: a dispatcher lists the classes of which there
// are objects here, and calls that of the base class for all others. In a file that is compiled by itself it takes the function
// from the record of the class, and when that leads to one, the class is known
Val Exec::class_number() {
    const Func* f = frames.back().f;
    const Stmt* s = f->dispatch_of() && !f->body->clist().empty() ? f->body->clist().front() : nullptr;
    if (s && s->kind == StmtKind::Switch) return eval(s->expr);
    return s && s->expr && s->expr->kind == ExprKind::Call && s->expr->fn->dispatcher ? Val::num(0) : Val();
}

// Whether e is such a call for an object of which nobody knows the class. In all of a program there are no others than those
// that are listed. With only one file, the class is in another one if this function is just there for others to replace it
bool Exec::other_class(const Func* f, const Expr* e) {
    if (frames.empty() || frames.back().f->dispatch_of() != f || (one_file && !does_little(f->body))) return false;
    bool last = false;
    each_expr(frames.back().f->body->clist().back(), [&](const Expr* x) { last |= x == e; });
    return last && !class_number().cint();
}

Val Exec::call(const Func* f, Vec<Val>& args, const Expr* e) {
    while (f->link) f = f->link;
#ifdef FTL_CHECK_DUMP
    if (interner().name(f->name) == "check_show") {
        std::fprintf(stderr, "=== way %d, epoch %u\n", ways, epoch);
        for (const Val& v : args) show(*this, v);
        return Val();
    }
#endif
    if (f == prog.throw_point) {
        none_left = lib() || std::any_of(frames.begin(), frames.end(), [&](const Frame& x) { return hands_out(x.f); });
        auto guessed = [&](const Frame& x) { return std::any_of(made.begin(), made.end(), [&](const Made& m) { return m.frame == x.id; }); };
        for (threw = frames.size(); threw > 0 && !guessed(frames[threw - 1]);) --threw;
        return halt = Halt::Thrown, Val();
    }
    if (f == prog.uncaught) {
        if (!lib() && entry == start) report(248, user_loc(e->loc), "nothing catches this exception: the program is terminated");
        return end_way(), Val();
    }
    if (f == prog.ubsan) return end_way(), Val();
    if (handling && !lib()) handler_calls(e);
    if (f->runtime && !lib()) {
        no_stream(f, args, e);
        if (halt != Halt::No) return Val();
        if (res.size() > 1) after_close(f, args, e);
    }
    if (f->runtime || !f->body)
        if (Known n = native(f); n.fn) {
            if (f->is_ctor) took_flag();
            if (open)
                for (const Val& v : args) n.carries ? used(v) : look_through(v);
            Args a{e, f, args};
            if (n.asks) return same_answer(f, args, n.fn(*this, a), e->loc);
            const Val r = n.fn(*this, a);
            if (const u32 s = r.sym ? r.sym : r.nul; s && syms[s].from & FromSystem) tried.push_back(s);
            return r;
        }
    if (f->name == global_init && entry == start && f->body) return set_up(f, args, e);
    if (f->dispatcher && e)
        for (const Expr* x : e->cargs()) {
            while (x->kind == ExprKind::Cast) x = x->a;
            if (x->kind == ExprKind::Var && x->var->no_return) return end_way(), Val();
        }
    if (f->dispatcher && !f->body && f->fp_id < args.size())
        if (const Func* g = own_func(args[f->fp_id])) {
            args.erase(args.begin() + f->fp_id);
            return call(g, args, e);
        }
    if (asks_class(f) && !is_record(args[0])) return Val::num(0);
    // through a pointer that can point to any function
    if (f->dispatcher && !args.empty() && args.back().k == VK::Unk) return unknown_call(f, args, e);
    if (f->body && other_class(f, e)) return stranger = epoch, halt = Halt::Library, Val();
    if (!f->body) return unknown_call(f, args, e);
    const Vec<Val> given = f->runtime && !f->cls && !lib() ? args : Vec<Val>();
    const Val r = enter(f, args, e);
    // what a function of the C library was told to write is there. Whoever does not look at whether that worked knows that it does
    for (usize k = 0; k < given.size() && k < f->ty->params.size(); ++k)
        if (i64 at; f->ty->params[k]->is_ptr() && !(Types::pointee_cv(f->ty->params[k]) & Type::cv_const))
            if (Obj* o = target(given[k], &at); o && !o->opaque && !o->freed && !o->ended) o->scalar ? void(o->v = o->v.k == VK::Undef ? Val::unk() : o->v) : turn(*o, at, o->size < 0 ? most_bytes : o->size - at, BUndef, BUndef, BUnk);
    return r;
}

// Gives the global variables their values. In a large program that takes longer than what the program does with them, and
// only the first way has to go through it
Val Exec::set_up(const Func* f, Vec<Val>& args, const Expr* e) {
    for (const auto& r : ready) {
        const Vec<u8>& t = r->way.turns;
        if (!script || script->size() < t.size() || !std::equal(t.begin(), t.end(), script->begin())) continue;
        static_cast<OneWay&>(*this) = r->way;
        while (pool.size() < r->objs.size()) pool.push_back(std::make_unique<Obj>());
        for (usize k = 0; k < r->objs.size(); ++k) *pool[k] = r->objs[k];
        return {};
    }
    enter(f, args, e);
    if (halt == Halt::No && ready.size() < 8) {
        auto r = std::make_unique<Ready>();
        r->way = *this;
        r->objs.reserve(nobj);
        for (u32 k = 0; k < nobj; ++k) r->objs.push_back(*pool[k]);
        ready.push_back(std::move(r));
    }
    return {};
}

// The front end sets a variable before it calls the constructor of a base class, which then sees it and sets it back: also
// when nobody followed it to there
void Exec::took_flag() {
    if (const auto it = std::find_if(prog.globals.begin(), prog.globals.end(), [&](const Var* v) { return v->name == base_flag; }); it != prog.globals.end())
        if (const auto o = globals.find(*it); o != globals.end()) store(Val::ptr(o->second), (*it)->ty, Val::num(0), nullptr);
}

// How large the member is when an argument is &s.member, or -1
static i64 member_size(const Expr* call, usize k) {
    const Expr* a = k < call->cargs().size() ? call->cargs()[k] : nullptr;
    while (a && a->kind == ExprKind::Cast) a = a->a;
    return a && a->kind == ExprKind::AddrOf && a->a->kind == ExprKind::Member && !a->a->in_union && a->a->ty->kind != TypeKind::Array ? i64(a->a->ty->size) : -1;
}

Val Exec::unknown_call(const Func* f, Vec<Val>& args, const Expr* e) {
    if (f->is_ctor) took_flag();
#ifdef FTL_CHECK_DUMP
    if (const char* v = std::getenv("VUNK"); v && (!f->runtime || *v == '2')) {
        std::fprintf(stderr, "unknown: %s\n", String(interner().name(f->name)).c_str());
        if (std::getenv("VWHO")) {
            for (usize k = frames.size(); k-- > 0 && k + 6 > frames.size();) std::fprintf(stderr, "   in %s\n", String(interner().name(frames[k].f->name)).c_str());
            for (const Val& v : args) show(*this, v);
        }
    }
#endif
    if (!f->runtime || f->dispatcher) stranger = ++epoch;
    if (open && !f->runtime) look_at_all(true);
    if (!f->runtime) wild(nullptr);
    if (!f->runtime && one_file)
        for (usize k = 0; k < order.size(); ++k)
            if (others_see(order[k].first)) havoc(Val::ptr(order[k].second));
    for (usize k = 0; k < args.size(); ++k) {
        Val v = args[k];
        look_through(v);
        if (v.k == VK::Undef && !f->runtime) use(v, e);
        if (v.k == VK::Int && !f->runtime) escapes(v);  // a file can be closed there
        const Type* t = k < f->ty->params.size() ? f->ty->params[k] : nullptr;
        const bool result = !k && f->ty->base->is_aggregate();  // it goes there, also when it is a const one
        const bool changes = result || !(t && t->is_ptr() && (Types::pointee_cv(t) & Type::cv_const));
        if (v.k == VK::Ptr && changes) havoc(v, 0, member_size(e, k));
        if (v.k == VK::Unk && changes) handed_over(v, 0, member_size(e, k));
    }
    const Type* t = f->ty->base;
    if (t->is_aggregate()) return args.empty() ? Val() : args[0];
    if (f->attrs & FnAttr::NoReturn) end_way();
    u32 since = 0;
    for (const Val& v : args)
        if (!since) since = null_since(v);
    if (t->is_integer()) {
        const Val r = fresh(t, 0, false, e->loc);
        if (r.sym) syms[r.sym].heard = since;
        if (f->runtime) return r;
        if (const Answer* a = asked_before(f, args)) remember_old(r, a->v, true);
        return answered(f, args, r), r;
    }
    if (!since || !t->is_ptr()) return {};
    Val r = Val::unk();
    return r.nul = new_sym({0, 1}, Types::int_type, 0, false, e->loc), syms[r.nul].isnull = true, syms[r.nul].heard = since, r;
}

Val Exec::call_pointed(const Val& to, Vec<Val>& args, const Expr* e) {
    if (const Func* f = own_func(to)) return call(f, args, e);
    const i64 id = to.i;
    if (dispatchers.empty())
        for (const Func* f : prog.funcs)
            if (f->dispatcher && f->body) dispatchers.push_back(f);
    for (const Func* f : dispatchers)
        if (f->fp_id == args.size()) {
            // the dispatcher knows which function has this number
            const Stmt* sw = nullptr;
            for (const Stmt* s : f->body->clist())
                if (s->kind == StmtKind::Switch) sw = s;
            if (!sw) continue;
            for (const Stmt* c : sw->clist())
                if (c->kind == StmtKind::Case && !c->is_default && c->case_value == id) {
                    Vec<Val> all = args;
                    all.push_back(Val::num(id));
                    return enter(f, all, e);
                }
        }
    return {};
}

// Whether a function calls no other, and changes nothing but its own variables
bool Exec::only_itself(const Func* f) {
    for (Change c : changes_of(f->body))
        if (c.what == Change::Behind || (c.what == Change::Itself && c.var->global)) return false;
    bool r = true;
    each_expr(f->body, [&](const Expr* e) {
        const Func* g = e->kind == ExprKind::Call ? e->fn : nullptr;
        while (g && g->link) g = g->link;
        if ((e->kind == ExprKind::Call && g != f) || e->kind == ExprKind::Syscall || is_volatile(e)) r = false;
    });
    return r;
}

// f has called itself very often, at the depths in same. Can it come to an end?
void Exec::endless_calls(const Func* f, const Vec<Val>& args, const Vec<usize>& same, const Expr* e) {
    String n(interner().name(f->name));
    usize last = same.back(), before = same[same.size() - 2];
    // when nothing was decided between one call and the next, nothing ever will be
    if (frames[last].asked == asked) return void(report(674, e->loc, "'" + n + "' calls itself without end, until the stack runs out"));
    // what a list or a tree looks like is not known, but it does end
    if (!made.empty() && made.back().at > frames[last].epoch) return;
    auto param = [&](usize depth, usize k) -> const Val& { return obj(env[(depth + 1 < frames.size() ? frames[depth + 1].env_base : env_base) + k].obj).v; };
    if (frames[last].forks == forks && only_itself(f)) {
        bool again = args.size() == f->params.size();
        for (usize k = 0; again && k < args.size(); ++k) {
            const Val &now = args[k], &then = param(last, k);
            again = now.k == then.k && now.k != VK::Unk && now.i == then.i && now.f == then.f && now.obj == then.obj && now.sym == then.sym && now.mul == then.mul;
        }
        if (again) return void(report(674, e->loc, "'" + n + "' calls itself with the same values again, without end, until the stack runs out"));
    }
    if (frames[last].forks < forks)
        return void(report(674, e->loc, "'" + n + "' calls itself as often as a value says that is not known, without a limit: the stack can run out"));
    // a number that is on its way to 0, and has far to go
    for (usize k = 0; k < f->params.size() && k < args.size(); ++k) {
        const Val &now = args[k], &then = param(last, k), &once = param(before, k);
        const Type* t = f->params[k]->ty;
        if (!t->is_integer() || !now.cint() || !then.cint() || !once.cint()) continue;
        i128 at = math(now.i, t), step = at - math(then.i, t);
        if (!step || step != math(then.i, t) - math(once.i, t) || (at > 0) == (step > 0) || at / step > -1000000) continue;
        report(674, e->loc, "'" + n + "' calls itself " + num_text(-(at / step)) + " more times before '" + String(interner().name(f->params[k]->name)) + "' gets to 0: the stack runs out");
        return;
    }
}

Val Exec::enter(const Func* f, Vec<Val>& args, const Expr* e) {
    bool library = f->runtime || (lib() && f->dispatcher);
    const bool relied_on = f->ty->base->kind == TypeKind::Void || (e && e == dropped);  // whoever calls it does not ask whether it worked
    if (frames.size() >= 600 || stack_low()) {
        Vec<usize> same;
        for (usize k = 0; k < frames.size(); ++k)
            if (frames[k].f == f) same.push_back(k);
        if (same.size() > 100 && !f->runtime) endless_calls(f, args, same, e);
        end_way();
        return {};
    }
    const bool first = !unfinished.contains(f) && visited.insert(f).second;
#ifdef FTL_CHECK_DUMP
    if (f->runtime) ++entered[f];
#endif
    if (library && !lib()) lib_steps = 0;
    for (Val& v : args)
        if (!v.origin && !frames.empty()) v.origin = epoch;  // what a root gets is not from anybody that can be asked
    u64 chain = ((frames.empty() ? 0 : frames.back().chain) ^ usize(e)) * 0x9e3779b97f4a7c15ull;
    for (const Frame& c : frames)
        if (c.f == f) {
            chain = c.chain;
            break;
        }
    frames.push_back({f, e, env_base, ++frame_ids, library, nobj, steps, asked, forks, ++epoch, guesses.size(), chain, u32(syms.size())});
    usize mark = env.size();
    env_base = mark;
    bool test = exchange(in_loop_test, false);
    const Stmt* outer_seek = exchange(seek, nullptr);
    u32 outer_loop = exchange(loop_rests, 0), outer_call = exchange(call_rests, 0);
    for (usize i = 0; i < f->params.size(); ++i) {
        const Var* v = f->params[i];
        u32 id = new_obj(OK::Local, v->ty->kind == TypeKind::Ref || v->ty->is_aggregate() ? target_ptr_size : v->ty->size, v->loc, true);
        Obj& o = obj(id);
        o.ty = v->ty->is_aggregate() ? Types::ulong_type : v->ty, o.var = v, o.named = v->name != 0, o.scalar = true;
        o.v = i < args.size() ? args[i] : Val();
        if (v->written && !library && e && !o.v.def && o.v.k != VK::Undef && o.v.k != VK::Unk && v->ty->is_scalar() && v->name && !is_volatile(v))
            o.v.def = new_def(v, Def::Passed, v, f->loc, {});
        declare(v, id);
    }
    Flow fl = exec(f->body);
    if (f->runtime && !args.empty() && args[0].k == VK::Ptr && native(f).text && (halt == Halt::No)) ends_text(args[0]);
    const Type* rt = f->ty->base;
    Val r = exchange(ret, Val());
    u32 me = frames.back().id, obj0 = frames.back().obj0;
    if (halt == Halt::No) {
        if (fl != Flow::Return && rt->kind != TypeKind::Void && !rt->is_aggregate() && !library && !f->is_ctor && f != start) {
            undefs.push_back({e, 0, false, f});
            r = Val::undef(u32(undefs.size() - 1));
        }
        if (r.k == VK::Ptr && !library) {
            const Obj& o = obj(r.obj);
            if (On on(*this, 0, r.tied); o.frame == me && (o.kind == OK::Local || o.kind == OK::Stack) && !o.ended)
                report(562, ret_at.line ? ret_at : f->loc, "this returns the address of " + name(r) + ", which ends with the function",
                       {{o.made, "it is declared here"}});
        }
        if (frames.size() == 1) {
            if (f != start) escapes(r);  // to whoever calls this
            used(r), at_end(), leaks();
        }
    }
    SrcLoc gone = ret_at.line ? ret_at : f->loc;
    for (usize k = mark; k < env.size(); ++k) this->gone(env[k].obj, gone);
    if (f->uses_alloca || stack_objs)
        for (u32 k = obj0; k < nobj; ++k)
            if (Obj& o = obj(k); o.kind == OK::Stack && o.frame == me && !o.ended) this->gone(k, gone);
    bool guess = call_rests || guesses.size() > frames.back().open;
    if (guesses.size() > frames.back().open) {
        // whoever called this comes back with either answer
        u32 at = tied();
        r.tied = rather(r.tied, at);
        if (halt == Halt::No)
            for (const Val& v : args)
                if (v.k == VK::Ptr) tie(v.obj, at);
        close(frames.back().open);
    }
    if (!library && frames.size() > 1 && (halt == Halt::No || (halt == Halt::Thrown && !none_left))) lost_here(r);
    if (first && exhausted && frames.size() > 1) not_done(f);
    if (call_rests) {
        r.tied = rather(r.tied, call_rests);
        // that it returned early leaves things as they are, too
        if (halt == Halt::No) {
            Vec<Change> all;
            for (const Change& c : changes_of(f->body))
                if (c.var->global || std::find(f->params.begin(), f->params.end(), c.var) != f->params.end()) all.push_back(c);
            tie_changes(all, call_rests);
        }
    }
    // A null pointer for something that the checker does not know. Who calls this may well know that it does not happen,
    // and does not have to look
    guess |= !made.empty() && made.back().at > frames.back().epoch;
    const bool null = rt->is_ptr() && (r.zero() || (r.nul && !syms[r.nul].r.hi));
    if (heap_live && !library && frames.size() > 1 && ((guess && relied_on) || (null && call_rests & several)))
        for (usize k = 0; k < args.size(); ++k)
            if (args[k].k == VK::Ptr && keeps(f, k)) offered(args[k]);
    if ((guess || r.tied > frames.back().epoch) && null) r.tied = several;
    // it hands back what was there before. Whoever asks whether that is null asks for the null pointer that it can also return
    if (r.k == VK::Unk && r.nul && r.nul < frames.back().syms && !r.moot && !syms[r.nul].wide && gives_null(f)) r.moot = true;
    env.resize(mark);
    env_base = frames.back().env_base;
    u32 began = frames.back().epoch;
    if (r.k == VK::Ptr && !library && e && e->loc.line)
        if (Obj& o = obj(r.obj); (o.kind == OK::Heap || o.kind == OK::Stream) && o.began >= frames.back().began) o.got = e->loc;
    frames.pop_back();
    in_loop_test = test, seek = outer_seek, loop_rests = outer_loop, call_rests = outer_call;
    ret_at = {};
    if (halt == Halt::Library && (!lib() || f->dispatch_of())) {
        halt = Halt::No;
        if (f->is_ctor) took_flag();
        for (const Val& v : args) havoc(v);
        return rt->is_aggregate() && !args.empty() ? args[0] : Val();
    }
    if (halt == Halt::Thrown && f->strict_noexcept && !library) {
        bool guessed = !made.empty() && made.back().at > began;
        On on(*this, 0, guessed ? several : 0);
        report(440, f->loc, "an exception can leave '" + String(interner().name(f->name)) + "', although it is declared not to throw: that terminates the program",
               {{e ? e->loc : f->loc, "it was called here"}});
        end_way();
        halt = Halt::Ended;
    }
    if (halt != Halt::No) return {};
    if (rt->is_aggregate()) return args.empty() ? Val() : args[0];
    return r;
}

// ---- statements -----------------------------------------------------------------------------------------------------

bool Exec::contains(const Stmt* s, const Stmt* target) {
    if (!s) return false;
    if (s == target) return true;
    if (s->kind == StmtKind::Switch) return target->kind == StmtKind::Label && contains(s->body, target);
    if (contains(s->body, target) || contains(s->else_stmt(), target) || (s->init && contains(s->init, target))) return true;
    if (s->kind == StmtKind::Block)
        for (const Stmt* c : s->clist())
            if (contains(c, target)) return true;
    return false;
}

const Stmt* Exec::find_label(const Stmt* s, i64 label) {
    if (!s) return nullptr;
    if (s->kind == StmtKind::Label && s->label == label) return s;
    if (const Stmt* r = find_label(s->body, label)) return r;
    if (const Stmt* r = find_label(s->else_stmt(), label)) return r;
    if (s->kind == StmtKind::Block)
        for (const Stmt* c : s->clist())
            if (const Stmt* r = find_label(c, label)) return r;
    return nullptr;
}

void Exec::end_scope(usize mark, SrcLoc at) {
    for (usize k = mark; k < env.size(); ++k) gone(env[k].obj, at);
    env.resize(max(mark, env_base));
}

// Whether the last thing that a statement does is to call a function, without using what it returns
static bool only_calls(const Stmt* s) {
    while (s && s->kind == StmtKind::Block && !s->clist().empty()) s = s->clist().back();
    const Expr* e = s && s->kind == StmtKind::Expr ? s->expr : nullptr;
    while (e && e->kind == ExprKind::Cast) e = e->a;
    return e && e->kind == ExprKind::Call;
}

// return f(nullptr), in which the null pointer stands for nothing at all
static bool returns_with_null(const Stmt* s) {
    bool any = false;
    const Stmt* last = s;
    while (last && last->kind == StmtKind::Block) {
        const Vec<Stmt*>& all = last->clist();
        usize n = all.size();
        while (n && does_nothing(all[n - 1])) --n;
        last = n ? all[n - 1] : nullptr;
    }
    if (last && last->kind == StmtKind::Return)
        each_expr(s, [&](const Expr* e) {
            if (e->kind == ExprKind::Call)
                for (const Expr* a : e->args()) {
                    bool ptr = a->ty->is_ptr();
                    while (a->kind == ExprKind::Cast) a = a->a;
                    any |= ptr && a->kind == ExprKind::Int && !a->ival;
                }
        });
    return any;
}
// Its variables are there, too, when something jumps to what comes after it. They belong to the block that it is in
void Exec::jumped_over(const Stmt* s) {
    if (!s || !(s->kind == StmtKind::Decl || (s->kind == StmtKind::Block && !s->is_default)) || contains(s, seek)) return;
    if (const Var* v = s->kind == StmtKind::Decl ? s->var : nullptr; v && !v->global && !v->alias && !v->at_ptr && !v->in_return_slot) local_obj(v);
    for (const Stmt* c : s->clist()) jumped_over(c);
}

Flow Exec::exec_block(const Stmt* s) {
    usize mark = env.size();
    bool scope = s->is_default;
    const Vec<Stmt*>& items = s->clist();
    u32 jumps = 0;
    bool gives_up = false;  // the statement before called a function that may never come back, for nothing it returns
    for (usize k = 0; k < items.size(); ++k) {
        u32 last = stranger;
        const bool vain = gives_up && returns_with_null(items[k]), fetched = far_fetched;
        if (vain) far_fetched = true;
        if (seek) jumped_over(items[k]);
        Flow f = exec(items[k]);
        if (halt != Halt::No) return Flow::Next;
        if (vain) far_fetched = fetched;
        // give_up(); return 0: the number is only there because there has to be one
        if (f == Flow::Return && gives_up && items[k]->expr && ret.k == VK::Int && !ret.sym) came_back = ++epoch;
        if (!does_nothing(items[k])) gives_up = stranger != last && only_calls(items[k]);
        if (f == Flow::Goto)
            if (const Stmt* to = find_label(s, goto_label)) {
                if (++jumps > 300) return end_way(), Flow::Next;
                seek = to;
                k = usize(-1);
                continue;
            }
        if (f != Flow::Next) {
            if (scope && f != Flow::Return) end_scope(mark, items[k]->loc);
            return f;
        }
    }
    if (scope && frames.size() > 0 && s != frames.back().f->body) end_scope(mark, items.empty() ? s->loc : items.back()->loc);
    return Flow::Next;
}

// Whether a loop can be left at all, other than by its condition
static bool can_leave(const Stmt* s, bool inner, int depth);
static bool can_leave(const Expr* e, int depth = 0) {
    if (!e) return false;
    if ((e->kind == ExprKind::Var || e->kind == ExprKind::Deref || e->kind == ExprKind::Member) && is_volatile(e)) return true;  // something else changes it
    if (e->kind == ExprKind::Call) {
        const Func* f = e->fn;
        while (f && f->link) f = f->link;
        if (!f || (f->attrs & FnAttr::NoReturn) || f->may_throw || f->dispatcher || (!f->body && !f->runtime)) return true;
        // the end of the program, or of the thread. And what waits for something is meant to go on forever
        static const char* const waits[] = {"exit", "_exit", "_Exit", "quick_exit", "abort", "longjmp", "siglongjmp", "pthread_exit", "raise", "kill", "sleep", "usleep", "nanosleep", "pause", "poll", "select", "epoll_wait", "wait", "waitpid", "sigwait", "sigsuspend", "accept", "sched_yield",
                                            "pthread_cond_wait", "pthread_cond_timedwait", "sem_wait"};
        StringView n = interner().name(f->name);
        for (const char* w : waits)
            if (n == w) return true;
        if (!f->runtime && f->body && (depth > 8 || can_leave(f->body, true, depth + 1))) return true;
    }
    if (can_leave(e->a, depth) || (e->kind != ExprKind::Call && can_leave(e->b, depth)) || can_leave(e->third(), depth)) return true;
    for (const Expr* a : e->cargs())
        if (can_leave(a, depth)) return true;
    return e->body_stmt() && can_leave(e->body_stmt(), true, depth);
}
static bool can_leave(const Stmt* s, bool inner, int depth) {
    if (!s) return false;
    switch (s->kind) {
        case StmtKind::Break: return !inner;
        case StmtKind::Return:
        case StmtKind::Goto:
            if (!depth) return true;  // in a function that is called, that only leads back
            break;
        default: break;
    }
    bool loop = s->kind == StmtKind::While || s->kind == StmtKind::For || s->kind == StmtKind::DoWhile || s->kind == StmtKind::Switch;
    if (can_leave(s->expr, depth) || can_leave(s->step_expr(), depth) || can_leave(s->init, inner, depth) || can_leave(s->body, inner || loop, depth)
        || can_leave(s->else_stmt(), inner, depth)) return true;
    if (s->kind != StmtKind::Switch)
        for (const Stmt* c : s->clist())
            if (can_leave(c, inner, depth)) return true;
    return false;
}
static bool has_break(const Stmt* s) {
    if (!s || s->kind == StmtKind::While || s->kind == StmtKind::For || s->kind == StmtKind::DoWhile || s->kind == StmtKind::Switch) return false;
    return s->kind == StmtKind::Break || has_break(s->body) || has_break(s->else_stmt()) || std::any_of(s->clist().begin(), s->clist().end(), has_break);
}
// Whether a condition is true for every value that the types in it can have: i < 256, where i is an unsigned char
static bool true_by_type(const Expr* e) {
    if (e->kind < ExprKind::Eq || e->kind > ExprKind::Ge || e->kind == ExprKind::Eq || !e->a->ty->is_integer()) return false;
    auto bare = [](const Expr* x) {
        while (x->kind == ExprKind::Cast && x->a->ty->is_integer() && (x->a->ty->size < x->ty->size || x->a->ty->size == x->ty->size)) x = x->a;
        return x;
    };
    const Expr *a = bare(e->a), *b = bare(e->b);
    ExprKind k = e->kind;
    if (a->kind == ExprKind::Int) {
        std::swap(a, b);
        k = k == ExprKind::Lt ? ExprKind::Gt : k == ExprKind::Le ? ExprKind::Ge : k == ExprKind::Gt ? ExprKind::Lt : k == ExprKind::Ge ? ExprKind::Le : k;
    }
    if (b->kind != ExprKind::Int || a->kind != ExprKind::Var || a->ty->size >= e->a->ty->size || is_uns(e->a->ty)) return false;
    Rng r = type_range(a->ty);
    i128 c = b->ival;
    return k == ExprKind::Lt ? r.hi < c : k == ExprKind::Le ? r.hi <= c : k == ExprKind::Gt ? r.lo > c : k == ExprKind::Ge ? r.lo >= c : !r.has(c);
}

// Whether a condition only looks at local variables that the loop does not change
static bool stays(const Expr* e, const Vec<Change>& changes, bool also_ptrs = false) {
    if (!e || e->kind == ExprKind::Int) return true;
    if (e->kind == ExprKind::Var)
        return !e->var->global && !is_volatile(e) && (also_ptrs || !e->ty->is_ptr()) && std::none_of(changes.begin(), changes.end(), [&](const Change& c) { return c.var == e->var && c.what != Change::Open; });
    switch (e->kind) {
        case ExprKind::LogNot: case ExprKind::Cast: case ExprKind::Neg: case ExprKind::BitNot: return stays(e->a, changes);
        case ExprKind::LogAnd: case ExprKind::LogOr: case ExprKind::Eq: case ExprKind::Ne: case ExprKind::Lt: case ExprKind::Le: case ExprKind::Gt: case ExprKind::Ge:
        case ExprKind::Add: case ExprKind::Sub: case ExprKind::BitAnd: case ExprKind::BitOr: return stays(e->a, changes) && stays(e->b, changes);
        default: return false;
    }
}

u64 Exec::state_hash() {
    steps += nobj / 16;
    u64 h = 14695981039346656037ull;
    auto mix = [&](u64 v) { h = (h ^ v) * 1099511628211ull, h ^= h >> 29; };
    for (u32 k = 1; k < nobj; ++k) {
        const Obj& o = obj(k);
        if (o.ended || o.freed || (o.var && o.var->is_temp)) continue;
        if (o.lib_state) continue;
        mix(k);
        if (o.scalar) mix(u64(o.v.k)), mix(o.v.sym), mix(o.v.obj), mix(u64(o.v.i)), mix(std::bit_cast<u64>(o.v.f));
        else mix(o.ver);
    }
    return h;
}

// Whether e is a global variable or a part of an object, and nothing in the loop s can change it or has done so since then
bool Exec::untouched(const Expr* e, const Stmt* s, long then) {
    while (e->kind == ExprKind::Cast) e = e->a;
    const Expr* root = e;
    for (; root->kind == ExprKind::Member || root->kind == ExprKind::Deref || root->kind == ExprKind::Cast; root = root->a)
        if (is_volatile(root)) return false;
    if (root->kind != ExprKind::Var || is_volatile(root) || !e->ty->is_scalar()) return false;
    for (const Change& c : changes_of(s))
        if (c.var == root->var && c.what != Change::Open) return false;
    Val p = addr(e);
    if (p.k == VK::Unk)
        if (u32 id = behind(p)) return obj(id).since <= then;
    i64 at;
    const Obj* o = target(p, &at);
    return o && o->since <= then;
}

// Whether a condition says the same for as long as the loop s runs
bool Exec::fixed(const Expr* e, const Stmt* s, long then) {
    if (!e || stays(e, changes_of(s), true) || untouched(e, s, then)) return true;
    switch (e->kind) {
        case ExprKind::LogNot: case ExprKind::Cast: case ExprKind::Neg: case ExprKind::BitNot: return fixed(e->a, s, then);
        case ExprKind::LogAnd: case ExprKind::LogOr: case ExprKind::Eq: case ExprKind::Ne: case ExprKind::Lt: case ExprKind::Le: case ExprKind::Gt: case ExprKind::Ge:
        case ExprKind::Add: case ExprKind::Sub: case ExprKind::BitAnd: case ExprKind::BitOr: return fixed(e->a, s, then) && fixed(e->b, s, then);
        default: return false;
    }
}

// The variable that s counts with goes to its value in the last turn. Everything else that the loop changes is not known then
bool Exec::last_turn(const Stmt* s, i128 pace, long began) {
    const Expr* e = s->expr;
    if (e->kind < ExprKind::Eq || e->kind > ExprKind::Ge) return false;
    const Vec<Change>& all = changes_of(s);
    auto same = [&](const Expr* x) { return stays(x, all, true) || untouched(x, s, began); };
    const Expr *x = e->a, *other = e->b;
    if (!same(other)) std::swap(x, other);
    while (x->kind == ExprKind::Cast) x = x->a;
    i64 at;
    Obj* o = x->kind == ExprKind::Var && same(other) && !is_volatile(x) ? target(var_addr(x->var), &at) : nullptr;
    if (!o || !o->scalar) return false;
    Val v = o->v, end = eval(other);
    const Type *t = x->ty, *u = e->a->ty;
    bool ptrs = v.cptr() && end.cptr() && v.obj == end.obj;
    if (!ptrs && !(t->is_integer() && v.cint() && end.cint())) return false;
    if (ptrs) t = u = Types::long_type;
    i128 from = math(wrap_to(v.i, u), u), to = math(end.i, u), turns = to_go / pace, last = from < to ? from + turns * pace : from - turns * pace;
    if (from != math(v.i, t)) return false;
    widen(s);
    for (int k = 0; k < 2; ++k, last += from < to ? -pace : pace) {
        if (Rng r = type_range(t); last < r.lo || last > r.hi) continue;
        o = target(var_addr(x->var), &at);
        o->v = v, o->v.i = i64(last), changed(*o);
        if (truth(e)) return true;
    }
    return end_way(), false;
}

static bool has_return(const Stmt* s) {
    if (!s) return false;
    if (s->kind == StmtKind::Return || s->kind == StmtKind::Goto) return true;
    if (has_return(s->body) || has_return(s->else_stmt())) return true;
    return s->kind != StmtKind::Switch && std::any_of(s->clist().begin(), s->clist().end(), has_return);
}

// Whether one of the cases of a switch returns, or something in a loop
bool Exec::returns(const Stmt* s) {
    const auto [it, first] = returning.try_emplace(s, false);
    if (first) it->second = has_return(s->body);
    return it->second;
}

Flow Exec::exec_loop(const Stmt* s) {
    usize mark = env.size();
    plain = false;
    if (s->kind == StmtKind::For && !seek && s->init) {
        exec(s->init);
        if (halt != Halt::No) return Flow::Next;
    }
    if (s->kind == StmtKind::For && seek) jumped_over(s->init);
    bool first = seek || s->kind == StmtKind::DoWhile;
    u32 turn = 0, look = 300, forks_then = 0, reads_then = 0;
    u32 reads0 = reads, watches_then = watches, recalls0 = recalls;
    u64 seen = 0;
    usize open = guesses.size();
    Flow out = Flow::Next;
    struct Rests {
        u32 &was, outer;
        ~Rests() { was = outer; }
    } keep{loop_rests, exchange(loop_rests, 0)};
    struct Counts {
        bool &now, outer;
        ~Counts() { now = outer; }
    } keep_counts{counting, counting};
    i128 gap = -1, pace = -1;
    bool far = false;  // it counts, and has many turns to go
    // for how many turns it came closer by the same amount, and for how many the statements in it had the same answers to the
    // same questions
    u32 steady = 0, alike = 0;
    u64 asked_then = 0;
    long began = steps;
    const u32 pinned0 = pinned, epoch0 = epoch;
    const usize made0 = made.size();
    for (;;) {
        u32 forks0 = forks;
        if (!first && s->expr) {
            bool test = exchange(in_loop_test, true), outer = exchange(entering, !turn && s->kind != StmtKind::DoWhile);
            loop_test = s->expr, tested = s;
            usize before = guesses.size(), made_before = made.size();
            rests = 0, to_go = -1, counting = false;
            bool go = truth(s->expr);
            in_loop_test = test, entering = outer;
            if (halt != Halt::No) return Flow::Next;
            counting = forks == forks0 && to_go >= 0 && gap > to_go;
            far = counting && to_go >= 257 * (gap - to_go);
            steady = counting && gap - to_go == pace ? steady + 1 : 0;
            pace = counting ? gap - to_go : -1;
            gap = to_go;
            for (usize k = made_before; !go && !turn && k < made.size(); ++k) made[k].idle = true;
            for (usize k = before; k < guesses.size(); ++k) guesses[k].goes_on = true;
            loop_rests = rather(loop_rests, rests);
            // a loop that has no turn because of a guess leaves things as they are because of it
            if (!go && !turn && loop_rests) tie_changes(changes_of(s), loop_rests, false, true);
            // a thread that waits for a variable goes on after somebody has set it
            if (!go && thread && (loop_rests || guesses.size() > before) && !lib()) each_expr(s->expr, [&](const Expr* x) { alone |= x->kind == ExprKind::Var && x->var->global && changes(x->var); });
            if (!go) break;
            // no turn differs from the others in anything but the number, and there are many: only the last one is looked at,
            // which gets farthest
            if (steady >= 16 && alike >= 16 && to_go / pace * ((steps - began) / turn) > 5000) {
                steady = 0;
                if (last_turn(s, pace, began)) gap = to_go;
                if (halt != Halt::No) return Flow::Next;
            }
        }
        first = false;
        u32 forks1 = forks, reads1 = reads;
        u64 outer_questions = exchange(questions, 0);
        Flow f = exec(s->body);
        if (halt != Halt::No) return Flow::Next;
        if (f == Flow::Return || f == Flow::Goto) {
            out = f;
            break;
        }
        if (f == Flow::Break) break;
        if (const Expr* st = s->step_expr()) plain = true, eval(st);
        if (halt != Halt::No) return Flow::Next;
        alike = forks == forks1 && reads == reads1 && questions == asked_then ? alike + 1 : 0;
        asked_then = questions, questions = outer_questions, question(asked_then);
        for (usize k = open; k < guesses.size(); ++k)
            if (guesses[k].goes_on) {
                loop_rests = rather(loop_rests, guesses[k].at);
                break;
            }
        if (loop_rests) tie_changes(changes_of(s), loop_rests);
        ++turn;
        if (far && turn >= 4 && forks != forks0) {  // what the other turns do is not known
            look_at_all();
            widen(s);
            break;
        }
        const bool forever = !s->expr || (s->expr->kind == ExprKind::Int && s->expr->ival);
        // a loop that only waits for others to change something
        if (turn <= 8 && watches != watches_then && !lib()) {
            u64 h = state_hash();
            if (turn > 1 && h == seen && forks == forks_then && reads == reads_then) {
                waits_for_others(watched, s->expr ? s->expr : loop_test);
                if (halt != Halt::No) return Flow::Next;
            }
            seen = h, forks_then = forks, reads_then = reads, watches_then = watches;
        }
        if (turn >= 300 && !lib()) {
            if (forever && !s->step_expr() && does_nothing(s->body)) return end_way(), Flow::Next;
            u64 h = state_hash();
            if ((turn == look && (forever || true_by_type(s->expr) || stays(s->expr, changes_of(s))) && reads == reads0 && !can_leave(s->body, false, 0))
                || (turn > look && h == seen && forks == forks_then && reads == reads_then
                    && (recalls == recalls0 || (fixed(s->expr, s, began) && !can_leave(s->body, false, 0))))) {
                // it waits for another thread, or for a signal
                if (watches != watches_then) {
                    waits_for_others(watched, s->expr ? s->expr : loop_test);
                    if (halt != Halt::No) return Flow::Next;
                    watches_then = watches, look = turn + 300;
                    continue;
                }
                // unless a function in it that is not known ends the program, or an unknown number is the only one with which it goes on
                if (On on(*this, 0, made.size() > made0 ? several : loop_rests); pinned == pinned0 && stranger <= epoch0) report(835, s->loc, "this loop never ends", {}, forever);
                end_way();
                return Flow::Next;
            }
            if (turn == look) seen = h, forks_then = forks, reads_then = reads;
            if (turn == look * 2) look = turn, seen = h, forks_then = forks, reads_then = reads;
        }
        // on the next ways, a loop that was too long once gets a tenth of the time
        if (turn > (lib() ? 2000u : 6000u) || (turn > 300 && steps - began > (entry == start ? 100000 : 10000) / (too_long.contains(s) ? 10 : 1))) {
            too_long.insert(s);
            look_at_all();
            if (forever && !has_break(s->body)) return end_way(), Flow::Next;  // nothing comes after it
            widen(s);
            break;
        }
    }
    // when it returns for what it looks for, what comes now is only for when that is not there
    if (out == Flow::Next && loop_rests && returns(s)) call_rests = rather(call_rests, loop_rests);
    if (out == Flow::Next) settle(open, s, !turn);
    // the iterators of for (x : list) are destroyed after the loop
    if (s->kind == StmtKind::For && out != Flow::Return && !(s->init && s->init->kind == StmtKind::Expr)) end_scope(mark, s->loc);
    return out;
}

Flow Exec::exec_switch(const Stmt* s) {
    Val v = eval(s->expr);
    if (halt != Halt::No) return Flow::Next;
    use(v, s->expr);
    ++asked;
    const Type* t = s->expr->ty;
    if (v.cint()) question(u64(v.i));
    const Stmt *to = nullptr, *other = nullptr;
    usize open = guesses.size();
    bool guess = lost(v);
    if (u32 on = rather(rests_on(v), rules_out(v))) call_rests = rather(call_rests, on);  // most cases return
    for (const Stmt* c : s->clist()) {
        if (c->kind != StmtKind::Case) continue;
        if (c->is_default) {
            if (!other) other = c;
            continue;
        }
        i128 lo = math(wrap_to(c->case_value, t), t), hi = math(wrap_to(c->case_hi(), t), t);
        if (v.k == VK::Int) {
            Rng r = range(v, t);
            if (r.hi < lo || r.lo > hi || (lo == hi && !possible(v, t, lo))) continue;
            if (r.lo >= lo && r.hi <= hi) {
                to = c;
                break;
            }
        } else if (v.k == VK::Ptr) {
            continue;
        }
        bool here_it_is = fork(c);
        if (halt != Halt::No) return Flow::Next;
        if (guess) guessed(s);
        if (const Rng was = guess && v.k == VK::Int ? before(v) : Rng{0, 0}; guess && v.k == VK::Int && (here_it_is ? was.hi < lo || was.lo > hi : was.lo >= lo && was.hi <= hi)) against(made.back(), v);
        if (here_it_is) {
            if (v.k == VK::Int && !limit(v, t, lo, hi)) return end_way(), Flow::Next;
            to = c;
            break;
        }
        if (v.k == VK::Int && lo == hi && !exclude(v, t, lo)) return end_way(), Flow::Next;
    }
    if (!to) to = other;
    auto go_on = [&] {
        if (guesses.size() == open) return;
        if (!returns(s)) return settle(open, s->body);
        // when one of the cases returns, what comes now is only for the others
        for (usize n = open; n < guesses.size(); ++n) guesses[n].goes_on = true;
        tie_changes(all_changes_of(s->body), tied(), true);
    };
    if (!to) {
        if (v.k == VK::Int && v.sym && !t->is_enum && ends_real(v) && !lib()) {
            Rng r = range(v, t);
            hint(478, s->loc, "there is no 'default' here, and no case for " + (r.one() ? "the value " : String("others, such as ")) + num_text(possible(v, t, r.lo) ? r.lo : r.hi));
        }
        go_on();
        return Flow::Next;
    }
    seek = to;
    const u32 last = stranger;
    Flow f = exec(s->body);
    if (seek == to) seek = nullptr;
    if (stranger != last) came_back = ++epoch;  // see merged() below
    if (halt == Halt::No && (f == Flow::Break || f == Flow::Next)) go_on();
    return f == Flow::Break ? Flow::Next : f;
}

Flow Exec::exec_try(const Stmt* s) {
    usize depth = frames.size(), mark = env.size(), open = guesses.size();
    Flow f = exec(s->body);
    if (halt != Halt::Thrown) return f;
    settle(open, s->body);
    while (frames.size() > depth) frames.pop_back();
    // the handlers need what the front end has put aside for them at the start
    for (usize k = mark; k < env.size(); ++k)
        if (env[k].v->is_temp && obj(env[k].obj).scalar) std::swap(env[mark++], env[k]);
    end_scope(mark, s->loc);
    halt = Halt::No;
    for (const Stmt* h : s->clist()) {
        // the types are known: this is never in doubt
        if (h->expr && !truth(h->expr)) {
            if (halt != Halt::No) return Flow::Next;
            continue;
        }
        if (halt != Halt::No) return Flow::Next;
        set_flag(prog.exc_active, 0);
        usize inner = env.size();
        if (h->init) exec(h->init);
        if (halt != Halt::No) return Flow::Next;
        Flow g = exec(h->body);
        if (halt == Halt::No && g != Flow::Return) end_scope(inner, h->loc);
        return g;
    }
    halt = Halt::Thrown;
    unwind(s->try_cleanup());
    return Flow::Next;
}

Flow Exec::exec(const Stmt* s) {
    if (halt != Halt::No || !s) return Flow::Next;
    if (seek) {
        if (s == seek) return seek = nullptr, Flow::Next;
        if (!contains(s, seek)) return Flow::Next;
        if (s->kind == StmtKind::If) return exec(contains(s->body, seek) ? s->body : s->els);
        if (s->kind == StmtKind::Switch) {
            Flow f = exec(s->body);
            return f == Flow::Break ? Flow::Next : f;
        }
    }
    if (!step(s->loc)) return Flow::Next;
    switch (s->kind) {
        case StmtKind::Block: return exec_block(s);
        case StmtKind::Expr: {
            const Expr* x = s->expr;
            u32 last = stranger;
            while (x && x->kind == ExprKind::Cast) x = x->a;
            if (dropped = x) plain = true, eval(s->expr);
            // fine || give_up(): that is a branch, too
            if (x && (x->kind == ExprKind::LogOr || x->kind == ExprKind::LogAnd) && stranger != last) came_back = ++epoch;
            return Flow::Next;
        }
        case StmtKind::Decl: {
            const Var* v = s->var;
            const Expr* x = s->expr;
            if (v && !v->global) {
                bool own = !v->alias && !v->at_ptr && !v->in_return_slot;
                if (own) {
                    u32 id = new_obj(OK::Local, v->ty->kind == TypeKind::Ref ? target_ptr_size : v->ty->size, v->loc);
                    Obj& o = obj(id);
                    o.ty = v->ty, o.var = v, o.named = !v->is_temp && v->name;
                    o.scalar = v->ty->is_scalar() || v->ty->kind == TypeKind::Ref;
                    if (o.scalar) o.v = Val::undef();
                    if (v->const_init && v->ty->is_integer()) o.v = Val::num(wrap_to(v->const_value, v->ty));
                    else if (v->const_agg && !v->cdata().empty()) {
                        u32 g = global_obj(v);
                        copy(id, 0, g, 0, v->ty->size);
                        globals.erase(v);
                        std::erase_if(order, [&](const auto& a) { return a.first == v; });
                    } else if (v->ty->needs_zero_init()) {
                        obj(id).fill = BKnown;
                    }
                    declare(v, id);
                }
                if (x && (x->kind == ExprKind::InitList || (x->kind == ExprKind::Str && v->ty->kind == TypeKind::Array))) {
                    Val p = var_addr(v);
                    i64 at;
                    if (Obj* o = target(p, &at)) {
                        if (o->scalar) o->v = v->ty->is_float() ? Val::flt(0) : Val::num(0);
                        else set_state(*o, at, v->ty->size, BKnown);
                    }
                    if (x->kind == ExprKind::InitList) init_list(p, v->ty, x);
                    else {
                        u32 t = text_obj(x->ival, x->ty->size);
                        copy_agg(p, Val::ptr(t), min<i64>(v->ty->size, obj(t).size), x);
                    }
                    x = nullptr;
                }
            }
            if (x && x->kind != ExprKind::Int) decl_init = x, plain = true, eval(x);
            for (const Stmt* c : s->clist()) exec(c);
            return Flow::Next;
        }
        case StmtKind::If: {
            u32 before = forks;
            usize open = guesses.size(), asked_so_far = made.size();
            rests = since = 0;
            bool yes = truth(s->expr), odd = strange(since);
            in_macro(asked_so_far, s->loc);
            if (halt != Halt::No) return Flow::Next;
            u32 last = stranger;
            if (!lib()) facts.conds[s] |= forks != before ? 4 : yes ? 2 : 1;
            const Stmt *to = yes ? s->body : s->els, *other = yes ? s->els : s->body;
            auto merged = [&](Flow f) {
                if (odd || (stranger != last && leaves(other) != Nowhere)) came_back = ++epoch;
                return f;
            };
            if (guesses.size() == open) {
                u32 on = rests;
                if (!on) return merged(exec(to));
                bool out = leaves(other) == Out;
                if (out || leaves(to) == Out) call_rests = rather(call_rests, on);
                if (out) loop_rests = rather(loop_rests, on);
                usize deep = under.size();
                under.push_back({on, frames.empty() ? 0 : frames.back().epoch});
                Flow f = exec(to);
                under.resize(deep);
                if (halt == Halt::No)
                    for (const Stmt* c : {to, other})
                        if (c) tie_changes(all_changes_of(c), on);
                return merged(f);
            }
            Leaves k = leaves(other);
            if (k == Nowhere) no_guess(open);
            if (k == Out) {
                for (usize n = open; n < guesses.size(); ++n) guesses[n].goes_on = true;
                loop_rests = rather(loop_rests, tied());
            }
            Flow f = exec(to);
            if (halt == Halt::No && f == Flow::Next && k == Stays) settle(open, other);
            return merged(f);
        }
        case StmtKind::While:
        case StmtKind::DoWhile:
        case StmtKind::For: return exec_loop(s);
        case StmtKind::Return: {
            plain = s->expr != nullptr;
            Val v = s->expr ? eval(s->expr) : Val();
            if (halt != Halt::No) return Flow::Next;
            ret = v, ret_at = s->loc;
            if (!v.origin) ret.origin = epoch;
            return Flow::Return;
        }
        case StmtKind::Break: return Flow::Break;
        case StmtKind::Continue: return Flow::Continue;
        case StmtKind::Switch: return exec_switch(s);
        case StmtKind::Try: return exec_try(s);
        case StmtKind::Goto:
            goto_label = s->label;
            if (s->expr) {  // goto *p: the address of a label is its number in the function
                Val v = eval(s->expr);
                if (halt != Halt::No) return Flow::Next;
                const auto& labels = frames.back().f->rare.get().label_addrs;
                if (!v.cint() || v.i < 1 || usize(v.i) > labels.size()) return look_at_all(), facts.complete = false, end_way(), Flow::Next;
                goto_label = labels[usize(v.i - 1)];
            }
            return Flow::Goto;
        default: return Flow::Next;
    }
}

// ---- loops that are too long to follow ------------------------------------------------------------------------------

void Exec::blur_written(const Expr* e) {
    if (!e) return;
    auto root = [&](const Expr* x) {
        while (x) {
            if (x->kind == ExprKind::Member || x->kind == ExprKind::Cast || x->kind == ExprKind::AddrOf || x->kind == ExprKind::Add || x->kind == ExprKind::Sub
                || x->kind == ExprKind::Deref) x = x->a;
            else break;
        }
        return x && x->kind == ExprKind::Var ? x->var : nullptr;
    };
    if (e->kind == ExprKind::Assign || e->kind == ExprKind::PreInc || e->kind == ExprKind::PostInc) {
        if (const Var* v = root(e->a)) {
            Val p = var_addr(v);
            i64 at;
            if (Obj* o = target(p, &at)) {
                if (e->a->kind == ExprKind::Var || v->ty->is_aggregate()) blur(p.obj, 0, o->size < 0 ? most_bytes : o->size, 0);
                else if (o->scalar) havoc(o->v);
            }
        }
    }
    if (e->kind == ExprKind::Call)
        for (const Expr* a : e->cargs())
            if (const Var* v = a->ty->is_ptr() && (!(Types::pointee_cv(a->ty) & Type::cv_const) || (e->fn && e->fn->ty->base->is_aggregate() && a == e->cargs()[0])) ? root(a) : nullptr) {
                Val p = var_addr(v);
                i64 at;
                if (Obj* o = target(p, &at)) {
                    if (v->ty->is_aggregate() || a->kind == ExprKind::AddrOf) havoc(p);
                    else if (o->scalar) havoc(o->v);
                }
            }
    blur_written(e->a);
    if (e->kind != ExprKind::Call) blur_written(e->b);
    blur_written(e->third());
    for (const Expr* a : e->cargs()) blur_written(a);
    if (e->body_stmt()) blur_written(e->body_stmt());
}

void Exec::blur_written(const Stmt* s) {
    if (!s) return;
    blur_written(s->expr), blur_written(s->step_expr()), blur_written(s->init), blur_written(s->body), blur_written(s->else_stmt());
    if (s->kind != StmtKind::Switch)
        for (const Stmt* c : s->clist()) blur_written(c);
}

void Exec::widen(const Stmt* s) {
    blur_written(s->expr), blur_written(s->step_expr()), blur_written(s->body);
}

}
