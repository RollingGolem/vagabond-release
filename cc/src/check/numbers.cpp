// Arithmetic with symbols, and what a condition says about them. See exec.h

#include "check/exec.h"

namespace Ftl::Check {

u32 Exec::new_sym(Rng r, const Type* t, Src from, Ends wide, SrcLoc loc) {
    Sym& s = syms.emplace_back();
    s.r = r, s.ty = t, s.from = from, s.wide = wide, s.loc = loc;
    return u32(syms.size() - 1);
}

Val Exec::fresh(const Type* t, Src from, Ends wide, SrcLoc loc, i128 lo, i128 hi) {
    if (lo == hi) return Val::num(i64(lo));
    Val v = Val::num(0);
    v.sym = new_sym({lo, hi}, t, from, wide, loc), v.mul = 1, v.from = from;
    return v;
}

Val Exec::fresh(const Type* t, Src from, Ends wide, SrcLoc loc) {
    if (t->is_float()) {
        Val v = Val::flt(0);
        v.sym = new_sym({0, 0}, t, from, wide, loc), v.mul = 1, v.from = from;
        Sym& s = syms[v.sym];
        s.fp = true;
        f64 m = t->kind == TypeKind::Float ? 0x1.fffffep127 : 0x1.fffffffffffffp1023;
        s.flo = -m, s.fhi = m;
        return v;
    }
    if (!t->is_integer()) return Val::unk(from);
    Rng r = type_range(t);
    return fresh(t, from, wide, loc, r.lo, r.hi);
}

// Whether something is divided by zero there, or can be
bool Exec::can_be0(const Val& v, const Type* t) const {
    const Rng r = range(v, t);
    return r.has(0) && possible(v, t, 0) && (r.one() || (r.lo ? bool(ends(v)) || (r.hi && ends(v).lo) : ends(v).lo));
}

// Whether two values are the same, whatever they are
bool Exec::alike(const Val& a, const Val& b) const {
    if (a.k != b.k || a.i != b.i || a.sym != b.sym || (a.sym && a.mul != b.mul) || a.given || b.given) return false;
    switch (a.k) {
        case VK::Int: return true;
        case VK::Flt: return a.sym || std::bit_cast<u64>(a.f) == std::bit_cast<u64>(b.f);
        case VK::Ptr: return a.obj == b.obj && a.nul == b.nul;
        case VK::Unk: return place_of(a) && place_of(a) == place_of(b);
        default: return false;
    }
}

static bool of_one(SOp op) {
    switch (op) {
        case SOp::Convert: case SOp::Not: case SOp::Abs: case SOp::ToFloat: case SOp::ToInt: case SOp::FNeg: case SOp::FSqrt: case SOp::FAbs:
        case SOp::FBits: case SOp::FAbsBits: case SOp::FromBits: case SOp::FRound: case SOp::Lookup: return true;
        default: return false;
    }
}

u32& Exec::made_of_these(SOp op, const Val& x, const Val& y) {
    auto part = [&](const Val& v) {
        u64 h = u64(v.i) ^ (v.sym ? u64(v.sym) << 32 ^ u64(v.mul) << 16 : 0) ^ u64(v.k == VK::Unk ? base(v) : v.obj) << 40 ^ (v.k == VK::Flt ? std::bit_cast<u64>(v.f) : 0);
        h = (h ^ u64(v.k) << 60) * 0x9fb21c651e98df25ull;
        return h ^ h >> 32;
    };
    // the order does not count
    u64 h = (part(x) + (of_one(op) ? 0 : part(y)) + u64(op)) * 0x9e3779b97f4a7c15ull;
    return made_of[h >> 55];
}

static bool same_type(const Type* a, const Type* b) { return a == b || (a && b && a->size == b->size && a->bitw == b->bitw && a->kind == b->kind && is_uns(a) == is_uns(b)); }

// The symbol that stands for this already, or 0
u32 Exec::again(SOp op, ExprKind how, const Type* t, const Val& x, const Type* xt, const Val& y) {
    if (op == SOp::None && how == ExprKind{}) return 0;
    bool turns = op == SOp::Mul || op == SOp::And || op == SOp::Or || op == SOp::Xor || op == SOp::FAdd || op == SOp::FMul || (op == SOp::Add && how == ExprKind::Add);
    int steps_left = 24;
    for (u32 id = made_of_these(op, x, y); id && --steps_left; id = syms[id].same) {
        const Sym& s = syms[id];
        if (s.op != op || s.cmp != how || !same_type(s.ty, t) || !same_type(s.xty, xt)) continue;
        if (alike(s.x, x) && (of_one(op) || alike(s.y, y))) return id;
        if (turns && alike(s.x, y) && alike(s.y, x)) return id;
    }
    return 0;
}

Val Exec::derived(SOp op, const Type* t, Rng r, Ends wide, const Val& x, const Type* xt, const Val& y, SrcLoc loc, ExprKind how) {
    if (r.one()) return Val::num(i64(r.lo));
    if (u32 id = again(op, how, t, x, xt, y)) {
        Sym& s = syms[id];
        if (r.lo > s.r.lo || r.hi < s.r.hi)
            if (Rng q{max(r.lo, s.r.lo), min(r.hi, s.r.hi)}; q.lo <= q.hi) s.r = q, s.bound = rather(s.bound, rather(rests_on(x), rests_on(y)));
        Val v = Val::num(0);
        v.sym = id, v.mul = 1, v.from = s.from;
        return v;
    }
    u32& last = made_of_these(op, x, y);
    Val v = fresh(t, Src(x.from | y.from), wide, loc, r.lo, r.hi);
    Sym& s = syms[v.sym];
    s.op = op, s.cmp = how, s.x = x, s.y = y, s.xty = xt, s.same = last, last = v.sym;
    if ((op >= SOp::Div && op <= SOp::Shl) || op == SOp::Convert) s.bits = bits(v);
    return v;
}

Val Exec::derived_fp(SOp op, const Type* t, f64 lo, f64 hi, Ends wide, const Val& x, const Type* xt, const Val& y, SrcLoc loc) {
    if (u32 id = again(op, {}, t, x, xt, y)) {
        Val v = Val::flt(0);
        v.sym = id, v.mul = 1, v.from = syms[id].from;
        return v;
    }
    u32& last = made_of_these(op, x, y);
    Val v = fresh(t, Src(x.from | y.from), wide, loc);
    if (v.k != VK::Flt) return v;
    Sym& s = syms[v.sym];
    s.op = op, s.x = x, s.y = y, s.xty = xt, s.same = last, last = v.sym;
    if (lo == lo && lo > s.flo) s.flo = lo;
    if (hi == hi && hi < s.fhi) s.fhi = hi;
    return v;
}

Rng Exec::range(const Val& v, const Type* t) const {
    if (v.k != VK::Int) return type_range(t);
    if (!v.sym) return {math(v.i, t), math(v.i, t)};
    const Rng s = now(v.sym);
    i128 a = s.lo * v.mul + v.i, b = s.hi * v.mul + v.i;
    return a <= b ? Rng{a, b} : Rng{b, a};
}

// mul * v + add, brought into the range of t by adding or taking away the number of its values
Val Exec::linear(const Val& v, i128 mul, i128 add, const Type* t, SrcLoc loc) {
    if (!v.sym) return Val::num(wrap_to(i64(u64(u128(math(v.i, t) * mul + add))), t));
    i128 m = i128{v.mul} * mul, c = i128{v.i} * mul + add;
    if (m == 0) return Val::num(wrap_to(i64(u64(u128(c))), t));
    Sym& s = syms[v.sym];
    // a number that nothing is known about is small enough for a few more, or for some of the kind
    if (v.mul > 0 && mul > 0 && mul <= 4096 && add >= 0 && add <= 4096 && mul + add > 1 && !v.mixed && is_uns(t) && t->size >= 4 && !s.wide.hi)
        if (const i128 most = floor_div(type_range(t).hi - c, m); s.r.lo <= most) s.r.hi = min(s.r.hi, most);
    if (s.op == SOp::Cmp && !s.r.one() && (answers_used.empty() || answers_used.back() != v.sym)) answers_used.push_back(v.sym);
    const Rng q = now(v.sym);
    const Ends w = m < 0 ? s.wide.turned() : s.wide;
    i128 a = q.lo * m + c, b = q.hi * m + c;
    Rng r = a <= b ? Rng{a, b} : Rng{b, a}, tr = type_range(t);
    i128 span = tr.hi - tr.lo + 1, k = floor_div(r.lo - tr.lo, span);
    bool fits = floor_div(r.hi - tr.lo, span) == k;
    constexpr i128 most_mul = i128{1} << 40;
    auto small = [&](i128 q, i128 w) { return q >= -most_mul && q <= most_mul && w >= INT64_MIN && w <= INT64_MAX; };
    if (fits && small(m, c - k * span)) {
        Val r2 = v;
        r2.mul = i64(m), r2.i = i64(c - k * span), r2.neg = 0, r2.res = 0;
        return r2;
    }
    // (int)(n - 4), where n is unsigned and small: what got it into the range of the unsigned type goes away again
    if (s.op == SOp::Convert && s.x.k == VK::Int && s.x.sym && s.ty && s.ty->is_integer() && s.ty->kind != TypeKind::Bool && s.ty->size >= t->size && t->kind != TypeKind::Bool) {
        const Rng q = now(s.x.sym);
        i128 m2 = i128{s.x.mul} * m, c2 = i128{s.x.i} * m + c, x = q.lo * m2 + c2, y = q.hi * m2 + c2;
        if (small(m, c) && floor_div(min(x, y) - tr.lo, span) == floor_div(max(x, y) - tr.lo, span)) return linear(Val(s.x), m, c, t, loc);
    }
    Val x = v;
    x.neg = 0, x.res = 0;
    // a conversion does not mind how often the number of values was added
    if (!small(m, c)) {
        i128 j = floor_div(c - INT64_MIN, span);
        c -= j * span, r.lo -= j * span, r.hi -= j * span, k -= j;
    }
    if (!small(m, c)) return derived(SOp::None, t, tr, false, v, t, Val(), loc);
    x.mul = i64(m), x.i = i64(c);
    if (fits) {
        Val c2 = derived(SOp::Convert, t, {r.lo - k * span, r.hi - k * span}, w, x, nullptr, Val(), loc);
        if (c2.sym) syms[c2.sym].exact = true, syms[c2.sym].shift = -k * span;
        return c2;
    }
    const bool not0 = s.not0 && (m == 1 || m == -1) && !c;
    // what is below 0 comes back at the top
    const Ends wrapped = m == 1 || m == -1 ? Ends(w.lo || w.hi, r.lo < tr.lo ? w.lo : w.hi) : Ends(false);
    Val c2 = derived(SOp::Convert, t, tr, wrapped, x, nullptr, Val(), loc);
    if (not0) exclude(c2, t, 0, 12);
    return c2;
}

// ---- sums of symbols -------------------------------------------------------------------------------------------------

void Exec::spread(const Val& v, i128 mul, Sum& to, int depth) const {
    to.c += v.i * mul;
    if (!v.sym) return;
    const Sym& s = syms[v.sym];
    const i128 m = v.mul * mul;
    // an int that is not negative by now is the same as a size_t
    const bool same = !s.exact && s.op == SOp::Convert && s.x.k == VK::Int && fits(range(s.x, s.ty), type_range(s.ty));
    if ((!s.exact && !same) || depth > 5 || to.n > Sum::most - 4) return to.add(v.sym, m);
    if (s.op == SOp::Convert) return to.c += same ? 0 : s.shift * m, spread(s.x, m, to, depth + 1);
    spread(s.x, m, to, depth + 1), spread(s.y, s.cmp == ExprKind::Sub ? -m : m, to, depth + 1);
}

// What a symbol can be by now. What it was made of may be known better than it was then
Rng Exec::now(u32 id, int depth) const {
    const Sym& s = syms[id];
    if ((s.op != SOp::Convert && s.op != SOp::Mul && !s.exact) || s.x.k != VK::Int || !s.ty || depth > 3) return s.r;
    auto of = [&](const Val& v) {
        if (!v.sym) return Rng{v.i, v.i};
        const Rng q = now(v.sym, depth + 1);
        const i128 a = q.lo * v.mul + v.i, b = q.hi * v.mul + v.i;
        return Rng{min(a, b), max(a, b)};
    };
    Rng q = of(s.x);
    if (s.op == SOp::Convert) q.lo += s.shift, q.hi += s.shift;
    else if (const Rng y = of(s.y); s.op == SOp::Mul) return (q.one() && !q.lo) || (y.one() && !y.lo) ? Rng{0, 0} : s.r;
    else if (s.cmp == ExprKind::Sub) q = {q.lo - y.hi, q.hi - y.lo};
    else q = {q.lo + y.lo, q.hi + y.hi};
    if (const Rng all = type_range(s.ty); q.lo < all.lo || q.hi > all.hi) return s.r;
    const Rng r = meet(q, s.r);
    return r.lo <= r.hi ? r : s.r;
}

Ends Exec::ends(const Val& v, int depth) const {
    if (!v.sym) return true;
    const Sym& s = syms[v.sym];
    Ends w = s.wide;
    // what it was made of may have got a limit since then
    if (s.x.k == VK::Int && s.x.sym && depth < 4) {
        const Ends x = ends(s.x, depth + 1);
        const Rng all = s.op == SOp::Convert && s.ty ? type_range(s.ty) : Rng{0, 0}, r = s.op == SOp::Convert && s.ty ? range(s.x, s.ty) : Rng{0, 0};
        if (s.op == SOp::Convert && !s.exact && (r.lo < all.lo || r.hi > all.hi)) w = w & Ends(x.lo || x.hi, r.lo < all.lo ? x.lo : x.hi);
        else if (s.op == SOp::Convert || s.op == SOp::Div || s.op == SOp::Rem || s.op == SOp::And) w = w & x;
        else if (s.op == SOp::Add && s.y.k == VK::Int) w = w & x & (s.cmp == ExprKind::Sub ? ends(s.y, depth + 1).turned() : ends(s.y, depth + 1));
    }
    return v.mul < 0 ? w.turned() : w;
}

constexpr i128 beyond = i128{1} << 100;

Rng Exec::plain_range(const Sum& s) const {
    if (s.full) return {-beyond, beyond};
    Rng r{s.c, s.c};
    for (const Sum::Part& p : s) {
        const Rng q = now(p.sym);
        const i128 a = q.lo * p.mul, b = q.hi * p.mul;
        r.lo += min(a, b), r.hi += max(a, b);
    }
    return r;
}

// The most that a sum can be. A relation is not negative, so adding it makes the sum no smaller, and one of its symbols can go away
// with that: p is at most 4096 - n when p + n <= 4096
i128 Exec::upper(const Sum& s, int depth, int& work) const {
    i128 r = plain_range(s).hi;
    if (depth > 2 || s.full) return r;
    for (const Sum::Part& p : s) {
        int turns = 12;
        for (u32 id = syms[p.sym].relates; id && --turns;) {
            const Relation& q = relations[id];
            u32 at = 0;
            while (q.sym[at] != p.sym) ++at;
            id = q.next[at];
            const i128 k = -p.mul / q.mul[at];
            if (k <= 0 || k * q.mul[at] != -p.mul || --work < 0) continue;
            Sum t = s;
            t.c += k * q.c;
            for (u32 j = 0; j < q.n; ++j) t.add(q.sym[j], k * q.mul[j]);
            r = min(r, upper(t, depth + 1, work));
        }
    }
    return r;
}

Rng Exec::range(const Sum& s) const {
    if (s.full) return {-beyond, beyond};
    Sum other;
    other.c = -s.c;
    for (const Sum::Part& p : s) other.add(p.sym, -p.mul);
    int up = 30, down = 30;
    return {-upper(other, 0, down), upper(s, 0, up)};
}

Rng Exec::tight(const Val& v, const Type* t) const {
    const Rng r = range(v, t);
    if (!v.sym || (!syms[v.sym].exact && !syms[v.sym].relates)) return r;
    Sum s;
    spread(v, 1, s);
    const Rng q = meet(r, range(s));
    return q.lo <= q.hi ? q : r;
}

bool Exec::not_negative(const Sum& s, Ends real, int depth) {
    if (s.full || s.n > Relation::most || depth > 6) return true;
    if (!s.n) return s.c >= 0;
    if (s.n == 1) {
        const Sum::Part& p = s.parts[0];
        const Rng r = now(p.sym);
        return p.mul > 0 ? narrow(p.sym, ceil_div(-s.c, p.mul), r.hi, depth + 1, {real.lo, true}) : narrow(p.sym, r.lo, floor_div(s.c, -p.mul), depth + 1, {true, real.hi});
    }
    for (const Sum::Part& p : s)
        if (p.mul > INT64_MAX || p.mul < -INT64_MAX) return true;
    const u32 on = rather(tied(), deduced);
    int turns = 12;
    for (u32 id = syms[s.parts[0].sym].relates; id && --turns;) {  // when the same is known already, only the smaller number counts
        Relation& q = relations[id];
        u32 at = 0, same = 0;
        while (q.sym[at] != s.parts[0].sym) ++at;
        for (const Sum::Part& p : s)
            for (u32 j = 0; j < q.n; ++j) same += q.sym[j] == p.sym && q.mul[j] == p.mul;
        if (same == q.n && same == s.n) {
            if (q.c <= s.c) return true;
            q.c = s.c, q.tied = rather(q.tied, on), q.real = real;
            return relate(id, 0, depth);
        }
        id = q.next[at];
    }
    Relation q;
    const u32 id = u32(relations.size());
    q.c = s.c, q.n = s.n, q.tied = on, q.real = real;
    for (u32 k = 0; k < s.n; ++k) q.sym[k] = s.parts[k].sym, q.mul[k] = i64(s.parts[k].mul), q.next[k] = exchange(syms[q.sym[k]].relates, id);
    relations.push_back(q);
    return relate(id, 0, depth);
}

// What a relation says about each of its symbols, now that the range of one of them has changed
bool Exec::relate(u32 id, u32 but, int depth) {
    if (depth > 4) return true;
    const Relation q = relations[id];
    Rng r[Relation::most];
    i128 all = q.c;
    for (u32 k = 0; k < q.n; ++k) r[k] = now(q.sym[k]), all += max(r[k].lo * q.mul[k], r[k].hi * q.mul[k]);
    if (all < 0) return false;
    const u32 outer = deduced;
    bool can = true;
    for (u32 k = 0; k < q.n && can; ++k) {
        if (q.sym[k] == but) continue;
        // mul * x >= -rest
        const i128 m = q.mul[k], rest = all - max(r[k].lo * m, r[k].hi * m), end = m > 0 ? ceil_div(-rest, m) : floor_div(rest, -m);
        if (m > 0 ? end <= r[k].lo : end >= r[k].hi) continue;
        Ends real = q.real;
        deduced = rather(outer, q.tied);
        for (u32 j = 0; j < q.n; ++j) {
            if (j == k) continue;
            const Ends w = syms[q.sym[j]].wide;
            real = real & Ends(q.mul[j] > 0 ? w.hi : w.lo), deduced = rather(deduced, syms[q.sym[j]].bound);
        }
        can = m > 0 ? narrow(q.sym[k], end, r[k].hi, depth + 1, {bool(real), true}) : narrow(q.sym[k], r[k].lo, end, depth + 1, {true, bool(real)});
    }
    deduced = outer;
    return can;
}

bool Exec::at_most(const Val& v, const Val& end, i64 less, int depth) {
    if (v.k != VK::Int || end.k != VK::Int || (!v.sym && !end.sym)) return true;
    Sum s;
    s.c = -less;
    spread(end, 1, s), spread(v, -1, s);
    return not_negative(s, {ends(v).lo, ends(end).hi}, depth);
}

// ---- single bits -----------------------------------------------------------------------------------------------------

static constexpr u64 low_bits(u32 n) { return n >= 64 ? ~u64{0} : (u64{1} << n) - 1; }

// The least number from v on in which the known bits are what they are. False when there is none
static bool fit_up(u64& v, Bits b) {
    const u64 wrong = (v ^ b.ones) & b.known;
    if (!wrong) return true;
    u32 k = 63 - u32(std::countl_zero(wrong));
    if (!(b.ones >> k & 1))  // it has to be 0: count up further above
        for (++k;; ++k) {
            if (k > 63) return false;
            if (!((b.known | v) >> k & 1)) break;
        }
    v = (v & ~low_bits(k)) | u64{1} << k | (b.ones & low_bits(k));
    return true;
}
static bool fit_down(u64& v, Bits b) {
    u64 w = ~v;  // the same with all bits turned
    if (!fit_up(w, {b.known, b.zeros()})) return false;
    return v = ~w, true;
}

// Some bits of a number are known from now on
bool Exec::know_bits(u32 id, Bits b, int depth) {
    Sym& s = syms[id];
    const Val v = Val::of_sym(id);
    const Bits was = bits(v);
    if ((b.ones ^ was.ones) & b.known & was.known) return false;
    if (!(b.known & ~was.known) || depth > 8) return true;
    s.bits.known |= b.known, s.bits.ones |= b.ones;
    if (const Rng r = now(id); !narrow(id, r.lo, r.hi, depth + 1)) return false;
    return pass_bits(id, b, depth);
}

// And so are bits of what it was made of
bool Exec::pass_bits(u32 id, Bits b, int depth) {
    const SOp op = syms[id].op;
    const Type* t = syms[id].ty;
    const Val x = syms[id].x, y = syms[id].y;
    if (x.k != VK::Int || !x.sym || x.i || x.mul <= 0 || !std::has_single_bit(u64(x.mul))) return true;
    const u64 m = u64(y.i);
    const bool whole = range(x, syms[id].xty ? syms[id].xty : t).lo >= 0;
    switch (op) {
        case SOp::Convert: b.known &= low_bits(t->size * 8), b.ones &= b.known; break;
        case SOp::And: if (!y.cint()) return true; b.known &= m, b.ones &= m; break;
        case SOp::Or: if (!y.cint()) return true; b.known &= ~m, b.ones &= ~m; break;
        case SOp::Xor: if (!y.cint()) return true; b.ones ^= m & b.known; break;
        case SOp::Shl: if (!y.cint() || y.i < 0 || y.i > 63) return true; b.known >>= y.i, b.ones >>= y.i; break;
        case SOp::Div: case SOp::Rem: {
            if (!y.cint() || y.i <= 0 || !std::has_single_bit(m) || !whole) return true;
            const int n = std::countr_zero(m);
            if (op == SOp::Rem) b.known &= m - 1, b.ones &= m - 1;
            else b.known <<= n, b.ones <<= n;
            break;
        }
        default: return true;
    }
    const int up = std::countr_zero(u64(x.mul));
    b.known >>= up, b.ones >>= up;
    return !b.known || know_bits(x.sym, b, depth + 1);
}

// ---- arithmetic -----------------------------------------------------------------------------------------------------

void Exec::overflow(const Val& a, const Val& b, Rng r, const Type* t, const Expr* e, const char* what, bool certain) {
    // v.back() is v[v.size() - 1], and that 1 is nowhere in the program's text: what counts is the address that comes out
    if (e->kind >= ExprKind::Add && e->kind <= ExprKind::BitXor && e->b->kind == ExprKind::Int && !e->b->loc.line) return;
    On on(*this, ground.origin, ground.tied, false, source(a) | source(b));
    Rng tr = type_range(t);
    bool up = r.hi > tr.hi;
    if (!certain && up && r.lo < tr.lo) up = (tr.lo - r.lo) / 2 <= r.hi - tr.hi;
    String kind = Types::str(t), s;
    if (certain && r.one())
        s = String(what) + " gives " + num_text(r.lo) + ", which '" + kind + "' cannot hold";
    else
        s = String(what) + " can give " + num_text(up ? r.hi : r.lo) + ", but '" + kind + "' ends at " + num_text(up ? tr.hi : tr.lo);
    if (is_uns(t)) s += String(": it wraps around to ") + (up ? "a small number" : "a huge number");
    Vec<Pair<SrcLoc, String>> notes;
    for (const Val* v : {&a, &b})
        if (v->sym)
            if (const Sym& q = syms[v->sym]; q.from && q.loc.line)
                notes.push_back({q.loc, q.from & FromInput ? "the number comes from outside, here" : "the number is made here"});
    // C defines what happens to an unsigned number, and the compiler what happens to one that is smaller than an int.
    // Some programs count on it
    if (is_uns(t) || t->size < 4 || signed_wrap) {
        if (firm(a) && firm(b)) hint(up ? 190 : 191, e->loc, std::move(s), std::move(notes));
        else if (certain && loop_rests) far_fetched = true;  // whatever ends the loop is out of sight: it does so before that
    } else {
        report(up ? 190 : 191, e->loc, std::move(s), std::move(notes));
    }
}

static const char* op_text(ExprKind k) {
    switch (k) {
        case ExprKind::Add: return "this addition";
        case ExprKind::Sub: return "this subtraction";
        case ExprKind::Mul: return "this multiplication";
        case ExprKind::Shl: return "this shift";
        default: return "this";
    }
}

static u32 bit_width_of(i128 v) {
    if (v <= 0) return 0;
    const u64 above = u64(v >> 64);
    return above ? 64 + u32(std::bit_width(above)) : u32(std::bit_width(u64(v)));
}

// t[x] is so: only some x have that. So has t[x] & 4
bool Exec::looked_up(u32 id, int depth) {
    const Sym& s = syms[id];
    if (s.op == SOp::And && !(s.x.k == VK::Int && s.x.sym && s.x.mul == 1 && !s.x.i && syms[s.x.sym].op == SOp::Lookup && s.y.cint())) return true;
    const u64 mask = s.op == SOp::And ? u64(s.y.i) : ~u64{0};
    const Val p = s.op == SOp::And ? syms[s.x.sym].x : s.x;
    const Type* t = s.op == SOp::And ? syms[s.x.sym].ty : s.ty;
    const Rng r = now(p.sym), want = s.r;
    if (depth > 10 || r.hi - r.lo > 4096) return true;
    const bool not0 = s.not0;
    i128 first = r.hi + 1, last = r.lo - 1;
    bool zero = false;
    for (i128 k = r.lo; k <= r.hi; ++k) {
        const Val v = read(p.obj, i64(k * p.mul + p.i), t, nullptr);
        if (!v.cint()) return true;
        const i128 m = math(wrap_to(i64(u64(v.i) & mask), t), t);
        if (!want.has(m) || (not0 && !m)) continue;
        first = min(first, k), last = k, zero |= !k;
    }
    if (first > last) return false;
    Val x = Val::num(0);
    x.sym = p.sym, x.mul = 1;
    return narrow(p.sym, first, last, depth + 1) && (zero || exclude(x, syms[p.sym].ty, 0, depth + 1));
}

// Which bits of a number are known, and what they are: the lowest three of n * 8 + 5 make a 5, whatever n is
Bits Exec::bits(const Val& v, int depth) const {
    if (v.k != VK::Int) return {};
    if (!v.sym) return {~u64{0}, u64(v.i)};
    const Sym& s = syms[v.sym];
    Bits b = s.bits;
    if (s.ty && s.ty->size && depth < 3 && s.op != SOp::None) {
        const u64 all = low_bits(s.ty->size * 8);
        Bits x = bits(s.x, depth + 1), y = bits(s.y, depth + 1), c;
        // a number that is not negative, divided by 2, 4, 8 and so on
        const bool shifts = (s.op == SOp::Div || s.op == SOp::Rem) && s.y.cint() && s.y.i > 0 && std::has_single_bit(u64(s.y.i)) && range(s.x, s.xty).lo >= 0;
        const u64 rest = u64(s.y.i) - 1;
        switch (s.op) {
            case SOp::And: c = {(x.known & y.known) | x.zeros() | y.zeros(), x.ones & y.ones}; break;
            case SOp::Or: c = {(x.known & y.known) | x.ones | y.ones, x.ones | y.ones}; break;
            case SOp::Xor: c = {x.known & y.known, (x.ones ^ y.ones) & x.known & y.known}; break;
            case SOp::Convert: c = {x.known & all, x.ones & all}; break;
            case SOp::Shl:
                if (s.y.cint() && s.y.i >= 0 && s.y.i < 64) c = {((x.known << s.y.i) | low_bits(u32(s.y.i))) & all, (x.ones << s.y.i) & all};
                break;
            case SOp::Div:
                if (const u32 n = u32(std::countr_one(rest)); shifts) c = {n ? x.known >> n | ~(~u64{0} >> n) : x.known, x.ones >> n};
                break;
            case SOp::Rem:
                if (shifts) c = {x.known | ~rest, x.ones & rest};
                break;
            default: break;
        }
        b.known |= c.known, b.ones |= c.ones;
    }
    // a number that is not negative has zeros above
    if (s.r.lo >= 0) {
        const u64 can = low_bits(bit_width_of(s.r.hi));
        b.known |= ~can, b.ones &= can;
    }
    if (v.mul == 1 && v.i > 0 && !(u64(v.i) & ~b.zeros())) b.ones |= u64(v.i);  // where nothing was before
    else if (v.mul != 1 || v.i) {
        const u32 n = u32(std::countr_one(b.known)), k = u32(std::countr_zero(u64(v.mul)));
        const u64 sure = low_bits(n + k);
        b = {sure, (u64(v.mul) * (b.ones & low_bits(n)) + u64(v.i)) & sure};
        const i128 x = s.r.lo * v.mul + v.i, y = s.r.hi * v.mul + v.i;
        if (min(x, y) >= 0) {
            const u64 can = low_bits(bit_width_of(max(x, y)));
            b.known |= ~can, b.ones &= can;
        }
    }
    return b;
}

// Those of an address: of the lowest ones, the ones for which its object is aligned
Bits Exec::bits_of_address(const Val& p) const {
    if (p.k != VK::Ptr) return {};
    const Obj& o = obj(p.obj);
    const u32 align = o.kind == OK::Heap ? 16 : o.var && o.var->ty && !o.var->ty->is_owning() ? max<u32>(o.var->ty->align, 1) : 1;
    Val at = Val::num(p.i);
    at.sym = p.sym, at.mul = p.mul;
    Bits b = bits(at);
    b.known &= align - 1, b.ones &= align - 1;
    return b;
}

Val Exec::negate(const Val& v, const Type* t, const Expr* e) {
    if (v.k == VK::Flt) {
        if (!v.sym) return Val::flt(-v.f);
        const Sym& s = syms[v.sym];
        return derived_fp(SOp::FNeg, t, -s.fhi, -s.flo, s.wide, v, t, Val(), e->loc);
    }
    if (v.k != VK::Int) return Val::unk(v.from);
    if (!is_uns(t) && t->size >= 4) {
        Rng r = range(v, t);
        // b < a can be what a > b is made of, with a function that gives a number of its own choice
        bool made_here = e && e->a && e->a->kind == ExprKind::Call && e->a->fn && e->a->fn->runtime && interner().name(e->a->fn->name).starts_with("__ftl_");
        if (r.lo == type_range(t).lo && ends(v).lo && !made_here)
            overflow(v, Val(), {-r.hi, -r.lo}, t, e, "this negation", r.one());
    }
    Val r = linear(v, -1, 0, t, e->loc);
    r.mixed = is_uns(t);
    return r;
}

// x and x, or p->x and p->x
static bool same_place(const Expr* a, const Expr* b) {
    while (a->kind == ExprKind::Cast) a = a->a;
    while (b->kind == ExprKind::Cast) b = b->a;
    if (a->kind != b->kind) return false;
    if (a->kind == ExprKind::Var) return a->var == b->var;
    if (a->kind == ExprKind::Member) return a->ival == b->ival && a->bit_offset == b->bit_offset && same_place(a->a, b->a);
    return a->kind == ExprKind::Deref && same_place(a->a, b->a);
}

// Whether something is multiplied by a large odd number that is written in the program: that is how a hash mixes bits
static bool odd_factor(const Expr* e) {
    for (const Expr* x : {e->a, e->b}) {
        while (x && x->kind == ExprKind::Cast) x = x->a;
        if (x && x->kind == ExprKind::Int && (x->ival & 1) && u64(x->ival) > 0xffff) return true;
    }
    return false;
}

// The unknown pointer that is so far after p. The same one each time
Val Exec::counted_on(const Val& p, const Val& by) {
    Root r = root_of(p);
    if (!r.place) return {};
    r.by = arith(ExprKind::Add, r.by, by, Types::long_type, &nowhere);
    if (r.by.k != VK::Int) return {};
    Val from = syms[place_of(p)].op == SOp::At ? syms[place_of(p)].x : p, v = Val::unk(p.from);
    from.i = 0, from.origin = from.tied = 0;
    v.i = exchange(r.by.i, 0), v.origin = p.origin, v.tied = rather(p.tied, by.tied);
    if (!r.by.sym) return from.i = v.i, from.origin = v.origin, from.tied = v.tied, from;
    v.res = base(from), v.mul = 1, v.nul = again(SOp::At, {}, nullptr, from, nullptr, r.by);
    if (!v.nul) {
        u32& last = made_of_these(SOp::At, from, r.by);
        v.nul = new_sym({1, 1}, Types::int_type, 0, false, {});
        Sym& s = syms[v.nul];
        s.isnull = true, s.op = SOp::At, s.x = from, s.y = r.by, s.same = last, last = v.nul;
    }
    return v;
}

// What comes out rests on what went in
Val Exec::arith(ExprKind k, const Val& a, const Val& b, const Type* t, const Expr* e) {
    Val r = calculate(k, a, b, t, e);
    // x & 7 can be 5 whatever x is, and then nobody has to have given that
    r.origin = r.cint() && (a.sym || b.sym) ? 0 : older(a.origin, b.origin), r.tied = rather(rests_on(a), rests_on(b));
    return r;
}

Val Exec::calculate(ExprKind k, Val a, Val b, const Type* t, const Expr* e) {
    if (t->is_float() || a.k == VK::Flt || b.k == VK::Flt) return arith_fp(k, a, b, t, e);
    Src from = a.from | b.from;
    // pointers: byte offsets, and pointers that were turned into numbers
    if (a.k == VK::Ptr || b.k == VK::Ptr) {
        // whoever knows how can get the pointer back from what this gives
        auto hidden = [&] {
            if (!lib()) escapes(a), escapes(b);
            return Val::unk(from);
        };
        if (k == ExprKind::Sub && a.k == VK::Ptr && b.k == VK::Ptr) {
            if (a.obj != b.obj) {
                const Obj &x = obj(a.obj), &y = obj(b.obj);
                const auto made_elsewhere = [](const Obj& o) { return o.var && o.var->undefined; };
                if (On on = about(a, b); !lib() && !is_uns(t) && !x.opaque && !y.opaque && x.kind != OK::Other && y.kind != OK::Other && !(made_elsewhere(x) && made_elsewhere(y)))
                    hint(469, e->loc, "these pointers point into different objects, " + name(a) + " and " + name(b)
                                            + ": the distance between them means nothing");
                return Val::unk(from);
            }
            Val x = Val::num(a.i), y = Val::num(b.i);
            x.sym = a.sym, x.mul = a.mul, y.sym = b.sym, y.mul = b.mul;
            return arith(k, x, y, t, e);
        }
        if (k == ExprKind::BitAnd || k == ExprKind::BitOr || k == ExprKind::Add || k == ExprKind::Sub) {
            bool left = a.k == VK::Ptr;
            Val p = left ? a : b;
            const Val& n = left ? b : a;
            if (n.k != VK::Int || (k == ExprKind::Sub && !left)) return hidden();
            if (k == ExprKind::BitAnd || k == ExprKind::BitOr) {
                if (!n.cint()) return hidden();
                // a mark in the lowest bits, which are 0 in the address of an aligned object
                const Bits low = bits_of_address(p);
                const u64 m = u64(n.i);
                if (k == ExprKind::BitOr) return m & ~low.known ? hidden() : (p.i += i64(m & low.zeros()), p);
                if (!(m & ~low.known)) return Val::num(i64(low.ones & m));
                if (!(~m & ~low.known)) return p.i -= i64(low.ones & ~m), p;
                return i64(m) > 0 && m < 4096 ? fresh(t, from, false, e->loc, 0, i64(m)) : hidden();
            }
            i64 sign = k == ExprKind::Sub ? -1 : 1;
            if (!n.sym) return p.i += sign * n.i, p;
            // where the index comes from says nothing about what is there
            if (!p.sym) return p.sym = n.sym, p.mul = sign * n.mul, p.i += sign * n.i, p;
            if (p.sym == n.sym) {
                p.mul += sign * n.mul, p.i += sign * n.i;
                if (!p.mul) p.sym = 0;
                return p;
            }
            Val at = Val::num(0);
            at.sym = p.sym, at.mul = p.mul, at.from = p.from;
            Val sum = arith(k, at, n, Types::long_type, &nowhere);
            if (sum.k != VK::Int) return hidden();
            p.sym = sum.sym, p.mul = sum.mul, p.i += sum.i;
            return p;
        }
        return hidden();
    }
    // it can only be one number by now: keeping it as a symbol hides what the other side is
    for (Val* v : {&a, &b})
        if (v->k == VK::Int && v->sym && syms[v->sym].r.one()) {
            v->origin = so_since(*v), v->tied = rests_on(*v), v->i = wrap_to(i64(u64(v->i) + u64(v->mul) * u64(i64(syms[v->sym].r.lo))), t);
            v->sym = 0, v->mul = 0;
        }
    // a division by zero is one, whatever is divided, and nothing comes after it
    if ((k == ExprKind::Div || k == ExprKind::Rem) && b.k == VK::Int) {
        const Rng r = range(b, t);
        if (On on = about(b); can_be0(b, t)) {
            Vec<Pair<SrcLoc, String>> notes;
            if (b.sym && syms[b.sym].from) notes.push_back({syms[b.sym].loc, "the number comes from here"});
            const String what = k == ExprKind::Div ? "division" : "remainder of a division";
            report(369, e->loc, r.one() ? what + " by zero" : (k == ExprKind::Div ? "this divides" : "this takes the remainder of a division") + String(" by a number that can be zero"), std::move(notes));
        }
        if (r.one() && !r.lo) return end_way(), Val();
        if (r.has(0)) exclude(b, t, 0);
    }
    if (a.k != VK::Int || b.k != VK::Int) {
        // what is left over from dividing something unknown is still small
        if (k == ExprKind::Rem && b.cint() && b.i > 0) return fresh(t, from, false, e->loc, is_uns(t) ? 0 : 1 - i128(b.i), i128(b.i) - 1);
        if (k == ExprKind::BitAnd && (a.cint() || b.cint()))
            if (i64 m = a.cint() ? a.i : b.i; m >= 0) return fresh(t, from, false, e->loc, 0, m);
        // a bit that is set stays set, the one for the sign, too
        if (k == ExprKind::BitOr && !is_uns(t) && (a.cint() || b.cint()))
            if (i64 m = a.cint() ? a.i : b.i; m < 0) return fresh(t, from, false, e->loc, m, -1);
        // a pointer can be counted on as a number, too
        const bool address = a.k == VK::Unk && (t->is_ptr() || (t->is_integer() && t->size == target_ptr_size && base(a)));
        if (address && b.k == VK::Unk && k == ExprKind::Sub && !a.given && !b.given)
            if (const Root x = root_of(a), y = root_of(b); x.place && x.place == y.place) return arith(k, x.by, y.by, Types::long_type, e);
        if (address && !a.given && b.k == VK::Int && b.sym && (k == ExprKind::Add || k == ExprKind::Sub) && known(a, t) != 0)
            if (const Val by = k == ExprKind::Add ? b : linear(b, -1, 0, Types::long_type, e->loc); by.k == VK::Int)
                if (const Val v = counted_on(a, by); v.nul) return v;
        // n + 1 is hardly ever 0
        if ((k == ExprKind::Add || k == ExprKind::Sub) && t->is_integer() && !address && ((a.k == VK::Unk && b.cint()) || (a.cint() && b.k == VK::Unk))) {
            Val &u = a.k == VK::Unk ? a : b, n = fresh(t, u.from, false, e->loc);
            n.origin = u.origin, n.tied = u.tied, u = n;
            return arith(k, a, b, t, e);
        }
        // where an index comes from says nothing about what is there
        Val v = Val::unk(address ? a.from : from);
        if (address && (k == ExprKind::Add || k == ExprKind::Sub)) {
            v.res = a.res ? a.res : a.nul != never_null ? a.nul : 0;
            if (b.cint() && (!a.mul || own(a))) v.i = k == ExprKind::Add ? a.i + b.i : a.i - b.i;
            else v.mul = 1;
            if (b.cint() && own(a)) {
                v.mul = 1, v.nul = a.nul;
            } else if (known(a, t) != 0) {  // nobody counts on from a null pointer
                v.nul = some_place();
            }
        }
        return v;
    }
    if (t->is_ptr() && k <= ExprKind::Sub && a.cint() && b.cint() && (a.i == 0 || a.off)) {
        a.i += k == ExprKind::Sub ? -b.i : b.i, a.off = a.i != 0;
        return a;
    }
    Rng ra = range(a, t), rb = range(b, t), tr = type_range(t);
    const bool uns = is_uns(t), same = a.sym && a.sym == b.sym;
    // which ends of the result can really occur
    const Ends ea = ends(a), eb = ends(b), both = same ? Ends(false) : bool(ea) && bool(eb);
    const Ends wide = same ? both : k == ExprKind::Add ? ea & eb : k == ExprKind::Sub ? ea & eb.turned() : k == ExprKind::Mul && ra.lo >= 0 && rb.lo >= 0 ? ea & eb : both;
    bool mixed = a.mixed || b.mixed, wraps = a.wraps || b.wraps;
    auto done = [&](Val v) {
        v.from |= from, v.mixed = mixed, v.wraps = wraps;
        return v;
    };
    // What is left of a number after a division, or of its bits, is not more than it was
    auto part = [&](Val v, const Val& whole) {
        if (range(whole, t).lo >= 0 && !at_most(v, whole)) end_way();
        return done(v);
    };
    // Whether the true result can leave the type. An unsigned one wraps around, which is a bug only sometimes: a hash wants that
    // One that has a sign must not leave it: from here on it did not
    auto check = [&](Rng r) {
        if ((r.lo >= tr.lo && r.hi <= tr.hi) || t->is_ptr() || e == &nowhere) return;
        On on(*this, older(a.origin, b.origin), rather(rests_on(a), rests_on(b)));
        bool certain = r.lo > tr.hi || r.hi < tr.lo;
        if (const Ends w = same ? Ends(bool(ea)) : wide; !certain) {
            if (!w.lo) r.lo = max(r.lo, tr.lo);
            if (!w.hi) r.hi = min(r.hi, tr.hi);
            if (r.lo >= tr.lo && r.hi <= tr.hi) return;
        }
        if (uns) {
            if (mixed || t->kind == TypeKind::Bool) return;
            if (k == ExprKind::Sub && a.zero() && e->a && e->a->kind == ExprKind::Int) return;
            bool square = e->a && e->b && ((a.sym && a.sym == b.sym) || same_place(e->a, e->b));
            if (k == ExprKind::Mul && !square && (min(ra.hi, rb.hi) > 16 || odd_factor(e))) return void(mixed = true);
            if (in_loop_test) return;
            if (t->size < 4) return;
            wraps |= r.hi > tr.hi && from & (FromInput | FromRand);
        }
        overflow(a, b, r, t, e, op_text(k), certain);
    };
    switch (k) {
        case ExprKind::Add:
        case ExprKind::Sub: {
            i64 sign = k == ExprKind::Sub ? -1 : 1;
            if (a.sym && b.sym && a.sym != b.sym) {
                Rng r = sign > 0 ? Rng{ra.lo + rb.lo, ra.hi + rb.hi} : Rng{ra.lo - rb.hi, ra.hi - rb.lo};
                Sum s;
                spread(a, 1, s), spread(b, sign, s);
                Rng q = range(s);
                r = {max(r.lo, q.lo), min(r.hi, q.hi)};
                check(r);
                if (uns && sign > 0 && t->size >= 4 && !wide.hi && !mixed) r.hi = min(r.hi, tr.hi);  // see linear
                bool in = r.lo >= tr.lo && r.hi <= tr.hi;
                // everything but one symbol cancels out: (p + k) - p
                const Sum::Part* rest = nullptr;
                int parts = s.full ? 2 : 0;
                for (const Sum::Part& p : s)
                    if (p.mul) ++parts, rest = &p;
                if (in && parts < 2 && (!rest || (s.c >= INT64_MIN && s.c <= INT64_MAX && rest->mul >= INT64_MIN && rest->mul <= INT64_MAX))) {
                    Val v = Val::num(i64(u64(u128(s.c))));
                    if (rest) v.sym = rest->sym, v.mul = i64(rest->mul);
                    v.origin = older(a.origin, b.origin), v.tied = rather(rests_on(a), rests_on(b));
                    return done(v);
                }
                if (!uns && r.lo <= tr.hi && r.hi >= tr.lo) r = {max(r.lo, tr.lo), min(r.hi, tr.hi)}, in = true;
                Val v = derived(SOp::Add, t, in ? r : tr, in ? wide : Ends(wide.lo || wide.hi, r.lo < tr.lo ? wide.lo : wide.hi), a, t, b, e->loc, k);
                if (v.sym) syms[v.sym].exact |= in;
                return done(v);
            }
            if (a.sym && b.sym) {  // the same symbol
                i128 m = i128(a.mul) + sign * i128(b.mul), c = i128(a.i) + sign * i128(b.i);
                Val one = a;
                one.mul = 1, one.i = 0;
                Rng q = now(a.sym);
                i128 x = q.lo * m + c, y = q.hi * m + c;
                check(x <= y ? Rng{x, y} : Rng{y, x});
                return done(linear(one, m, c, t, e->loc));
            }
            {
                Rng r = sign > 0 ? Rng{ra.lo + rb.lo, ra.hi + rb.hi} : Rng{ra.lo - rb.hi, ra.hi - rb.lo};
                check(r);
                if (!uns && (a.sym || b.sym) && (r.lo < tr.lo || r.hi > tr.hi) && r.lo <= tr.hi && r.hi >= tr.lo) {
                    if (a.sym) limit(a, t, tr.lo - sign * rb.lo, tr.hi - sign * rb.lo);
                    else sign > 0 ? limit(b, t, tr.lo - ra.lo, tr.hi - ra.lo) : limit(b, t, ra.lo - tr.hi, ra.lo - tr.lo);
                }
            }
            if (!a.sym && !b.sym) return done(Val::num(wrap_to(sign > 0 ? i64(u64(a.i) + u64(b.i)) : i64(u64(a.i) - u64(b.i)), t)));
            if (a.sym) return done(linear(a, 1, sign * rb.lo, t, e->loc));
            return done(linear(b, sign, ra.lo, t, e->loc));
        }
        case ExprKind::Mul: {
            if (!a.sym && !b.sym) {
                u128 none;
                (void)none;
                check({ra.lo * rb.lo, ra.lo * rb.lo});
                return done(Val::num(wrap_to(i64(u64(a.i) * u64(b.i)), t)));
            }
            Rng r;
            if (a.sym && a.sym == b.sym && a.mul == b.mul && a.i == b.i) {
                i128 x = ra.lo * ra.lo, y = ra.hi * ra.hi;
                r = {ra.has(0) ? 0 : min(x, y), max(x, y)};
            } else {
                // up to 64 bits times 64 bits: keep the corners inside of 128
                auto cut = [](i128 v) { return std::clamp(v, -(i128{1} << 63), (i128{1} << 63)); };
                i128 c[4] = {cut(ra.lo) * cut(rb.lo), cut(ra.lo) * cut(rb.hi), cut(ra.hi) * cut(rb.lo), cut(ra.hi) * cut(rb.hi)};
                r = {min(min(c[0], c[1]), min(c[2], c[3])), max(max(c[0], c[1]), max(c[2], c[3]))};
            }
            check(r);
            if (!a.sym) return done(linear(b, ra.lo, 0, t, e->loc));
            if (!b.sym) return done(linear(a, rb.lo, 0, t, e->loc));
            bool in = r.lo >= tr.lo && r.hi <= tr.hi;
            return done(derived(SOp::Mul, t, in ? r : tr, same ? Ends(bool(ea)) : wide, a, t, b, e->loc));
        }
        case ExprKind::Div:
        case ExprKind::Rem: {
            bool div = k == ExprKind::Div;
            On on = about(a, b);
            if (!uns && t->size >= 4 && ra.lo == tr.lo && possible(a, t, tr.lo) && possible(b, t, -1) && ea.lo && bool(eb))
                report(190, e->loc, "dividing the least number by -1 gives one more than '" + Types::str(t) + "' can hold");
            if (!a.sym && !b.sym) {
                if (uns) {
                    u64 x = u64(a.i), y = u64(b.i);
                    return done(Val::num(wrap_to(i64(div ? x / y : x % y), t)));
                }
                if (b.i == -1) return done(Val::num(div ? wrap_to(i64(0 - u64(a.i)), t) : 0));
                return done(Val::num(div ? a.i / b.i : a.i % b.i));
            }
            if (!b.sym) {
                i128 c = rb.lo;
                if (div && c == 1) return done(a);
                if (a.sym && c > 0 && a.mul % i64(c) == 0 && ra.lo >= 0) {
                    if (!div) return done(Val::num(i64(i128{a.i} - floor_div(a.i, c) * c)));
                    Val v = a;
                    v.mul /= i64(c), v.i = i64(floor_div(a.i, c)), v.res = 0;
                    return done(v);
                }
                if (div) {
                    i128 x = ra.lo / c, y = ra.hi / c;
                    const Val v = derived(SOp::Div, t, {min(x, y), max(x, y)}, c < 0 ? ea.turned() : ea, a, t, b, e->loc);
                    if (Sum s; v.sym && c > 0 && ra.lo >= 0 && c < INT32_MAX) {  // c * v <= a < c * (v + 1)
                        spread(a, 1, s), spread(v, -c, s);
                        if (!not_negative(s)) end_way();
                        s = {}, s.c = c - 1, spread(a, -1, s), spread(v, c, s);
                        if (!not_negative(s)) end_way();
                    }
                    return done(v);
                }
                i128 m = c < 0 ? -c : c;
                if (ra.lo >= 0 && ra.hi < m) return done(a);
                bool all = ra.hi - ra.lo >= m;
                return part(derived(SOp::Rem, t, {ra.lo >= 0 ? 0 : max(ra.lo, 1 - m), ra.hi <= 0 ? 0 : min(ra.hi, m - 1)},
                                    bool(ea) && all && (a.mul == 1 || a.mul == -1), a, t, b, e->loc), a);
            }
            if (div) {
                i128 m = max(ra.hi < 0 ? -ra.hi : ra.hi, ra.lo < 0 ? -ra.lo : ra.lo);
                return done(derived(SOp::None, t, {ra.lo >= 0 && rb.lo >= 0 ? 0 : max(tr.lo, -m), min(tr.hi, m)}, false, a, t, b, e->loc, k));
            }
            i128 m = max(rb.hi < 0 ? -rb.hi : rb.hi, rb.lo < 0 ? -rb.lo : rb.lo) - 1;
            const Val v = derived(SOp::None, t, {ra.lo >= 0 ? 0 : max(ra.lo, -m), ra.hi <= 0 ? 0 : min(ra.hi, m)}, false, a, t, b, e->loc, k);
            if (ra.lo >= 0 && rb.lo > 0 && !at_most(v, b, 1)) end_way();
            return part(v, a);
        }
        case ExprKind::Shl:
        case ExprKind::Shr: {
            const Rng rs = b.sym ? range(b, Types::long_type) : Rng{b.i, b.i};
            i128 n = max<u32>(bits_of(t), 32);
            if (rs.lo >= n || rs.hi < 0 || (rs.lo < 0 && eb.lo) || (rs.hi >= n && eb.hi)) {
                bool certain = rs.lo >= n || rs.hi < 0;
                On on = about(b);
                report(1335, e->loc, String(certain ? "shifting by " : "this can shift by ") + num_text(rs.hi >= n && (certain || eb.hi) ? rs.hi : rs.lo)
                                         + ": '" + Types::str(t) + "' has only " + num_text(n) + " bits");
                if (certain) return Val::unk(from);
            }
            if (b.sym) limit(b, Types::long_type, 0, n - 1);  // from here on it was not
            if (uns && k == ExprKind::Shl && !a.sym && a.i & (a.i - 1)) mixed = true;  // more than a power of two
            if (b.sym) return done(derived(SOp::None, t, tr, false, a, t, b, e->loc, k));
            i64 s = b.i & (t->size == 8 ? 63 : 31);
            if (k == ExprKind::Shl) {
                if (!a.sym) return done(Val::num(wrap_to(i64(u64(a.i) << s), t)));
                Rng r{ra.lo << s, ra.hi << s};
                if ((r.lo >= tr.lo && r.hi <= tr.hi) || (uns && s < 4 && !a.mixed && !ea.hi)) return done(linear(a, i128{1} << s, 0, t, e->loc));
                mixed = true;
                return done(derived(SOp::Shl, t, tr, bool(ea), a, t, b, e->loc));
            }
            if (!a.sym) return done(Val::num(uns ? i64(u64(a.i) >> s) : a.i >> s));
            if (s < 63 && a.mul % (i64{1} << s) == 0) {
                Val v = a;
                v.mul >>= s, v.i >>= s, v.res = 0;
                return done(v);
            }
            return part(derived(SOp::Div, t, {ra.lo >> s, ra.hi >> s}, ea, a, t, Val::num(i64{1} << s), e->loc), a);
        }
        case ExprKind::BitAnd:
            if (!a.sym && !b.sym) return done(Val::num(wrap_to(a.i & b.i, t)));
            if (Bits x = bits(a), y = bits(b); true) {
                if (!~((x.known & y.known) | x.zeros() | y.zeros())) return done(Val::num(wrap_to(i64(x.ones & y.ones), t)));
                if (!~(x.zeros() | y.ones)) return done(a);
                if (!~(y.zeros() | x.ones)) return done(b);
            }
            if (i64 rest = t->size == 4 ? INT32_MAX : INT64_MAX; a.sym && syms[a.sym].op == SOp::FBits && b.cint() && b.i == rest && t->size >= 4)
                return derived(SOp::FAbsBits, t, {0, rest}, false, syms[a.sym].x, syms[a.sym].xty, Val(), e->loc);  // all but the sign
            if (!a.sym || !b.sym) {
                const Val &m = a.sym ? b : a, &x = a.sym ? a : b;
                const Rng &rm = a.sym ? rb : ra, &rx = a.sym ? ra : rb;
                if (rm.lo == 0) return done(Val::num(0));
                if (rm.lo > 0 || uns) {
                    // the lowest bits of numbers whose other bits are all the same, such as one without its sign
                    if (((rm.lo + 1) & rm.lo) == 0)
                        if (i128 q = floor_div(rx.lo, rm.lo + 1); q == floor_div(rx.hi, rm.lo + 1)) return done(linear(x, 1, -q * (rm.lo + 1), t, e->loc));
                    i128 hi = rx.lo >= 0 && rx.hi < rm.lo ? (i128{1} << bit_width_of(rx.hi)) - 1 : rm.lo;
                    const Val v = derived(SOp::And, t, {0, min(hi, rm.lo)}, bool(ends(x)), x, t, m, e->loc);
                    // (n + 7) & ~7 is not much less than n
                    if (const u64 off = ~u64(m.i) & low_bits(t->size * 8); v.sym && rx.lo >= 0 && rx.hi <= rm.lo + off && !(off & (off + 1)) && off < 1 << 20)
                        if (Sum s; true) {
                            s.c = i64(off), spread(v, 1, s), spread(x, -1, s);
                            if (!not_negative(s)) end_way();
                        }
                    return part(v, x);
                }
                if (rm.lo == -1) return done(x);
            }
            if (ra.lo >= 0 || rb.lo >= 0)
                return done(derived(SOp::And, t, {0, ra.lo >= 0 && rb.lo >= 0 ? min(ra.hi, rb.hi) : ra.lo >= 0 ? ra.hi : rb.hi}, false, a, t, b, e->loc));
            return done(derived(SOp::And, t, tr, false, a, t, b, e->loc));
        case ExprKind::BitOr:
        case ExprKind::BitXor: {
            if (!a.sym && !b.sym) return mixed |= uns, done(Val::num(wrap_to(k == ExprKind::BitOr ? a.i | b.i : a.i ^ b.i, t)));
            if (a.zero()) return done(b);
            if (b.zero()) return done(a);
            if (!a.sym != !b.sym) {
                const Val &x = a.sym ? a : b, &c = a.sym ? b : a;
                const Bits low = bits(x);
                const u64 m = u64(c.i);
                const i128 more = i128{i64(m & low.zeros())} - (k == ExprKind::BitXor ? i64(m & low.ones) : 0);
                if (Rng r = a.sym ? ra : rb; !(m & ~low.known) && c.i > 0 && r.lo + more >= tr.lo && r.hi + more <= tr.hi) return done(linear(x, 1, more, t, e->loc));
            }
            // the sign says something on its own
            if (!uns && t->size == 8 && b.cint() && b.i == INT64_MIN && ra.lo >= 0) return done(linear(a, 1, INT64_MIN, t, e->loc));
            mixed = true;
            if (ra.lo >= 0 && rb.lo >= 0) {
                i128 hi = (i128{1} << max(bit_width_of(ra.hi), bit_width_of(rb.hi))) - 1;
                return done(derived(k == ExprKind::BitOr ? SOp::Or : SOp::Xor, t, {k == ExprKind::BitOr ? max(ra.lo, rb.lo) : 0, min(hi, tr.hi)}, wide, a, t, b, e->loc));
            }
            if (k == ExprKind::BitOr && !uns && (ra.hi < 0 || rb.hi < 0))
                return done(derived(SOp::Or, t, {max(ra.hi < 0 ? ra.lo : tr.lo, rb.hi < 0 ? rb.lo : tr.lo), -1}, false, a, t, b, e->loc));
            return done(derived(k == ExprKind::BitOr ? SOp::Or : SOp::Xor, t, tr, wide, a, t, b, e->loc));
        }
        default: return Val::unk(from);
    }
}

Val Exec::arith_fp(ExprKind k, const Val& a, const Val& b, const Type* t, const Expr* e) {
    Src from = a.from | b.from;
    bool zero = b.cflt() && b.f == 0;
    if (k == ExprKind::Div && b.k == VK::Flt) {
        const Sym* s = b.sym ? &syms[b.sym] : nullptr;
        bool can = s && s->flo <= 0 && s->fhi >= 0 && !s->not0 && s->wide;
        if (zero || can) {
            Vec<Pair<SrcLoc, String>> notes;
            if (s && s->from) notes.push_back({s->loc, "the number comes from here"});
            hint(369, e->loc, zero ? "division by zero" : "this divides by a number that can be zero", std::move(notes));
        }
        if (s) syms[b.sym].not0 = true;
    }
    if (a.k != VK::Flt || b.k != VK::Flt) return Val::unk(from);
    auto apply = [k](f64 x, f64 y) {
        switch (k) {
            case ExprKind::Add: return x + y;
            case ExprKind::Sub: return x - y;
            case ExprKind::Mul: return x * y;
            default: return x / y;
        }
    };
    if (k > ExprKind::Div) return Val::unk(from);
    bool single = t->kind == TypeKind::Float;
    if (!a.sym && !b.sym) {
        Val v = Val::flt(single ? f64(f32(apply(a.f, b.f))) : apply(a.f, b.f));
        v.from = from;
        return v;
    }
    f64 al = a.sym ? syms[a.sym].flo : a.f, ah = a.sym ? syms[a.sym].fhi : a.f;
    f64 bl = b.sym ? syms[b.sym].flo : b.f, bh = b.sym ? syms[b.sym].fhi : b.f;
    if (k == ExprKind::Div && bl <= 0 && bh >= 0) return derived_fp(SOp::FDiv, t, -INFINITY, INFINITY, false, a, t, b, e->loc);
    f64 c[4] = {apply(al, bl), apply(al, bh), apply(ah, bl), apply(ah, bh)};
    f64 lo = c[0], hi = c[0];
    for (f64 x : c) lo = x < lo ? x : lo, hi = x > hi ? x : hi;
    return derived_fp(k == ExprKind::Add ? SOp::FAdd : k == ExprKind::Sub ? SOp::FSub : k == ExprKind::Mul ? SOp::FMul : SOp::FDiv, t, lo, hi,
                      ends_real(a) && ends_real(b), a, t, b, e->loc);
}

// ---- comparisons ----------------------------------------------------------------------------------------------------

static ExprKind opposite(ExprKind k) {
    switch (k) {
        case ExprKind::Eq: return ExprKind::Ne;
        case ExprKind::Ne: return ExprKind::Eq;
        case ExprKind::Lt: return ExprKind::Ge;
        case ExprKind::Ge: return ExprKind::Lt;
        case ExprKind::Gt: return ExprKind::Le;
        default: return ExprKind::Gt;
    }
}
// the same with the sides exchanged
static ExprKind turned(ExprKind k) {
    switch (k) {
        case ExprKind::Lt: return ExprKind::Gt;
        case ExprKind::Le: return ExprKind::Ge;
        case ExprKind::Gt: return ExprKind::Lt;
        case ExprKind::Ge: return ExprKind::Le;
        default: return k;
    }
}
template <class T> static bool holds(ExprKind k, T a, T b) {
    switch (k) {
        case ExprKind::Eq: return a == b;
        case ExprKind::Ne: return a != b;
        case ExprKind::Lt: return a < b;
        case ExprKind::Le: return a <= b;
        case ExprKind::Gt: return a > b;
        default: return a >= b;
    }
}

bool Exec::possible(const Val& v, const Type* t, i128 c) const {
    if (!range(v, t).has(c)) return false;
    if (!v.sym) return true;
    const Sym& s = syms[v.sym];
    i128 d = c - v.i;
    if (v.mul != 1) {
        if (d % v.mul) return false;
        d /= v.mul;
    }
    if (s.not0 && d == 0) return false;
    for (u8 k = 0; k < s.n_except; ++k)
        if (s.except[k] == d) return false;
    return !((u64(d) ^ s.bits.ones) & s.bits.known);
}

static bool names(const Expr* e, const Var* v) {
    if (!e) return false;
    if (e->kind == ExprKind::Var) return e->var == v;
    return names(e->a, v) || names(e->b, v);
}

// Whether the condition of a loop also compares its counter in another place than e: i < n && i < 10
static bool other_limit(const Expr* test, const Expr* e, const Expr* counter) {
    while (counter && counter->kind == ExprKind::Cast) counter = counter->a;
    if (!test || !counter || counter->kind != ExprKind::Var) return false;
    if (test->kind == ExprKind::LogAnd) return other_limit(test->a, e, counter) || other_limit(test->b, e, counter);
    bool compares = test->kind == ExprKind::Lt || test->kind == ExprKind::Le || test->kind == ExprKind::Gt || test->kind == ExprKind::Ge || test->kind == ExprKind::Ne;
    return test != e && compares && names(test, counter->var);
}

// What was found out about two numbers may answer a comparison of them that was left open before
void Exec::answer(u32 id) {
    const Sym& s = syms[id];
    if (s.r.one() || s.x.k != VK::Int || s.y.k != VK::Int) return;
    Rng a = range(s.x, s.xty), b = range(s.y, s.xty);
    bool below = a.hi < b.lo, above = a.lo > b.hi, upto = a.hi <= b.lo, from = a.lo >= b.hi;
    int r = -1;
    switch (s.cmp) {
        case ExprKind::Eq: r = below || above ? 0 : a.one() && b.one() && a.lo == b.lo ? 1 : -1; break;
        case ExprKind::Ne: r = below || above ? 1 : a.one() && b.one() && a.lo == b.lo ? 0 : -1; break;
        case ExprKind::Lt: r = below ? 1 : from ? 0 : -1; break;
        case ExprKind::Le: r = upto ? 1 : above ? 0 : -1; break;
        case ExprKind::Gt: r = above ? 1 : upto ? 0 : -1; break;
        default: r = from ? 1 : below ? 0 : -1; break;
    }
    if (r >= 0 && syms[id].r.has(r)) syms[id].r = {r, r};
}

// Whether a number is the length of a text, or was made from one: whoever walks over a text needs no other limit
bool Exec::of_length(const Val& v) const {
    if (!v.sym) return false;
    const Sym& s = syms[v.sym];
    return s.op == SOp::Length || ((s.op == SOp::Convert || s.op == SOp::Add) && (of_length(s.x) || of_length(s.y)));
}

// Whether the loop counts x down: while (n > 0) { ...; --n; }
static bool counts_down(const Stmt* loop, const Expr* x) {
    while (x->kind == ExprKind::Cast) x = x->a;
    if (x->kind == ExprKind::PreInc || x->kind == ExprKind::PostInc) return x->ival < 0;
    bool r = false;
    each_expr(loop, [&](const Expr* e) {
        if (e->kind == ExprKind::PreInc || e->kind == ExprKind::PostInc) r |= e->ival < 0 && same_place(e->a, x);
        else if (e->kind == ExprKind::Assign && e->b->kind == ExprKind::Sub) r |= same_place(e->a, x) && same_place(e->b->a, x);
    });
    return r;
}

Val Exec::compare(ExprKind k, const Val& a, const Val& b, const Type* t, const Expr* e) {
    Src from = a.from | b.from;
    if (!pending.empty() && !lib()) std::erase_if(pending, [&](const Pending& p) { return p.sym && (p.sym == a.sym || p.sym == b.sym); });
    if (in_loop_test && !lib())
        for (const Val* v : {&a, &b})
            if (v->k == VK::Int && v->sym && (v->from & (FromInput | FromRand)) && ends(*v).hi && range(*v, t).hi >= INT32_MAX
                && (v == &b ? k == ExprKind::Lt || k == ExprKind::Le || k == ExprKind::Ne : (k == ExprKind::Gt || k == ExprKind::Ge || k == ExprKind::Ne) && (!b.cint() || counts_down(tested, e->a)))
                && !of_length(*v) && !other_limit(loop_test, e, v == &b ? e->a : e->b))
                hint(606, e->loc, "how often this loop runs comes from outside, without a limit: up to " + num_text(range(*v, t).hi) + " times",
                       {{syms[v->sym].loc, "the number comes from here"}});
    if (a.res || b.res) {
        asks_handle(a, b, e), asks_handle(b, a, e);
        for (const Val* v : {&a, &b})
            if (v->k == VK::Int && v->res && res[v->res].kind == Resource::Handle && t->size == 8) t = Types::long_type;  // INVALID_HANDLE_VALUE is -1
    }
    auto open = [&] {
        // the same question again, or its opposite
        if (a.k != VK::Flt) {
            int steps_left = 24;
            for (u32 id = made_of_these(SOp::Cmp, a, b); id && --steps_left; id = syms[id].same) {
                const Sym& s = syms[id];
                if (s.op != SOp::Cmp || is_uns(s.xty) != is_uns(t) || s.xty->size != t->size) continue;
                ExprKind asked_then = alike(s.x, a) && alike(s.y, b) ? s.cmp : alike(s.x, b) && alike(s.y, a) ? turned(s.cmp) : ExprKind{};
                if (asked_then != k && asked_then != opposite(k)) continue;
                Val v = Val::num(asked_then != k);
                v.sym = id, v.mul = asked_then == k ? 1 : -1, v.from = from;
                return v;
            }
        }
        return derived(SOp::Cmp, Types::int_type, {0, 1}, true, a, t, b, e->loc, k);
    };
    if (a.k == VK::Ptr || b.k == VK::Ptr || ((a.nul || b.nul) && (a.zero() || b.zero()))) {
        if (a.k == VK::Ptr && b.k == VK::Ptr) {
            if (a.obj == b.obj) {
                Val x = Val::num(a.i), y = Val::num(b.i);
                x.sym = a.sym, x.mul = a.mul, x.from = a.from, x.origin = a.origin, x.tied = a.tied;
                y.sym = b.sym, y.mul = b.mul, y.from = b.from, y.origin = b.origin, y.tied = b.tied;
                return compare(k, x, y, Types::long_type, e);
            }
            // each stands for one place, whether it is known what is there or not
            const auto own = [&](const Val& v) { const Obj& o = obj(v.obj); return !o.opaque || o.kind == OK::Heap || o.kind == OK::Local || o.kind == OK::Global; };
            if ((k == ExprKind::Eq || k == ExprKind::Ne) && own(a) && own(b))
                return Val::num(k == ExprKind::Ne);
            // nobody knows which one comes first, but a set of them has to get the same answer each time
            if (own(a) && own(b)) return Val::num(holds(k, i64(a.obj), i64(b.obj)));
            return Val::unk(from);
        }
        bool left = a.k == VK::Ptr || (a.nul && b.k != VK::Ptr);
        const Val &p = left ? a : b, &n = left ? b : a;
        if (n.k == VK::Unk && p.k == VK::Ptr && (k == ExprKind::Eq || k == ExprKind::Ne)) return open();
        // one of them comes first, also when they are compared the other way round
        if (n.k == VK::Unk && p.k == VK::Ptr) return left && (k == ExprKind::Lt || k == ExprKind::Ge) ? open() : compare((k == ExprKind::Lt || k == ExprKind::Le) == left ? ExprKind::Lt : ExprKind::Ge, p, n, t, e);
        if (n.k != VK::Int) return Val::unk(from);
        if (!n.zero()) return k == ExprKind::Eq || k == ExprKind::Ne ? Val::num(k == ExprKind::Ne) : Val::unk(from);
        if (k != ExprKind::Eq && k != ExprKind::Ne) return Val::num(holds(k, left, !left));
        const Expr* asks = left ? e->a : e->b;
        while (asks && asks->kind == ExprKind::Cast) asks = asks->a;
        // the compiler asks that by itself where a variable ends, and a loop has to when it goes on to the next one
        auto has_to = [&] {
            const Expr* x = asks;
            while (x->kind == ExprKind::Member || x->kind == ExprKind::Deref || x->kind == ExprKind::Cast) x = x->a;
            if (x->kind != ExprKind::Var) return false;
            if (x->var->loc.line == e->loc.line && x->var->loc.col == e->loc.col) return true;
            if (in_loop_test)
                for (const Change& c : changes_of(tested))
                    if (c.var == x->var && c.what != Change::Open) return true;
            return false;
        };
        if (p.nul && syms[p.nul].used.line && !lib() && syms[p.nul].used_in == frames.back().id && asks
            && (syms[p.nul].used_by ? same_place(asks, syms[p.nul].used_by) : asks->kind == ExprKind::Var) && !has_to()) {
            hint(476, e->loc, "this checks whether the pointer is null, but it was used before that", {{syms[p.nul].used, "it was used here"}});
            syms[p.nul].used = {};
        }
        if (!p.nul || syms[p.nul].r.lo == 1 || inside(p)) return Val::num(k == ExprKind::Ne);
        if (syms[p.nul].r.hi == 0) return Val::num(k == ExprKind::Eq);
        if (p.moot && !has_to_end()) return syms[p.nul].asked = true, Val::num(k == ExprKind::Ne);
        return open();
    }
    // two pointers that nothing is known about, other than how far they are from each other
    if (a.k == VK::Unk && b.k == VK::Unk && place_of(a) && place_of(b) && !a.given && !b.given) {
        // there would not be two global variables if they led to the same, unless this file has one and asks that by name
        const Var *x = syms[place_of(a)].of, *y = syms[place_of(b)].of;
        const auto names = [](const Expr* n) { while (n && n->kind == ExprKind::Cast) n = n->a; return n && n->kind == ExprKind::Var && n->var->global; };
        if (x && y && x != y && ((x->undefined && y->undefined) || !names(e->a) || !names(e->b)) && (k == ExprKind::Eq || k == ExprKind::Ne)) return Val::num(k == ExprKind::Ne);
        const Root r = root_of(a), q = root_of(b);
        return r.place == q.place ? compare(k, r.by, q.by, Types::long_type, e) : open();
    }
    if (a.k == VK::Flt && b.k == VK::Flt) {
        if (!a.sym && !b.sym) return Val::num(holds(k, a.f, b.f));
        return open();
    }
    if (a.k != VK::Int || b.k != VK::Int) return Val::unk(from);
    if (!a.sym && !b.sym) {
        if (i128 d = math(a.i, t) - math(b.i, t); in_loop_test) to_go = d < 0 ? -d : d;
        question(u64(a.i)), question(u64(b.i));
        return Val::num(is_uns(t) ? holds(k, u64(a.i), u64(b.i)) : holds(k, a.i, b.i));
    }
    if (a.sym == b.sym && a.mul == b.mul) return Val::num(holds(k, a.i, b.i));
    Rng ra = tight(a, t), rb = tight(b, t);
    if (a.sym && b.sym) {
        // what is known about one of them may say more about the other: compare their difference with 0
        Sum s;
        spread(a, 1, s), spread(b, -1, s);
        Rng d = range(s);
        if (d.lo > 0 || d.hi < 0 || d.one()) return Val::num(holds(k, d.lo > 0 ? 1 : d.hi < 0 ? -1 : 0, 0));
        if ((k == ExprKind::Lt && d.lo == 0) || (k == ExprKind::Gt && d.hi == 0)) return Val::num(0);
        if ((k == ExprKind::Ge && d.lo == 0) || (k == ExprKind::Le && d.hi == 0)) return Val::num(1);
    }
    switch (k) {
        case ExprKind::Eq:
        case ExprKind::Ne:
            if (ra.hi < rb.lo || rb.hi < ra.lo || (rb.one() && !possible(a, t, rb.lo)) || (ra.one() && !possible(b, t, ra.lo)))
                return Val::num(k == ExprKind::Ne);
            break;
        case ExprKind::Lt:
            if (ra.hi < rb.lo) return Val::num(1);
            if (ra.lo >= rb.hi) return Val::num(0);
            break;
        case ExprKind::Le:
            if (ra.hi <= rb.lo) return Val::num(1);
            if (ra.lo > rb.hi) return Val::num(0);
            break;
        case ExprKind::Gt:
            if (ra.lo > rb.hi) return Val::num(1);
            if (ra.hi <= rb.lo) return Val::num(0);
            break;
        default:
            if (ra.lo >= rb.hi) return Val::num(1);
            if (ra.hi < rb.lo) return Val::num(0);
            break;
    }
    return open();
}

// What it was before somebody may have changed what it comes from
Rng Exec::before(const Val& v, int depth) const {
    if (v.k == VK::Int && !v.sym) return {v.i, v.i};
    const Rng any{-beyond, beyond};
    if (v.nul) return {syms[v.nul].r.lo, syms[v.nul].was ? 0 : beyond};
    if (v.k != VK::Int || depth > 5) return any;
    const Sym& s = syms[v.sym];
    Rng q = now(v.sym);
    if (s.was) {
        q = range(olds[s.was].v, s.ty ? s.ty : Types::long_type);
    } else if (s.op == SOp::Convert || s.op == SOp::Not || s.op == SOp::Cmp || (s.op == SOp::And && s.y.cint())) {
        const Rng x = before(s.x, depth + 1), y = before(s.y, depth + 1);
        const auto no = [&](bool never, bool always) { return never ? Rng{0, 0} : always ? Rng{1, 1} : Rng{0, 1}; };
        switch (s.op == SOp::Cmp ? s.cmp : ExprKind{}) {
            case ExprKind::Eq: q = no(x.hi < y.lo || y.hi < x.lo, x.one() && y.one() && x.lo == y.lo); break;
            case ExprKind::Ne: q = no(x.one() && y.one() && x.lo == y.lo, x.hi < y.lo || y.hi < x.lo); break;
            case ExprKind::Lt: q = no(x.lo >= y.hi, x.hi < y.lo); break;
            case ExprKind::Le: q = no(x.lo > y.hi, x.hi <= y.lo); break;
            case ExprKind::Gt: q = no(x.hi <= y.lo, x.lo > y.hi); break;
            case ExprKind::Ge: q = no(x.hi < y.lo, x.lo >= y.hi); break;
            default:
                if (s.op == SOp::Not) q = no(!x.has(0), x.one() && !x.lo);
                else if (s.op == SOp::And) { if (x.one()) q.lo = q.hi = x.lo & s.y.i; }
                else if (s.ty && fits(x, type_range(s.ty)) && fits(x, q)) q = x;
        }
    }
    const i128 a = q.lo * v.mul + v.i, b = q.hi * v.mul + v.i;
    return {min(a, b), max(a, b)};
}

// m is a guess about v that is not what was known before
void Exec::against(Made& m, const Val& v, int depth) {
    const u32 id = v.nul ? v.nul : v.sym;
    if (!id || depth > 5) return;
    const Sym s = syms[id];
    if (!s.was) return against(m, s.x, depth + 1), against(m, s.y, depth + 1);
    const Val old = olds[s.was].v;
    u32 on = rests_on(old);
    // a guess that only said what was known before it is none
    for (Val v = old; v.sym && syms[v.sym].was;) {
        const Rng now = range(v, Types::long_type), then = range(v = olds[syms[v.sym].was].v, Types::long_type);
        if (now.lo != then.lo || now.hi != then.hi) break;
        on = rests_on(v);
    }
    m.changed = true, m.aside |= !olds[s.was].answer, m.against = rather(m.against, on);
}

int Exec::known(const Val& v, const Type* t) const {
    switch (v.k) {
        case VK::Int:
            if (!v.sym) return v.i != 0;
            if (!possible(v, t, 0)) return 1;
            return range(v, t).one() ? 0 : -1;
        case VK::Flt: return v.sym ? -1 : v.f != 0;
        case VK::Ptr:
        case VK::Unk:
            if (!v.nul) return v.k == VK::Ptr ? 1 : -1;
            if (inside(v)) return 1;
            return syms[v.nul].r.lo == 1 ? 1 : syms[v.nul].r.hi == 0 ? 0 : v.moot && !has_to_end() ? 1 : -1;  // a loop has to end
        default: return -1;
    }
}

// ---- what a condition says ------------------------------------------------------------------------------------------
// Each of these answers whether this can be so at all

bool Exec::narrow(u32 id, i128 lo, i128 hi, int depth, Ends real) {
    Sym& s = syms[id];
    s.wide = s.wide & real;
    if (lo <= s.r.lo && hi >= s.r.hi && !(s.bits.known && s.r.lo >= 0)) return true;
    lo = max(lo, s.r.lo), hi = min(hi, s.r.hi);
    if (Val v = Val::num(0); lo >= 0 && lo <= hi && hi <= i128(~u64{0})) {
        v.sym = id, v.mul = 1;
        const Bits b = bits(v);
        u64 l = u64(lo), h = u64(hi);
        if (!fit_up(l, b) || !fit_down(h, b)) return false;
        lo = l, hi = h;
    }
    if (lo == s.r.lo && hi == s.r.hi) return true;
    noted(id);
    auto gone = [&](i128 v) {
        if (s.not0 && v == 0) return true;
        for (u8 k = 0; k < s.n_except; ++k)
            if (s.except[k] == v) return true;
        return false;
    };
    while (lo <= hi && gone(lo)) ++lo;
    while (lo <= hi && gone(hi)) --hi;
    if (lo > hi) return false;
    pinned += lo == hi && !s.r.one() && !s.isnull && s.op == SOp::None && !(s.from & ~FromSystem);
    s.r = {lo, hi};
    if (!guesses.empty() || deduced) s.bound = rather(s.bound, rather(tied(), deduced));
    if (s.isnull && hi == 0) s.origin = epoch, s.forks = forks, s.tied = two ? several : rather(tied(), deduced);
    if (s.isnull && hi == 0 && s.revive) {
        Obj& o = obj(s.revive);
        if (o.freed) o.freed = false, ++heap_live;
    }
    if (s.isnull && hi == 0)
        for (u32 old : s.revive_syms) syms[old].gone = {};
    if (s.isnull && s.count && !(hi == 0 ? narrow(s.count, 0, s.nth, depth + 1) : lo == 1 ? narrow(s.count, s.nth + 1, INT32_MAX, depth + 1) : true)) return false;
    if (s.isnull && hi == 0 && s.revive_res) res[s.revive_res].escaped = s.escapes;
    // who got so many bytes did not ask for more than there can be
    if (s.isnull && lo == 1 && s.nomem)
        if (const Val size = syms[id].x; size.k == VK::Int && !had_memory(size, depth + 1)) return false;
    if (s.isnull && hi == 0 && s.nomem) {
        refused = true;
        for (const Var* v : prog.globals)
            if (v->name == error_name) { Obj& o = obj(global_obj(v)); o.scalar = true, o.v = Val::num(ENOMEM), ++o.ver; }
        // there is always room for nothing
        if (const Val size = syms[id].x; size.k == VK::Int && !limit(size, Types::ulong_type, 1, INT64_MAX, depth + 1)) return false;
    }
    if (depth > 12) return true;
    int turns = 12;
    for (u32 k = s.relates; k && --turns;) {
        if (!relate(k, id, depth + 1)) return false;
        const Relation& q = relations[k];
        u32 at = 0;
        while (q.sym[at] != id) ++at;
        k = q.next[at];
    }
    if (syms[id].in_text && !char_seen(id, depth + 1)) return false;
    if (syms[id].isnull && lo == 1 && !syms[id].nomem && syms[id].op != SOp::OneOf && !at_most(syms[id].x, syms[id].y, 1, depth + 1)) return false;  // it was found, and so it is in there
    const SOp op = syms[id].op;
    if (op == SOp::Add && syms[id].exact) {  // n + m <= 4096
        const Val v = Val::of_sym(id);
        Sum low, high;
        spread(v, 1, low), low.c -= lo;
        spread(v, -1, high), high.c += hi;
        if (!not_negative(low, {real.lo, true}, depth + 1) || !not_negative(high, {true, real.hi}, depth + 1)) return false;
    }
    if (op == SOp::And && lo > 0 && !(exclude(syms[id].x, syms[id].ty, 0, depth + 1) && exclude(syms[id].y, syms[id].ty, 0, depth + 1))) return false;
    if ((op == SOp::Lookup || op == SOp::And) && !looked_up(id, depth + 1)) return false;
    if (lo == hi && lo >= 0 && op >= SOp::And && op <= SOp::Shl && !pass_bits(id, {low_bits(syms[id].ty->size * 8), u64(lo)}, depth + 1)) return false;
    const Val x = syms[id].x, y = syms[id].y;
    const Type *t = syms[id].ty, *xt = syms[id].xty;
    switch (op) {
        case SOp::Convert: {
            if (x.k == VK::Flt) return x.sym ? narrow_fp(x.sym, f64(lo) - 1, f64(hi) + 1, depth + 1) : true;
            if (x.k != VK::Int || !x.sym) return true;
            Rng rx = range(x, xt ? xt : t), tr = type_range(t);
            i128 span = tr.hi - tr.lo + 1;
            const i128 k0 = floor_div(rx.lo - tr.lo, span), k1 = floor_div(rx.hi - tr.lo, span);
            // nor is a text that long that an int cannot hold its length
            if (max(rx.lo, lo) > min(rx.hi, hi) && rx.lo >= tr.lo && !xt && (of_length(x) || (is_uns(t) && !ends_real(x)))) far_fetched = true;
            if (k1 - k0 > 3) return true;
            bool any = false;
            Rng to{0, 0};
            for (i128 k = k0; k <= k1; ++k) {
                Rng w{max(rx.lo, lo + k * span), min(rx.hi, hi + k * span)};
                // n + 1 is small: that is because n is, and hardly because n is the largest number that there is
                if (w.lo > w.hi || (any && k > 0 && x.mul == 1 && is_uns(t))) continue;
                to = any ? join(to, w) : w;
                any = true;
            }
            return any && limit(x, xt ? xt : t, to.lo, to.hi, depth + 1, real);
        }
        case SOp::Cmp: return lo != hi || assume(syms[id].cmp, x, y, xt, lo == 1, depth + 1);
        case SOp::Not: return lo != hi || assume_not0(x, xt, lo == 0, depth + 1);
        case SOp::Class: {
            if (lo <= 0) return true;
            const i64 b = y.i;
            return limit(x, xt, b & 8 ? 9 : b & 16 ? 33 : b & 36 ? '0' : b & 1 ? 'A' : 'a', b & 16 ? 126 : b & 2 ? 'z' : b & 32 ? 'f' : b & 1 ? 'Z' : b & 4 ? '9' : ' ', depth + 1);
        }
        case SOp::Same: return lo != 0 || hi != 0 || learn(usize(syms[id].shift));
        case SOp::OneOf: {
            String all;
            if (lo != hi || !constant_text(y, all)) return true;
            Rng in{0, 0};  // the zero at its end can be found, too
            for (char c : all) {
                in = join(in, {c, c});
                if (!lo && !exclude(x, t, c, depth + 1)) return false;
            }
            if (!lo) return exclude(x, t, 0, depth + 1);
            return limit(x, t, in.lo, in.hi, depth + 1);
        }
        case SOp::Abs: return limit(x, xt, -hi, hi, depth + 1, bool(real));
        case SOp::Div: {
            if (!y.cint() || y.i <= 0) return true;
            i128 c = y.i;
            return limit(x, xt, lo <= 0 ? lo * c - (c - 1) : lo * c, hi >= 0 ? hi * c + (c - 1) : hi * c, depth + 1, real);
        }
        default: return true;
    }
}

bool Exec::narrow_fp(u32 id, f64 lo, f64 hi, int depth) {
    Sym& s = syms[id];
    if (lo > s.flo) s.flo = lo;
    if (hi < s.fhi) s.fhi = hi;
    if (s.flo > s.fhi) return false;
    if (depth > 12) return true;
    Val x = s.x;
    f64 a = s.flo, b = s.fhi;
    switch (s.op) {
        case SOp::ToFloat: {
            if (x.k != VK::Int || !x.sym) return true;
            Rng r = range(x, s.xty);
            i128 l = a <= -9.3e18 ? r.lo : a >= 1.9e19 ? r.hi : i128(i64(std::ceil(max(a, -9.2e18))));
            i128 h = b >= 9.2e18 ? r.hi : b <= -9.2e18 ? r.lo : i128(i64(std::floor(b)));
            return limit(x, s.xty, max(l, r.lo), min(h, r.hi), depth + 1);
        }
        case SOp::FNeg: return x.sym ? narrow_fp(x.sym, -b, -a, depth + 1) : true;
        case SOp::FAbs:
            if (!x.sym) return true;
            if (a > 0) syms[x.sym].not0 = true;
            return narrow_fp(x.sym, -b, b, depth + 1);
        default: return true;
    }
}

bool Exec::had_memory(const Val& size, int depth) {
    return limit(size, Types::ulong_type, 0, most_memory, depth, {true, range(size, Types::ulong_type).hi <= most_memory});
}

bool Exec::limit(const Val& v, const Type* t, i128 lo, i128 hi, int depth, Ends real) {
    if (lo > hi) return false;
    if (v.k == VK::Ptr || v.nul) {
        if (lo > 0) return !v.nul || narrow(v.nul, 1, 1, depth);
        if (hi == 0) return v.nul && narrow(v.nul, 0, 0, depth);
        return true;
    }
    if (v.k != VK::Int) return true;
    if (!v.sym) return lo <= math(v.i, t) && math(v.i, t) <= hi;
    i128 m = v.mul, a = lo - v.i, b = hi - v.i;
    if (m > 0) return narrow(v.sym, ceil_div(a, m), floor_div(b, m), depth, real);
    return narrow(v.sym, ceil_div(b, m), floor_div(a, m), depth, real.turned());
}

bool Exec::exclude(const Val& v, const Type* t, i128 c, int depth) {
    if (v.k == VK::Ptr || v.nul) return c == 0 ? !v.nul || narrow(v.nul, 1, 1, depth) : true;
    if (v.k != VK::Int) return true;
    if (!v.sym) return math(v.i, t) != c;
    i128 d = c - v.i;
    if (v.mul != 1) {
        if (d % v.mul) return true;
        d /= v.mul;
    }
    Sym& s = syms[v.sym];
    if (!s.r.has(d)) return true;
    if (s.r.one()) return false;
    noted(v.sym);
    if (d == s.r.lo) return narrow(v.sym, d + 1, s.r.hi, depth);
    if (d == s.r.hi) return narrow(v.sym, s.r.lo, d - 1, depth);
    if (!guesses.empty() || deduced) s.ruled = rather(s.ruled, rather(tied(), deduced));
    if (d == 0) {
        s.not0 = true;
        if (s.in_text) return char_seen(v.sym, depth);
        if (s.op == SOp::Lookup || s.op == SOp::And) return looked_up(v.sym, depth + 1);
        // so is what it was made from
        Val x = s.x;
        const Type* xt = s.xty;
        if (s.op == SOp::Convert && x.k == VK::Int && x.sym && depth < 12) return exclude(x, xt ? xt : s.ty, 0, depth + 1);
        if ((s.op == SOp::Div || s.op == SOp::Abs) && x.k == VK::Int && depth < 12) return exclude(x, xt, 0, depth + 1);
        return true;
    }
    if (d < INT64_MIN || d > INT64_MAX) return true;
    if (s.n_except < 2) s.except[s.n_except++] = i64(d);
    return true;
}

bool Exec::assume_not0(const Val& v, const Type* t, bool yes, int depth) {
    if (v.k == VK::Flt) {
        if (!v.sym) return (v.f != 0) == yes;
        if (yes) return syms[v.sym].not0 = true;
        return !syms[v.sym].not0 && narrow_fp(v.sym, 0, 0, depth);
    }
    return yes ? exclude(v, t, 0, depth) : limit(v, t, 0, 0, depth);
}

bool Exec::assume(ExprKind k, const Val& a, const Val& b, const Type* t, bool yes, int depth) {
    if (depth > 12) return true;
    if (!yes) k = opposite(k);
    if (a.k == VK::Ptr || b.k == VK::Ptr || a.nul || b.nul) {
        bool left = b.zero() || (a.k == VK::Ptr && !a.zero());
        const Val &p = left ? a : b, &n = left ? b : a;
        // when a pointer that nothing is known about is the same, somebody else knows this address, too
        if (k == ExprKind::Eq && n.k == VK::Unk) escapes(p);
        if (!n.zero() || (k != ExprKind::Eq && k != ExprKind::Ne)) return true;
        return assume_not0(p, t, k == ExprKind::Ne, depth + 1);
    }
    if (a.k == VK::Flt && b.k == VK::Flt) {
        f64 al = a.sym ? syms[a.sym].flo : a.f, ah = a.sym ? syms[a.sym].fhi : a.f;
        f64 bl = b.sym ? syms[b.sym].flo : b.f, bh = b.sym ? syms[b.sym].fhi : b.f;
        auto lim = [&](const Val& v, f64 lo, f64 hi) { return v.sym ? narrow_fp(v.sym, lo, hi, depth + 1) : lo <= v.f && v.f <= hi; };
        constexpr f64 inf = INFINITY;
        auto not0 = [&](const Val& v) {
            if (v.sym) syms[v.sym].not0 = true;
        };
        switch (k) {
            case ExprKind::Eq:
                if ((a.sym && syms[a.sym].not0 && !bl && !bh) || (b.sym && syms[b.sym].not0 && !al && !ah)) return false;
                return lim(a, bl, bh) && lim(b, al, ah);
            case ExprKind::Ne:
                if (!b.sym && b.f == 0) not0(a);
                if (!a.sym && a.f == 0) not0(b);
                return true;
            case ExprKind::Lt: if (bh <= 0) not0(a); if (al >= 0) not0(b); [[fallthrough]];
            case ExprKind::Le: return lim(a, -inf, bh) && lim(b, al, inf);
            case ExprKind::Gt: if (bl >= 0) not0(a); if (ah <= 0) not0(b); [[fallthrough]];
            default: return lim(a, bl, inf) && lim(b, -inf, ah);
        }
    }
    if (a.k != VK::Int || b.k != VK::Int) return true;
    const Rng ra = range(a, t), rb = range(b, t);
    const Ends ea = ends(a), eb = ends(b);
    // x < y, or x <= y with less == 0. What y can be is a limit for x, and the other way round
    auto below = [&](const Val& x, Rng rx, Ends ex, const Val& y, Rng ry, Ends ey, i64 less) {
        return at_most(x, y, less, depth + 1) && limit(x, t, rx.lo, ry.hi - less, depth + 1, {true, ey.hi}) && limit(y, t, rx.lo + less, ry.hi, depth + 1, {ex.lo, true});
    };
    switch (k) {
        case ExprKind::Eq: return at_most(a, b, 0, depth + 1) && at_most(b, a, 0, depth + 1) && limit(a, t, rb.lo, rb.hi, depth + 1, eb) && limit(b, t, ra.lo, ra.hi, depth + 1, ea);
        case ExprKind::Ne:
            if (rb.one()) return exclude(a, t, rb.lo, depth + 1);
            if (ra.one()) return exclude(b, t, ra.lo, depth + 1);
            return true;
        case ExprKind::Lt: return below(a, ra, ea, b, rb, eb, 1);
        case ExprKind::Le: return below(a, ra, ea, b, rb, eb, 0);
        case ExprKind::Gt: return below(b, rb, eb, a, ra, ea, 1);
        default: return below(b, rb, eb, a, ra, ea, 0);
    }
}

// ---- conversions ----------------------------------------------------------------------------------------------------

// Whether an expression was only computed in int because C computes nothing in smaller types
static bool small_sum(const Expr* e, u32 size) {
    if (e->kind == ExprKind::Cast && e->a->ty->is_integer()) return e->a->ty->size <= size;
    if (e->kind == ExprKind::Int) return true;
    switch (e->kind) {
        case ExprKind::Add: case ExprKind::Sub: case ExprKind::Mul: case ExprKind::Shl: return small_sum(e->a, size) && small_sum(e->b, size);
        case ExprKind::Neg: return small_sum(e->a, size);
        default: return e->ty->size <= size;
    }
}

// Whether an expression puts bits together, instead of calculating a number
static bool puts_bits(const Expr* x) {
    while (x->kind == ExprKind::Cast) x = x->a;
    switch (x->kind) {
        case ExprKind::Int: case ExprKind::BitAnd: case ExprKind::BitOr: case ExprKind::BitXor: case ExprKind::BitNot: case ExprKind::Shr: return true;
        case ExprKind::Cond: return puts_bits(x->b) && puts_bits(x->c);
        default: return false;
    }
}

// b[0] + (b[1] << 8) + ((long)b[3] << 24)
static bool of_bytes(const Expr* x) {
    while (x->kind == ExprKind::Cast) x = x->a;
    return x->kind == ExprKind::Add ? of_bytes(x->a) || of_bytes(x->b) : x->kind == ExprKind::Shl && x->b->kind == ExprKind::Int && x->b->ival >= 8;
}

void Exec::truncation(const Val& v, const Type* from, const Type* to, const Expr* e) {
    if (lib() || v.mixed || e == no_loss || v.res) return;
    if (to->size == 1 && (from->size == 1 || (e->a && puts_bits(e->a)) || (v.sym && v.mul == 1 && !v.i && syms[v.sym].op == SOp::Byte))) return;  // the same byte
    Rng r = range(v, from), tr = type_range(to);
    if (r.lo >= tr.lo && r.hi <= tr.hi) return;
    bool certain = r.lo > tr.hi || r.hi < tr.lo;
    if (const Ends w = ends(v); !certain) {
        if (!w.lo) r.lo = max(r.lo, tr.lo);
        if (!w.hi) r.hi = min(r.hi, tr.hi);
        if (r.lo >= tr.lo && r.hi <= tr.hi) return;
    }
    const Expr* x = e->a;
    bool sum = x && (x->kind == ExprKind::Add || x->kind == ExprKind::Sub || x->kind == ExprKind::Mul || x->kind == ExprKind::Shl
                     || x->kind == ExprKind::Neg);
    if (sum && x->kind == ExprKind::Add && of_bytes(x)) return;
    if (to->size < from->size && sum && small_sum(x, to->size)) {
        // int left = length - sizeof(header): below 0 it wraps around, and the int is the right negative number again
        const bool below = is_uns(from) && x->kind == ExprKind::Sub && r.hi > type_range(from).hi / 2;
        if (!is_uns(to) && !below) overflow(v, Val(), r, to, e, op_text(x->kind), certain);
        return;
    }
    if (is_uns(to)) return;  // a cast to an unsigned type takes the lowest bits on purpose, and negative numbers are told where they hurt
    bool up = r.hi > tr.hi;
    String s = (certain && r.one() ? "converting " + num_text(r.lo) : "converting a number up to " + num_text(up ? r.hi : r.lo)) + " to '"
        + Types::str(to) + "', which ends at " + num_text(up ? tr.hi : tr.lo) + ", loses its value";
    Vec<Pair<SrcLoc, String>> notes;
    if (v.sym && syms[v.sym].from) notes.push_back({syms[v.sym].loc, "the number comes from here"});
    if (firm(v)) hint(to->size < from->size ? 197 : 196, e->loc, std::move(s), std::move(notes));
}

Val Exec::convert(Val v, const Type* from, const Type* to, const Expr* e) {
    if (to->kind == TypeKind::Void) return Val();
    if (v.k == VK::Undef) return v;
    if (v.k == VK::Flt && from->is_integer()) return Val::unk(v.from);  // memcpy put its bits there
    if (to->is_float()) {
        if (v.k == VK::Flt) {
            if (to->kind != TypeKind::Float || from->kind == TypeKind::Float) return v;
            On on = about(v);
            constexpr f64 most = 0x1.fffffep127;
            if (!v.sym) {
                if (std::fabs(v.f) > most && std::isfinite(v.f) && !lib())
                    hint(681, e->loc, "this number is too large for 'float'");
                return v.f = f64(f32(v.f)), v;
            }
            const Sym& s = syms[v.sym];
            if ((s.fhi > most || s.flo < -most) && s.wide && !lib())
                hint(681, e->loc, "this number can be too large for 'float'", {{s.loc, "it comes from here"}});
            return derived_fp(SOp::FRound, to, s.flo, s.fhi, s.wide, v, from, Val(), e->loc);
        }
        if (v.k != VK::Int) return Val::unk(v.from);
        if (!v.sym) {
            Val r = Val::flt(int_to_fp(v.i, is_uns(from) && from->size == 8, to->kind == TypeKind::Float));
            r.from = v.from;
            return r;
        }
        Rng r = range(v, from);
        return derived_fp(SOp::ToFloat, to, f64(r.lo), f64(r.hi), ends_real(v), v, from, Val(), e->loc);
    }
    if (v.k == VK::Flt) {
        if (to->kind == TypeKind::Bool) return v.sym ? compare(ExprKind::Ne, v, Val::flt(0), from, e) : Val::num(v.f != 0);
        if (!to->is_integer()) return Val::unk(v.from);
        Rng tr = type_range(to);
        f64 lo = v.sym ? syms[v.sym].flo : v.f, hi = v.sym ? syms[v.sym].fhi : v.f;
        // everything between the ends and the next whole numbers is cut to the ends. There is nothing between them for 64 bits
        bool low = !(lo > f64(tr.lo) - 1 || lo >= f64(tr.lo)), high = !(hi < f64(tr.hi) + 1);
        if (On on = about(v); (low || high) && (!v.sym || syms[v.sym].wide) && !lib()) {
            Vec<Pair<SrcLoc, String>> notes;
            if (v.sym && syms[v.sym].from) notes.push_back({syms[v.sym].loc, "it comes from here"});
            hint(681, e->loc, String(v.sym ? "this number can be too " : "this number is too ") + (high ? "large" : "small") + " for '" + Types::str(to)
                                    + "'", std::move(notes));
        }
        if (!v.sym) return low || high ? Val::unk(v.from) : Val::num(wrap_to(to->size == 8 && is_uns(to) ? i64(u64(v.f)) : i64(v.f), to));
        i128 l = low ? tr.lo : i128(i64(max(lo, -9.2e18))), h = high ? tr.hi : i128(i64(min(hi, 9.2e18)));
        return derived(SOp::Convert, to, {max(l, tr.lo), max(l, min(h, tr.hi))}, syms[v.sym].wide, v, from, Val(), e->loc);
    }
    if (v.k == VK::Ptr) {
        if (to->kind == TypeKind::Bool) return compare(ExprKind::Ne, v, Val::num(0), from, e);
        if (to->size == target_ptr_size || (to->size == 4 && is_record(v))) return v;
        Val r = to->is_integer() ? fresh(to, v.from, false, e ? e->loc : SrcLoc{}) : Val::unk(v.from);
        if (r.sym) syms[r.sym].bits = bits_of_address(v);  // a mark in the lowest ones is still there
        if (r.sym && to->size == 4 && !lib()) r.res = obj(v.obj).res;  // close((int)stream)
        return r;
    }
    if (v.k != VK::Int) {
        if (to->is_integer() && to->size < from->size) return Val::unk(v.from);
        return v;
    }
    if (!to->is_integer()) return v;  // an address
    if (to->kind == TypeKind::Bool) return v.sym ? compare(ExprKind::Ne, v, Val::num(0), from, e) : Val::num(v.i != 0);
    if (!from->is_integer()) return v;
    Rng r = range(v, from), tr = type_range(to);
    bool same = r.lo >= tr.lo && r.hi <= tr.hi;
    u8 neg = v.neg;
    if (!same) {
        if (to->size < from->size || !is_uns(to)) truncation(v, from, to, e);
        // what is put together from bytes has no sign
        bool bits = v.sym && (syms[v.sym].op == SOp::Or || syms[v.sym].op == SOp::Shl);
        if (r.lo < 0 && is_uns(to) && !bits && ends(v).lo) neg = to->size > from->size && from->size < 4 ? 2 : 1;
    }
    if (same) {
        v.mixed = v.mixed && is_uns(from) == is_uns(to);
        return v;
    }
    Val c = v.sym ? linear(v, 1, 0, to, e->loc) : Val::num(wrap_to(v.i, to));
    if (to->size >= 4) c.res = v.res;  // the number of a file goes through (void*)(size_t)fd and back
    c.from = v.from, c.neg = is_uns(to) ? neg : 0, c.wraps = v.wraps, c.mixed = v.mixed && is_uns(from) == is_uns(to);
    // (unsigned)-1 stands for 'none' or 'all', and adding one to that gives 0 on purpose
    if (!v.sym && v.i < 0 && is_uns(to)) c.mixed = true;
    return c;
}

}
