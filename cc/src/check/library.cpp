// What the functions of the C library do. See exec.h

#include "check/exec.h"

namespace Ftl::Check {

using X = Exec;
using A = Args;

static StringView fn_name(const Func* f) { return interner().name(f->name); }

// Whether the n bytes at p belong to an argument for '...' that the call did not pass, which is reported there
bool Exec::not_passed(const Val& p, i64 n, const Expr* e, const char* what) {
    const Obj& o = obj(p.obj);
    if (!o.var || o.var->is_temp != Var::more_args || p.sym || p.i + n <= o.size) return false;
    On on(*this, older(p.origin, ground.origin), rather(ground.tied, rather(rests_on(p), o.tied)));
    SrcLoc call = user_loc(o.var->loc), here = e ? user_loc(e->loc) : SrcLoc{};
    Notes notes;
    if (here.line != call.line) notes.push_back({here, "it is read here"});
    report(685, call, String(what ? "'" + String(what) + "' reads" : "the function that is called here reads") + " one more argument than this call passes: what it gets is chance", std::move(notes));
    return true;
}

Val Exec::vararg(const Val& va, usize i, const Type* t, const Expr* e, const char* what) {
    if (va.k != VK::Ptr) return Val::unk(va.from);
    const Obj& o = obj(va.obj);
    Val p = va;
    p.i += i64(i) * 8;
    if (not_passed(p, 8, e, what) || o.opaque || va.sym || (o.size >= 0 && p.i + 8 > o.size)) return {};
    Val v = read(va.obj, va.i + i64(i) * 8, t && t->is_float() ? Types::double_type : Types::long_type, e);
    if (t && t->is_integer() && v.k == VK::Int && !v.sym) v.i = wrap_to(v.i, t);
    if (!t && v.zero() && !v.origin) v.origin = o.nulls;
    v.tied = rather(v.tied, o.tied);
    return v;
}

// ---- memory ---------------------------------------------------------------------------------------------------------

// An amount of memory that comes from outside and has no upper limit
void Exec::big_size(const Val& n, const Expr* e, const char* what, bool) {
    if (n.k != VK::Int || lib()) return;
    On on = about(n);
    Rng r = range(n, Types::ulong_type);
    SrcLoc at = user_loc(e->loc);
    Vec<Pair<SrcLoc, String>> notes;
    if (n.sym && syms[n.sym].loc.line) notes.push_back({syms[n.sym].loc, "the number comes from here"});
    if (n.neg && r.hi > INT32_MAX) {
        report(n.neg == 2 ? 194 : 195, at, String("'") + what + "' " + (r.one() ? "gets" : "can get") + " a negative size, which turns into a huge one", std::move(notes), StringView(what) != "alloca");
    } else if (n.wraps) {
        report(680, at, String("'") + what + "' is asked for a size that wraps around when the input is large: there is less memory than is needed", std::move(notes));
    } else if (n.sym && (n.from & (FromInput | FromRand)) && ends(n).hi && r.hi > (i128{1} << 26) && !of_length(n)) {
        hint(789, at, String("'") + what + "' is asked for as much memory as the input says, up to " + size_text(r.hi), std::move(notes));
    } else if (r.one() && r.lo > (i128{1} << 32) && e->kind == ExprKind::Call && !e->args().empty()) {
        // a product that was not meant to become that large, and does not fit where sizes have 32 bits
        const Expr* m = e->args().back();
        while (m->kind == ExprKind::Cast || m->kind == ExprKind::Comma) m = m->kind == ExprKind::Comma ? m->b : m->a;
        if (m->kind == ExprKind::Mul && !(m->a->kind == ExprKind::Int && m->b->kind == ExprKind::Int))
            hint(680, at, String("'") + what + "' is asked for " + size_text(r.lo) + ": where sizes have 32 bits this product wraps around to "
                                + size_text(r.lo % (i128{1} << 32)));
    }
}

Val Exec::move_bytes(const Val& d, const Val& s, const Val& n, const Expr* e, const char* what, bool overlap_ok) {
    const Val to = located(d);
    const Vec<Len> was = texts_in(to);
    Val have = text_len(located(s), 1);
    if (String text; have.k != VK::Int && s.k == VK::Ptr && constant_text(s, text)) have = Val::num(i64(text.size()));
    const Val r = move_any(d, s, n, e, what, overlap_ok);
    if (halt == Halt::No && have.k == VK::Int && n.k == VK::Int) {
        const Rng more = gap(n, have);  // whether the zero at the end goes along
        if (more.lo > 0) text_goes(to, 1, have, Len::Exactly, was);
        else if (more.hi <= 0) text_goes(to, 1, n, Len::Least, was);
    }
    return r;
}

Val Exec::move_any(const Val& d, const Val& s, const Val& n, const Expr* e, const char* what, bool overlap_ok) {
    Val len = n;
    if (use(len, e)) return d;
    bool to = region(d, len, Acc::Write, e, what), from = halt == Halt::No && region(s, len, Acc::Read, e, what);
    if (halt != Halt::No) return {};
    i64 at, src;
    copied_to(d, s);
    if (d.k == VK::Unk) wild(nullptr);
    Obj* o = target(d, &at);
    const bool known = o && to && from && target(s, &src);
    if (!known && s.k == VK::Ptr) scatter(s.obj);  // what it holds goes there, too, wherever that is
    if (d.k != VK::Ptr) return d;
    if (!to) {
        if (o && at >= 0 && !o->ended && !o->freed && !o->ro) blur(d.obj, at, o->size < 0 ? most_bytes : o->size - at, Src(s.from | (from ? text_from(s) : 0)));
        return d;
    }
    Rng r = range(len, Types::ulong_type);
    if (!o) return blur_near(d, r.hi, Src(s.from | (from ? text_from(s) : 0))), d;
    i64 m = i64(min<i128>(r.hi, o->size < 0 ? most_bytes : o->size - at));
    if (!r.one() && d.bhi && at >= d.blo) m = min(m, max(i64(d.bhi) - at, i64(r.lo)));
    if (!known) return blur(d.obj, at, m, Src(s.from | text_from(s))), d;
    if (On on = about(d, s); !overlap_ok && s.obj == d.obj && r.one() && src < at + m && at < src + m && src != at)
        report(475, e->loc, String("'") + what + "' copies between two places that overlap by " + size_text(m - (at > src ? at - src : src - at))
                                + ": use 'memmove'");
    copy(d.obj, at, s.obj, src, m);
    if (r.one() && src == 0 && at == 0 && s.obj != d.obj)
        if (Obj& all = obj(s.obj); !all.opaque && !all.scalar && (all.size < 0 || m < all.size) && state(all, 0) == BInput && (state(all, m) == BInput || state(all, m) == BInputZ))
            obj(d.obj).fill_from |= FromCut;
    if (!r.one()) {  // some of these bytes stayed as they were
        i64 sure = i64(max<i128>(r.lo, 0));
        turn(obj(d.obj), at + sure, m - sure, BKnown, BUndef, text_from(s) & FromInput ? BInput : BUnk);
    }
    return d;
}

Val Exec::fill_bytes(const Val& d, const Val& c, const Val& n, u32 w, const Expr* e, const char* what) {
    const Val to = located(d);
    const Vec<Len> was = texts_in(to);
    const Val r = fill_any(d, c, n, w, e, what);
    if (halt == Halt::No && n.k == VK::Int && c.cint())
        if (c.i & (w == 1 ? 255 : -1)) text_goes(to, w, n, Len::Least, was);
        else if (range(n, Types::ulong_type).lo > 0) text_goes(to, w, Val::num(0), Len::Exactly, was);
    return r;
}

Val Exec::fill_any(const Val& d, const Val& c, const Val& n, u32 w, const Expr* e, const char* what) {
    Val len = n;
    if (use(len, e)) return d;
    if (w > 1) len = arith(ExprKind::Mul, len, Val::num(w), Types::ulong_type, e);
    if (d.k == VK::Unk) wild(nullptr);
    if (!region(d, len, Acc::Write, e, what) || halt != Halt::No) return d;
    i64 at;
    Obj* o = target(d, &at);
    Rng r = range(len, Types::ulong_type);
    if (o && at == 0 && c.zero()) o->fill_from &= o->size >= 0 && r.lo >= o->size ? Src(0) : ~Src(FromSecret);
    if (!o || !r.one() || !c.cint() || o->scalar) {
        if (d.k == VK::Ptr) {
            if (o && o->scalar && c.zero() && r.one() && r.lo == o->size) o->v = o->ty && o->ty->is_float() ? Val::flt(0) : Val::num(0);
            else blur_near(d, r.hi, c.from);
        }
        return d;
    }
    changed(*o);
    if (o->opaque) return d;
    i64 m = i64(min<i128>(r.lo, o->size < 0 ? most_bytes : o->size - at));
    if (w == 1) return set_state(*o, at, m, BKnown, u8(c.i)), d;
    for (i64 k = 0; k < m; k += w) write(d.obj, at + k, Types::int_type, c);
    return d;
}

Val Exec::copy_string(const Val& d, const Val& s, const Val* most, u32 w, const Expr* e, const char* what, bool append) {
    Val limit_n = most ? *most : Val();
    if (most && use(limit_n, e)) return d;
    const Type* t = Types::ulong_type;
    Val to = d, start = Val::num(0);
    if (append) {
        start = length(d, w, e, what);
        if (halt != Halt::No) return {};
        if (start.k != VK::Int) {
            if (d.k == VK::Ptr) blur_near(d, most_bytes, Src(text_from(s, w) | d.from));
            return d;
        }
        to = arith(ExprKind::Add, d, arith(ExprKind::Mul, start, Val::num(w), Types::long_type, e), Types::long_type, e);
    }
    Val len = most ? length_up_to(s, w, limit_n, e, what) : length(s, w, e, what);
    if (halt != Halt::No) return {};
    const Vec<Len> was = texts_in(located(d));
    if (d.k == VK::Unk) wild(nullptr);
    copied_to(d, s);
    if (len.k != VK::Int) {
        // text of any length into limited space
        if ((len.from & FromInput) && !most && s.k == VK::Ptr && obj(s.obj).endless && d.k == VK::Ptr && obj(d.obj).size >= 0)
            report(past_end(obj(d.obj)), e->loc, String("'") + what + "' copies a text from outside, of any length, into " + name(d));
        if (d.k == VK::Ptr) {
            if (most) region(to, arith(ExprKind::Mul, limit_n, Val::num(w), t, e), Acc::Write, e, what);
            if (halt == Halt::No) copy_text(to, s, len, w, e);
        }
        return d;
    }
    Val count;
    if (most && !append) count = limit_n;  // strncpy fills up with zeros
    else count = arith(ExprKind::Add, len, Val::num(1), t, e);
    if (most && append && limit_n.neg) count = limit_n;
    Val bytes = arith(ExprKind::Mul, count, Val::num(w), t, e);
    bytes.neg = count.neg;
    if (!region(to, bytes, Acc::Write, e, what) || halt != Halt::No) {
        if (d.k == VK::Ptr && halt == Halt::No && obj(d.obj).kind != OK::Text && !obj(d.obj).freed) {
            Obj& o = obj(d.obj);
            i64 at;
            // that has been told: go on as if the text ended somewhere in there
            if (target(to, &at) && at >= 0 && at < (o.size < 0 ? most_bytes : o.size)) {
                i64 rest = (o.size < 0 ? most_bytes : o.size) - at;
                if (Src from = text_from(s, w); from & FromInput) input_text(to, rest, w, from);
                else blur(d.obj, at, rest, from);
            }
        }
        return d;
    }
    if (to.k != VK::Ptr) return d;
    i64 at;
    Obj* o = target(to, &at);
    if (most && !append && o && !o->opaque && !o->scalar) {
        Rng m = range(limit_n, t), l = range(len, t);
        if (m.one() && l.one()) {
            i64 have = i64(min(m.lo, l.lo));
            Val full = Val::num(have * w);
            move_bytes(to, s, full, e, what, true);
            set_state(obj(d.obj), at + have * w, i64(m.lo - have) * w, BKnown);
            return d;
        }
        if (m.one() && m.lo > 0 && l.hi >= m.lo && ends(len).hi) {
            // when the text is that long, no zero comes with it
            i64 n = i64(m.lo) * w, src;
            Src from = text_from(s, w);
            if (target(s, &src) && !obj(s.obj).opaque) copy(to.obj, at, s.obj, src, n), turn(obj(to.obj), at, n, BInputZ, BUndef, BInput);
            else if (from & FromInput) changed(*o), o->fill_from |= from, set_state(*o, at, n, BInput);
            else blur(to.obj, at, n, from);
            return d;
        }
        copy_text(to, s, len, w, e);
        if (gap(limit_n, len).lo > 0) text_goes(to, w, len, Len::Exactly, was);
        return d;
    }
    if (most && append && len.cint()) {
        move_any(to, s, Val::num(len.i * w), e, what, true);
        Val end = arith(ExprKind::Add, to, Val::num(len.i * w), Types::long_type, e);
        store_any(end, w == 1 ? Types::char_type : Types::int_type, Val::num(0), e);
    } else {
        copy_text(to, s, len, w, e);
    }
    if (!most || append) text_goes(to, w, len, Len::Exactly, was);
    return d;
}

// ---- formatted output and input -------------------------------------------------------------------------------------

struct Conv {
    char c = 0;
    int width = -1, prec = -1;
    bool star_w = false, star_p = false, skip = false;
    int size = 0;  // -2 hh, -1 h, 1 l, 2 ll, 3 L, 4 z j t
    String set;
    bool sign = false, alt = false;  // the flags + or a space, and #
};

// Takes the next part of a format apart. False at its end
static bool next_conv(const String& f, usize& i, String& lit, Conv& c, bool scan) {
    lit.clear();
    c = Conv();
    while (i < f.size()) {
        if (f[i] != '%') {
            lit += f[i++];
            continue;
        }
        if (i + 1 < f.size() && f[i + 1] == '%') {
            lit += '%', i += 2;
            continue;
        }
        ++i;
        if (scan && i < f.size() && f[i] == '*') c.skip = true, ++i;
        for (; !scan && i < f.size() && StringView("-+ #0'").find(f[i]) != StringView::npos; ++i) c.sign |= f[i] == '+' || f[i] == ' ', c.alt |= f[i] == '#';
        if (!scan && i < f.size() && f[i] == '*') c.star_w = true, ++i;
        if (i < f.size() && f[i] >= '0' && f[i] <= '9') {
            c.width = 0;
            while (i < f.size() && f[i] >= '0' && f[i] <= '9') c.width = min(c.width * 10 + (f[i++] - '0'), 100000000);
        }
        if (!scan && i < f.size() && f[i] == '.') {
            ++i, c.prec = 0;
            if (i < f.size() && f[i] == '*') c.star_p = true, ++i;
            while (i < f.size() && f[i] >= '0' && f[i] <= '9') c.prec = min(c.prec * 10 + (f[i++] - '0'), 100000000);
        }
        for (; i < f.size(); ++i) {
            char q = f[i];
            if (q == 'h') --c.size;
            else if (q == 'l') ++c.size;
            else if (q == 'L') c.size = 3;
            else if (q == 'z' || q == 'j' || q == 't') c.size = 4;
            else break;
        }
        if (i >= f.size()) return !lit.empty();
        c.c = f[i++];
        if (scan && c.c == '[') {
            if (i < f.size() && f[i] == '^') ++i;
            if (i < f.size() && f[i] == ']') ++i;
            while (i < f.size() && f[i] != ']') ++i;
            if (i < f.size()) ++i;
        }
        return true;
    }
    return !lit.empty();
}

// What a printf writes. With dest it goes to memory, with room to at most that many characters of it
// How many characters a number from this range has when it is printed
static Rng digits(Rng r, int base) {
    auto count = [&](i128 v) {
        int n = v < 0 ? 2 : 1;
        for (u128 u = v < 0 ? u128(-v) : u128(v); u >= u128(base); u /= u128(base)) ++n;
        return n;
    };
    int a = count(r.lo), b = count(r.hi);
    return {r.has(0) ? 1 : min(a, b), max(a, b)};
}

// The same with a width, a precision and flags. r: the number, of which n is the length
static Rng padded(Rng n, Rng r, int base, i64 width, i64 prec, bool sign, bool alt) {
    n = {max<i128>(n.lo, prec), max<i128>(n.hi, prec + (prec > 0 && r.lo < 0))};
    if (sign && base == 10) n.lo += r.lo >= 0, n.hi += r.hi >= 0;
    if (alt && base != 10) n.lo += r.lo > 0 ? base == 16 ? 2 : 1 : 0, n.hi += base == 16 ? 2 : 1;
    return {max<i128>(n.lo, width), max<i128>(n.hi, width)};
}

// printf("%d", rand())
void Exec::whole_random(const Val& v, const char* what) {
    if (v.k != VK::Int || !v.sym || !(v.from & FromRand) || v.mul != 1 || v.i) return;
    const Sym& s = syms[v.sym];
    if (s.op == SOp::None && s.r.lo == 0 && s.r.hi == INT32_MAX)
        hint(338, s.loc, String("all of this random number goes out with '") + what + "': whoever sees some of them can compute those that come after them. Where nobody may guess them, use 'getrandom'");
}

// A floating number that is known, printed with %f and the like
static String as_text(const Val& v, char conv, i64 prec) {
    char s[1024];
    const char form[] = {'%', '.', '*', conv, 0};
    return !v.cflt() || prec > 500 ? "" : (std::snprintf(s, sizeof s, form, int(prec < 0 ? 6 : prec), v.f), s);
}

// How many characters any other one can have
static i64 longest(const Exec& x, const Val& v, char conv, i64 prec, bool long_double) {
    prec = prec < 0 ? 6 : prec;
    if ((conv | 32) != 'f') return prec + ((conv | 32) == 'a' ? 24 : 8);  // the sign, the point and the exponent
    const bool known = v.k == VK::Flt && !long_double;
    const f64 lo = !known ? -INFINITY : v.sym ? x.syms[v.sym].flo : v.f, hi = !known ? INFINITY : v.sym ? x.syms[v.sym].fhi : v.f;
    const auto digits = [&](f64 far) { return far < 1e300 ? i64(std::log10(max(far + std::pow(10.0, -f64(prec)) / 2, 1.0))) + 1 : long_double ? 4933 : 309; };
    return max(digits(-lo) + 1, digits(hi)) + (prec ? prec + 1 : 0);
}

Val Exec::formatted(const Val& fmt, const Val& va, u32 w, const Expr* e, const Val* dest, const Val* room, const char* what, const Val* to) {
    Val f = fmt;
    if (use(f, e)) return {};
    if (f.k == VK::Ptr && !usable(f, Acc::Read, e, what)) return {};
    String text;
    if (f.k != VK::Ptr || !constant_text(f, text, w)) {
        Src from = text_from(f, w);
        if (from & FromInput) {
            report(134, e->loc, String("the format of '") + what + "' comes from outside: with %n and the like it reads and writes memory, use \"%s\"", {}, !chosen_text(f, w));
            if (dest && dest->k == VK::Ptr) input_text(*dest, obj(dest->obj).size < 0 ? most_bytes : obj(dest->obj).size, w, from);
            return {};
        }
        if (f.k == VK::Ptr) length(f, w, e, what);
        if (halt == Halt::No && dest) havoc(*dest);
        return {};
    }
    Rng len{0, 0};
    Src from = 0;
    String out, start, lit;
    bool constant = true, words = false;  // words: Sink::words
    usize i = 0, n = 0;
    Conv c;
    while (next_conv(text, i, lit, c, false)) {
        out += lit;
        if (constant) start = out;
        len.lo += i128(lit.size()), len.hi += i128(lit.size());
        if (!c.c) continue;
        if (c.star_w) vararg(va, n++, Types::int_type, e, what);
        const Val most = c.star_p ? vararg(va, n++, Types::int_type, e, what) : Val::num(c.prec);
        const i64 prec = most.cint() ? most.i : -1;
        bool wide_arg = c.size > 0;
        if (c.c == 's' || c.c == 'S') {
            Val s = vararg(va, n++, nullptr, e, what);
            if (use(s, e)) {
                constant = false, words = true, len.hi += 100;
                continue;
            }
            if (s.k == VK::Unk) {
                constant = false, words = true, from |= s.from, len.hi += 1 << 20;
                continue;
            }
            u32 sw = c.c == 'S' || wide_arg ? 4 : 1;
            if (!dest) shown(s, text_from(s, sw), e, what, to);
            Val l = length_up_to(s, sw, most, e, what);
            if (halt != Halt::No) return {};
            String part;
            if (l.cint() && constant_text(s, part, sw)) out += part.substr(0, usize(l.i));
            else constant = false, words = true;
            from |= text_from(s, sw);
            Rng r = l.k == VK::Int ? range(l, Types::ulong_type) : Rng{0, 1 << 20};
            len.lo += max<i128>(r.lo, max(c.width, 0)), len.hi += max<i128>(r.hi, max(c.width, 0));
        } else if (c.c == 'm') {  // strerror(errno)
            constant = false, len.hi += 100;
        } else if (c.c == 'n') {
            Val p = vararg(va, n++, nullptr, e, what);
            store(p, Types::int_type, fresh(Types::int_type, 0, false, e->loc, 0, INT32_MAX), e);
        } else {
            const Type* t = c.c == 'f' || c.c == 'g' || c.c == 'e' || c.c == 'a' || c.c == 'F' || c.c == 'G' || c.c == 'E' ? Types::double_type
                : c.size >= 1 ? Types::long_type : Types::int_type;
            Val v = vararg(va, n++, t, e, what);
            use(v, e);
            from |= v.from;
            if (!dest) whole_random(v, what);
            const String s = c.width >= 0 || c.sign || c.alt ? "" : c.c == 'd' && v.cint() && prec < 0 ? std::to_string(v.i) : t->is_float() && (c.c | 32) != 'a' && c.size != 3 ? as_text(v, c.c, prec) : "";
            if (!s.empty()) {
                out += s, len.lo += i128(s.size()), len.hi += i128(s.size());
            } else if (c.c == 'c') {
                if (v.cint()) out += char(v.i);
                else constant = false, words = true;
                len.lo += 1, len.hi += 1;
            } else if (int base = c.c == 'd' || c.c == 'i' || c.c == 'u' ? 10 : c.c == 'x' || c.c == 'X' ? 16 : c.c == 'o' ? 8 : 0) {
                constant = false;
                bool sign = c.c == 'd' || c.c == 'i';
                const Type* as = c.size <= -2 ? sign ? Types::char_type : Types::uchar_type : c.size == -1 ? sign ? Types::short_type : Types::ushort_type
                    : c.size >= 1 ? sign ? Types::long_type : Types::ulong_type : sign ? Types::int_type : Types::uint_type;
                Rng r = as != t && v.k == VK::Int ? range(convert(v, t, as, e), as) : range(v, as);
                r = padded(digits(r, base), r, base, c.width, prec, c.sign && sign, c.alt);
                len.lo += r.lo, len.hi += r.hi;
            } else {
                constant = false;
                len.lo += max(c.width, 1), len.hi += max<i64>(c.width, longest(*this, v, c.c, prec, c.size == 3) + c.sign);
            }
        }
    }
    const Type* t = Types::int_type;
    Val result = fresh(t, from, false, e->loc, len.lo, min<i128>(len.hi, INT32_MAX));
    if (!dest) return result;
    Val d = *dest;
    if (use(d, e)) return result;
    Rng need{len.lo + 1, len.hi + 1};
    if (room) {
        Val m = *room;
        if (use(m, e)) return result;
        this->room(d, m, w, e, what);
        if (m.k == VK::Int) {
            Rng r = range(m, Types::ulong_type);
            if (r.hi == 0) return result;
            need = {min(need.lo, r.lo), min(need.hi, r.hi)};
            if (m.neg) need.hi = need.lo;
        }
    }
    need.lo *= w, need.hi *= w;
    // only what is certain counts, unless it is text from outside
    Val bytes = need.lo == need.hi ? Val::num(i64(need.lo)) : fresh(Types::ulong_type, from, (from & FromInput) != 0, e->loc, need.lo, need.hi);
    bool ok = region(d, bytes, Acc::Write, e, what);
    if (halt != Halt::No) return {};
    i64 at;
    Obj* o = target(d, &at);
    if (!o) return result;
    i64 space = o->size < 0 ? i64(need.hi) : o->size - at;
    if (at < 0 || space <= 0) return blur(d.obj, max<i64>(at, 0), space, from), result;
    if (ok && constant && !o->opaque && !o->scalar) {
        i64 m = min<i64>(i64(out.size()), i64(need.hi / w) - 1);
        changed(*o);
        for (i64 k = 0; k < m && at + (k + 1) * w <= at + space; ++k) write(d.obj, at + k * w, w == 1 ? Types::char_type : Types::int_type, Val::num(out[usize(k)]));
        if (m >= 0 && (m + 1) * w <= space) write(d.obj, at + m * w, w == 1 ? Types::char_type : Types::int_type, Val::num(0));
        return result;
    }
    printed(d, i64(min<i128>(need.hi, space)), w, from, words);
    if (w == 1) known_start(d, start, i64(min<i128>(need.lo - 1, space - 1)));
    if (ok && (len.hi + 1) * w <= min<i128>(need.hi, space)) known_length(d, w, result);
    if (ok && len.hi * w < min<i128>(need.hi, space)) contains(d, w, out);
    return result;
}

// A text that is not constant has been put at d, in n bytes at most
void Exec::printed(const Val& d, i64 n, u32 w, Src from, bool words) {
    i64 at;
    input_text(d, n, w, from);
    Obj* o = target(d, &at);
    if (o && !o->opaque && (!(from & FromInput) || !words)) turn(*o, at, n, BInputZ, BInputZ, BUnk);  // unknown, but nobody can choose it
}

// All of a printed text is there: n characters and a zero
void Exec::known_length(const Val& d, u32 w, const Val& n) {
    i64 at;
    Obj* o = target(d, &at);
    if (!o || o->opaque || o->scalar || n.k != VK::Int) return;
    i64 last = at + i64(range(n, Types::int_type).hi) * w;
    if (grow(*o, last + w) && last + w <= i64(o->s.size()) && o->s[usize(last)] == BUnk) set_state(*o, last, w, BKnown);
    text_is(Val::ptr(d.obj, at), w, convert(n, Types::int_type, Types::ulong_type, nullptr), Len::Exactly);
}

// Whether there is as much room as a function is told
void Exec::room(const Val& dest, const Val& chars, u32 w, const Expr* e, const char* what) {
    if (dest.k != VK::Ptr || chars.k != VK::Int || lib() || (chars.cint() && chars.i == INT32_MAX)) return;  // that is sprintf
    const Obj& o = obj(dest.obj);
    Rng off = offset(dest), n = range(chars, Types::ulong_type);
    if (o.size < 0 || !off.one() || off.lo < 0 || o.freed || o.ended || chars.neg) return;
    i128 have = o.size - off.lo;
    if (dest.bhi && off.lo >= dest.blo) have = min<i128>(have, dest.bhi - off.lo);
    if (n.lo * w > have)
        report(past_end(o), e->loc, String("'") + what + "' is told that there is room for " + size_text(n.lo * w) + " in " + name(dest)
                                                           + ", which has only " + size_text(have) + " left");
}

void Exec::sink_add(const Val& len, const String* text, Src from, bool words) {
    if (sinks.empty()) return;
    Sink& s = sinks.back();
    Rng r = len.k == VK::Int ? range(len, Types::ulong_type) : Rng{0, 1 << 20};
    s.len.lo += r.lo, s.len.hi += r.hi;
    s.from |= from;
    if (!text) return void((s.constant = false, s.words |= words));
    s.marks += *text;
    if (s.constant) s.text += *text;
}

// The first part of a printed text can be known when the rest is not
void Exec::known_start(const Val& d, const String& start, i64 room) {
    i64 at;
    Obj* o = target(d, &at);
    if (!o || o->opaque || o->scalar || at < 0) return;
    for (i64 k = 0; k < min(i64(start.size()), room); ++k) write(d.obj, at + k, Types::char_type, Val::num(start[usize(k)]));
}

Val Exec::sink_close(const Expr* e, const char* what) {
    if (sinks.empty()) return {};
    Sink s = take_back(sinks);
    if (s.room.cint() && s.room.i == INT32_MAX) what = "sprintf";
    Val result = fresh(Types::int_type, s.from, false, e->loc, s.len.lo, min<i128>(s.len.hi, INT32_MAX));
    Val m = s.room, d = s.dest;
    if (use(m, e) || use(d, e)) return result;
    room(d, m, 1, e, what);
    Rng need{s.len.lo + 1, s.len.hi + 1};
    if (m.k == VK::Int) {
        Rng r = range(m, Types::ulong_type);
        if (r.hi == 0) return result;
        if (m.neg && r.one()) region(d, m, Acc::Write, e, what);
        need = {min(need.lo, r.lo), min(need.hi, r.hi)};
    }
    if (halt != Halt::No) return {};
    Val bytes = need.lo == need.hi ? Val::num(i64(need.lo)) : fresh(Types::ulong_type, s.from, (s.from & FromInput) != 0, e->loc, need.lo, need.hi);
    bool ok = region(d, bytes, Acc::Write, e, what);
    if (halt != Halt::No) return {};
    i64 at;
    Obj* o = target(d, &at);
    if (!o) return result;
    i64 space = o->size < 0 ? i64(need.hi) : o->size - at;
    if (at < 0 || space <= 0) return blur(d.obj, max<i64>(at, 0), space, s.from), result;
    if (ok && s.constant && !o->opaque && !o->scalar) {  // when it goes too far, once is enough: the text ends in time from here on
        i64 k = min<i64>(i64(s.text.size()), i64(need.hi) - 1);
        changed(*o);
        for (i64 j = 0; j < k; ++j) write(d.obj, at + j, Types::char_type, Val::num(s.text[usize(j)]));
        write(d.obj, at + k, Types::char_type, Val::num(0));
        return result;
    }
    printed(d, i64(min<i128>(need.hi, space)), 1, s.from, s.words);
    known_start(d, s.text, i64(min<i128>(need.lo - 1, space - 1)));
    if (ok && s.len.hi < min<i128>(need.hi, space)) known_length(d, 1, result), contains(d, 1, s.marks);
    return result;
}

Val Exec::scanned(const Val& fmt, const Val& va, u32 w, Src from, const Expr* e, const char* what, const Val* all) {
    Val f = fmt;
    if (use(f, e)) return {};
    String text, lit;
    if (f.k != VK::Ptr || !constant_text(f, text, w)) return {};
    if (from & FromInput) ++reads;
    usize i = 0, n = 0;
    Conv c;
    i64 found = 0;
    const bool any = from & FromInput;  // whoever wrote the text can choose the numbers in it
    Vec<String> marks;                  // what stands before each of them
    while (next_conv(text, i, lit, c, true)) {
        if (!c.c || c.skip) continue;
        Val p = vararg(va, n++, nullptr, e, what);
        if (use(p, e) || p.k == VK::Unk) continue;
        const Type* t = nullptr;
        switch (c.c) {
            case 'd': case 'i':
                t = c.size <= -2 ? Types::schar_type : c.size == -1 ? Types::short_type : c.size == 0 ? Types::int_type : Types::long_type;
                break;
            case 'u': case 'x': case 'X': case 'o': case 'n':
                t = c.size <= -2 ? Types::uchar_type : c.size == -1 ? Types::ushort_type : c.size == 0 ? Types::uint_type : Types::ulong_type;
                break;
            case 'p': t = Types::ulong_type; break;
            case 'f': case 'e': case 'g': case 'a': case 'F': case 'E': case 'G':
                t = c.size == 1 ? Types::double_type : Types::float_type;
                break;
            default: break;
        }
        if (c.c == 'n') {  // how many characters came before it
            const Val most = all ? length(*all, w, e, what) : Val(), v = fresh(t, from, !all, user_loc(e->loc), 0, min(type_range(t).hi, all ? range(most, Types::ulong_type).hi : i128{INT32_MAX}));
            at_most(v, most), store(p, t, v, e);
            continue;
        }
        if (t) {
            store(p, t, fresh(t, from, any, user_loc(e->loc)), e);
        } else {
            u32 cw = c.size > 0 || c.c == 'S' ? 4 : 1;
            i64 chars = c.c == 'c' ? max(c.width, 1) : c.width >= 0 ? c.width + 1 : -1;
            if (c.c == 'c' && chars == 1) {
                store(p, cw == 1 ? Types::char_type : Types::int_type, fresh(cw == 1 ? Types::char_type : Types::int_type, from, any, user_loc(e->loc)), e);
            } else if (chars >= 0) {
                region(p, Val::num(chars * cw), Acc::Write, e, what);
                if (halt == Halt::No) any ? input_text(p, chars * cw, cw, from) : blur_near(p, chars * cw, from);
            } else if (p.k == VK::Ptr) {
                const Val len = all ? length(*all, w, e, what) : Val();
                if (halt != Halt::No) return {};
                const i128 most = len.k == VK::Int ? (range(len, Types::ulong_type).hi + 1) * cw : i128{1} << 62;
                if (usable(p, Acc::Write, e, what) && obj(p.obj).size >= 0 && !(from & FromSystem) && offset(p).hi + most > obj(p.obj).size)
                    report(past_end(obj(p.obj)), e->loc, String("'") + what + "' with %s puts a word of any length into " + name(p)
                                                                                + ": give it a width");
                input_text(p, obj(p.obj).size < 0 ? most_bytes : obj(p.obj).size, cw, from);
            }
        }
        if (halt != Halt::No) return {};
        ++found, marks.push_back(lit);
    }
    Val r = fresh(Types::int_type, Src(FromSystem | (from & FromKernel)), !(from & FromKernel), e->loc, -1, found);
    if (all && r.sym)
        for (usize k = 0; k < marks.size(); ++k) contains(*all, w, marks[k], derived(SOp::Cmp, Types::int_type, {0, 1}, true, r, Types::int_type, Val::num(i64(k) + 1), e->loc, ExprKind::Ge));
    return r;
}

// ---- the table ------------------------------------------------------------------------------------------------------

// The front end marks the calls that it makes for new (1, 3), new[] (2, 4), delete (5, 7) and delete[] (6, 8)
static How marked(const Expr* e, How plain) {
    i64 m = e->kind == ExprKind::Call ? e->ival : 0;
    return m < 1 || m > 8 ? plain : m & 1 ? How::New : How::NewArray;
}

// Whether the pointer p is computed with the index i
static bool leads_there(const Expr* p, const Expr* i) {
    for (; p; p = p->a) {
        const Expr* k = p->kind == ExprKind::Add || p->kind == ExprKind::Sub ? p->b : nullptr;
        while (k && (k->kind == ExprKind::Cast || k->kind == ExprKind::Mul)) k = k->a;
        if (k == i) return true;
        if (!k && p->kind != ExprKind::Cast) return false;
    }
    return false;
}

static Val alloc(X& x, A& a, Val n, How how, bool zero, bool may_fail, const char* what) {
    how = marked(a.e, how);
    if (how == How::New && !StringView(what).starts_with("operator")) what = "new";
    if (how == How::NewArray && !StringView(what).starts_with("operator")) what = "new[]";
    if (x.use(n, a.e)) return x.heap(Val(), how, a.e, zero, may_fail);
    x.big_size(n, a.e, what, false);
    if (x.halt != Halt::No) return {};
    if (n.neg && n.sym) {  // go on with a size that makes sense
        if (!x.limit(n, Types::ulong_type, 0, INT64_MAX)) return x.end_way(), Val();
        n.neg = 0;
    }
    return x.heap(n, how, a.e, zero, may_fail);
}

// new with a value to start with, or an array whose length is not constant
static Val zeroed_or_array(X& x, A& a) {
    How how = marked(a.e, How::None);
    if (how != How::None) return alloc(x, a, a[a.n() - 1], how, a.n() == 1, false, "new");
    Val p = alloc(x, a, a[a.n() - 1], How::Malloc, false, false, "the array");
    if (p.k == VK::Ptr) x.obj(p.obj).shared = true;
    return p;
}

template <u32 w> static const Type* chr() { return w == 1 ? Types::char_type : Types::int_type; }

static Val number_from_text(X& x, A& a, const Type* t, const Val& s, u32 w, const char* what) {
    Val p = s;
    if (x.use(p, a.e)) return {};
    if (p.k == VK::Ptr) x.length(p, w, a.e, what);
    if (x.halt != Halt::No) return {};
    Src from = x.text_from(p, w);
    String text;
    if (!from && t->is_integer() && x.constant_text(p, text, w)) {
        char* end;
        bool sets = StringView(what).starts_with("str") || StringView(what).starts_with("wcs");  // errno, when the number is too large
        const Val& base = a[2];
        errno = 0;
        long v = sets && is_uns(t) ? long(std::strtoul(text.c_str(), &end, base.cint() ? int(base.i) : 10)) : std::strtol(text.c_str(), &end, sets && base.cint() ? int(base.i) : 10);
        bool large = errno == ERANGE, twice = StringView(what).ends_with("ll");
        Val r = Val::num(wrap_to(v, t));
        if (sets && large)
            x.fails(a.e->loc, r, "'" + text + "' is too large for '" + what + "': it sets errno, which nobody looks at");
        else if (sets && !twice && (is_uns(t) ? u64(v) > UINT32_MAX : v > INT32_MAX || v < INT32_MIN))
            x.fails(a.e->loc, r, "'" + text + "' is too large for '" + what + "' where a long has 32 bits, as on Windows: it sets errno there, which nobody looks at");
        return r;
    }
    if (!from) return {};
    return x.fresh(t, from, (from & FromInput) != 0, x.user_loc(a.e->loc));
}

// least: how many characters there are from the place on where it is found
static Val find_char(X& x, A& a, u32 w, const char* what, const Val& least = Val::num(1)) {
    Val p = a[0];
    if (x.use(p, a.e)) return {};
    Val n = x.length(p, w, a.e, what);
    if (x.halt != Halt::No || p.k != VK::Ptr) return {};
    String text;
    Val c = a[1];
    if (c.cint() && x.constant_text(p, text, w)) {
        usize k = StringView(what).find("rchr") != StringView::npos ? text.rfind(char(c.i)) : text.find(char(c.i));
        if (c.i == 0) k = text.size();
        if (k == String::npos) return Val::num(0);
        p.i += i64(k) * w;
        return p;
    }
    if (n.k != VK::Int) return Val::unk(x.text_from(p, w));
    Rng r = x.range(n, Types::ulong_type);
    if (c.k == VK::Int && c.sym && x.constant_text(p, text, w) && StringView(what).ends_with("chr")) {
        Val q = x.arith(ExprKind::Add, p, x.arith(ExprKind::Mul, x.fresh(Types::long_type, 0, false, a.e->loc, 0, r.hi), Val::num(w), Types::long_type, a.e), Types::long_type, a.e);
        q.nul = x.new_sym({0, 1}, Types::int_type, c.from, x.ends_real(c), a.e->loc);
        Sym& s = x.syms[q.nul];
        return s.isnull = true, s.op = SOp::OneOf, s.ty = Types::int_type, s.x = c, s.y = p, q;
    }
    const bool ends = c.k == VK::Int && x.possible(c, Types::char_type, 0);  // the zero at the end can be found, too
    const i128 rest = ends ? 0 : least.k == VK::Int ? x.range(least, Types::ulong_type).lo : 0;
    if (r.hi < rest) return Val::num(0);
    Val at = x.fresh(Types::long_type, x.text_from(p, w), false, a.e->loc, 0, r.hi - rest);
    Val q = x.arith(ExprKind::Add, p, x.arith(ExprKind::Mul, at, Val::num(w), Types::long_type, a.e), Types::long_type, a.e);
    q.nul = x.new_sym({0, 1}, Types::int_type, x.text_from(p, w), true, a.e->loc);
    x.syms[q.nul].isnull = true;
    if (const Val after = ends || least.k != VK::Int ? Val() : x.arith(ExprKind::Sub, n, least, Types::long_type, &X::nowhere); after.k == VK::Int) x.syms[q.nul].x = at, x.syms[q.nul].y = after, ++x.syms[q.nul].y.i;
    if (c.cint() && c.i) x.searched(p, w, c.i, q.nul);
    return q;
}

// The bytes from p on that are known, at most so many
static const u8* known_bytes(X& x, const Val& p, i64 most, i64& n) {
    i64 at;
    n = 0;
    Obj* o = x.target(p, &at);
    if (!o || at < 0 || o->opaque || o->freed || o->ended) return nullptr;
    while (n < most && x.grow(*o, at + n + 1) && o->s[usize(at + n)] == BKnown) ++n;
    return o->b.data() + at;
}

// One of n places from p on, or null. Those before the one with the number least are not it
static Val some_place(X& x, A& a, Val p, const Val& n, i64 least, u32 w) {
    Src from = x.text_from(p, w);
    Val at = x.fresh(Types::long_type, from, false, a.e->loc, least, max<i128>(least, x.range(n, Types::ulong_type).hi - 1));
    if (at.sym && n.k == VK::Int) {
        Val last = n;
        --last.i, x.at_most(at, last);
    }
    Val q = x.arith(ExprKind::Add, p, x.arith(ExprKind::Mul, at, Val::num(w), Types::long_type, a.e), Types::long_type, a.e);
    q.nul = x.new_sym({0, 1}, Types::int_type, from, true, a.e->loc);
    x.syms[q.nul].isnull = true;
    return q;
}

// The first of n bytes that is c, or the last one
static Val find_byte(X& x, A& a, const char* what, u32 w = 1, bool last = false) {
    Val p = a[0], c = a[1], n = a[2];
    if (x.use(p, a.e) | x.use(c, a.e) | x.use(n, a.e)) return {};
    Val bytes = w == 1 ? n : x.arith(ExprKind::Mul, n, Val::num(w), Types::ulong_type, a.e);
    Rng r = x.range(n, Types::ulong_type);
    if (r.hi == 0) return Val::num(0);
    if (p.k != VK::Ptr || !c.cint() || w != 1 || r.lo < 0) return x.region(p, bytes, Acc::Read, a.e, what), x.halt != Halt::No || p.k != VK::Ptr ? Val() : some_place(x, a, p, n, 0, w);
    if (last) {
        if (!x.region(p, n, Acc::Read, a.e, what) || x.halt != Halt::No) return {};
        i64 k;
        const u8* b = r.one() ? known_bytes(x, p, i64(min<i128>(r.hi, most_bytes)), k) : nullptr;
        if (!b || k < r.hi) return some_place(x, a, p, n, 0, 1);
        while (k > 0 && b[k - 1] != u8(c.i)) --k;
        return k ? (p.i += k - 1, p) : Val::num(0);
    }
    // it does not look any further than to the place where it finds something
    if (!x.usable(p, Acc::Read, a.e, what)) return {};
    if (u8(c.i) == 0) {
        Val len = x.length_up_to(p, 1, n, a.e, what);
        if (x.halt != Halt::No || len.k != VK::Int) return {};
        if (len.cint() && r.one()) return len.i < r.lo ? (p.i += len.i, p) : Val::num(0);
        Val q = x.arith(ExprKind::Add, p, len, Types::long_type, a.e);
        if (q.k != VK::Ptr) return {};
        q.nul = x.new_sym({0, 1}, Types::int_type, x.text_from(p), true, a.e->loc);
        x.syms[q.nul].isnull = true;
        return q;
    }
    i64 k = 0, all;
    if (const u8* b = known_bytes(x, p, i64(min<i128>(r.hi, most_bytes)), all))
        while (k < all && b[k] != u8(c.i)) ++k;
    if (k < all) {
        p.i += k;
        if (k >= r.lo) p.nul = x.new_sym({0, 1}, Types::int_type, n.from, true, a.e->loc), x.syms[p.nul].isnull = true;
        return p;
    }
    if (!x.region(p, n, Acc::Read, a.e, what) || x.halt != Halt::No) return {};
    return k >= r.hi ? Val::num(0) : some_place(x, a, p, n, k, 1);
}

// What is the same as something that nothing is known about is known to somebody else, too
static void same_as(X& x, const Val& p, const Val& q) {
    if (p.k == VK::Ptr && q.k != VK::Ptr) x.obj(p.obj).copied = true;
    if (q.k == VK::Ptr && p.k != VK::Ptr) x.obj(q.obj).copied = true;
}

// Where n bytes from p on begin to differ from those at q: n when they do not
static Val find_difference(X& x, A& a, const char* what) {
    Val p = a[0], q = a[1], n = a[2];
    if (x.use(p, a.e) | x.use(q, a.e) | x.use(n, a.e)) return {};
    same_as(x, p, q);
    Rng r = x.range(n, Types::long_type);
    if (r.hi <= 0) return Val::num(0);
    if (!x.region(p, n, Acc::Read, a.e, what) || !x.region(q, n, Acc::Read, a.e, what) || x.halt != Halt::No) return {};
    if (p.k != VK::Ptr || q.k != VK::Ptr) return {};
    if (p.obj == q.obj && p.i == q.i && p.sym == q.sym && p.mul == q.mul) return n;
    i64 most = i64(min<i128>(r.hi, most_bytes)), k = 0, l, m;
    known_bytes(x, p, most, l);
    const u8* b2 = known_bytes(x, q, most, m);
    const u8* b1 = known_bytes(x, p, most, l);  // both may be parts of one object
    while (k < min(l, m) && b1[k] == b2[k]) ++k;
    if (k < min(l, m) && k < r.lo) return Val::num(k);
    if (k >= r.hi) return n;
    Val at = x.fresh(Types::long_type, Src(x.text_from(p) | x.text_from(q)), false, a.e->loc, min<i128>(k, r.lo), k < min(l, m) ? i128(k) : r.hi);
    if (at.sym) x.at_most(at, n);
    return at;
}

static Val same_bytes(X& x, A& a) {
    Val at = find_difference(x, a, "memcmp"), n = a[2];
    if (at.k != VK::Int || n.k != VK::Int) return Val();
    if (at.sym == n.sym && at.i == n.i && at.mul == n.mul) return Val::num(1);
    Rng r = x.range(at, Types::long_type), m = x.range(n, Types::long_type);
    if (r.hi < m.lo) return Val::num(0);
    return x.fresh(Types::int_type, at.from, false, a.e->loc, 0, 1);
}

// Looks for the n bytes at p in those at h, at the places from .. last. Gives -1 when they are not there
static Val find_bytes(X& x, A& a) {
    Val h = a[0], p = a[1], n = a[2], from = a[3], last = a[4];
    if (x.use(h, a.e) | x.use(p, a.e) | x.use(n, a.e) | x.use(from, a.e) | x.use(last, a.e)) return {};
    if (h.k != VK::Ptr || n.k != VK::Int || from.k != VK::Int || last.k != VK::Int) return {};
    Rng first = x.range(from, Types::long_type), end = x.range(last, Types::long_type), len = x.range(n, Types::long_type);
    if (end.hi < first.lo) return Val::num(-1);
    if (!x.region(p, n, Acc::Read, a.e, "memcmp") || x.halt != Halt::No) return {};
    if (first.one() && end.one() && len.one() && end.hi + len.hi <= most_bytes) {
        i64 k, l, f = i64(first.lo), e = i64(end.lo), m = i64(len.lo);
        known_bytes(x, h, e + m, k);
        const u8* b2 = known_bytes(x, p, m, l);
        const u8* b1 = known_bytes(x, h, e + m, k);
        if (k == e + m && l == m) {
            for (i64 at = f; at <= e; ++at)
                if (!std::memcmp(b1 + at, b2, usize(m))) return Val::num(at);
            return Val::num(-1);
        }
    }
    bool found = x.fork(a.e);
    if (x.halt != Halt::No) return {};
    if (!found) return Val::num(-1);
    Val at = x.fresh(Types::long_type, Src(x.text_from(h) | x.text_from(p)), false, a.e->loc, max<i128>(first.lo, 0), max(max<i128>(first.lo, 0), end.hi));
    if (at.sym) x.at_most(at, last);
    return at;
}

// Whether two texts are the same: 0 when they are, 1 when they are not, -1 when that depends on what nobody knows
static int differ(X& x, const Val& p, const Val& q, i64 most, u32 w, bool any_case) {
    i64 at[2];
    Obj* o[2] = {x.target(p, &at[0]), x.target(q, &at[1])};
    for (int k = 0; k < 2; ++k)
        if (!o[k] || o[k]->opaque || o[k]->scalar || o[k]->freed || at[k] < 0) return -1;
    bool sure = true;
    for (i64 n = 0; n < min<i64>(most, 10000); ++n) {
        i64 c[2];
        for (int k = 0; k < 2; ++k) {
            const i64 from = at[k] + n * w;
            u32 v = 0;
            bool known = true;
            for (u32 j = 0; j < w && known; ++j) known = x.state(*o[k], from + j) == BKnown && (o[k]->size < 0 || from + j < o[k]->size);
            if (known && from + w <= i64(o[k]->b.size())) std::memcpy(&v, o[k]->b.data() + from, w);
            if (any_case && v >= 'A' && v <= 'Z') v += 32;
            c[k] = known ? i64(v) : -1;
        }
        if (c[0] >= 0 && c[1] >= 0) {
            if (c[0] != c[1]) return 1;
            if (!c[0]) return sure ? 0 : -1;
        } else {
            if (c[0] <= 0 && c[1] <= 0) return -1;  // both may end here
            sure = false;
        }
    }
    return -1;
}

// v is 0 when the text at p is the same as the one at q, up to its end or for so many characters. What that says about p
static void teaches(X& x, const Val& v, const Val& p, const Val& q, i64 most, u32 w) {
    i64 at, from;
    Obj *o = x.target(p, &at), *c = x.target(q, &from);
    if (!v.sym || !o || !c || o == c || o->ro || o->scalar || o->freed || at < 0 || from < 0 || c->opaque || c->scalar || c->freed) return;
    X::Lesson l{p, o->ver, w, false, {}};
    for (i64 n = 0; n < most && !l.whole; ++n, from += w) {
        if (n > 1000 || from + w > i64(c->b.size())) return;
        u32 zero = 0;
        for (u32 j = 0; j < w; ++j) {
            if (c->s[usize(from + j)] != BKnown) return;
            zero += !c->b[usize(from + j)];
        }
        l.whole = zero == w;
        l.bytes.append(reinterpret_cast<const char*>(c->b.data()) + from, w);
    }
    x.syms[v.sym].op = SOp::Same, x.syms[v.sym].shift = i128(x.lessons.size());
    x.lessons.push_back(std::move(l));
}

bool Exec::learn(usize lesson) {
    const Lesson l = lessons[lesson];
    if (l.n.sym) return limit(l.n, Types::ulong_type, 0, i64(l.bytes.size()));
    i64 at;
    Obj* o = target(l.p, &at);
    if (!o || o->ver != l.ver || o->freed || o->ended) return true;
    const i64 n = i64(l.bytes.size()), chars = n / l.w - l.whole;
    for (usize k = 0; k < lens.size(); ++k)
        if (const Len q = lens[k]; q.obj == l.p.obj && !q.at.sym && q.at.i == at && q.how == Len::Exactly && q.ver == l.ver && q.width == l.w && q.v.k == VK::Int)
            if (!limit(q.v, Types::ulong_type, chars, l.whole ? chars : INT64_MAX)) return false;
    if (o->opaque || o->scalar || !grow(*o, at + n)) return true;
    // what was found out about single characters before
    const Type* c = l.w == 1 ? Types::char_type : Types::int_type;
    for (i64 k = 0; k < n; k += l.w)
        if (o->s[usize(at + k)] == BSide || o->s[usize(at + k)] == BKnown) {
            i32 byte = 0;
            std::memcpy(&byte, l.bytes.data() + k, l.w);
            if (const Val v = read(l.p.obj, at + k, c, nullptr); v.k == VK::Int && !possible(v, c, wrap_to(byte, c))) return false;
        }
    const u8 fill = o->fill;
    set_state(*o, at, n, BKnown, 1), o->fill = fill;
    std::memcpy(o->b.data() + at, l.bytes.data(), usize(n));
    ++o->ver;
    return true;
}

static Val compare_text(X& x, A& a, u32 w, bool bounded, const char* what) {
    Val p = a[0], q = a[1];
    if (x.use(p, a.e) | x.use(q, a.e)) return {};
    i64 most = !bounded || a[2].k != VK::Int ? INT64_MAX : a[2].cint() ? a[2].i : i64(min<i128>(x.range(a[2], Types::ulong_type).hi, INT64_MAX));
    if (!most) return Val::num(0);
    String s, t;
    // it looks no further than to the end of the other one
    for (int k = 0; k < 2 && x.halt == Halt::No; ++k)
        if (const i64 end = x.constant_text(a[1 - k], s, w) ? i64(s.size()) + 1 : INT64_MAX; end < most) x.length(a[k], w, a.e, what, end);
        else if (bounded) x.length_up_to(a[k], w, a[2], a.e, what);
        else x.length(a[k], w, a.e, what);
    if (x.halt != Halt::No) return {};
    for (int k = 0; k < 2; ++k)
        if (Src from = x.text_from(a[k], w); from & FromHost && x.constant_text(a[1 - k], s, w) && !s.empty() && !x.lib() && from & FromDns)
            x.hint(350, a.e->loc, "this trusts the name '" + s + "' that belongs to an address: whoever owns the address can give it any name");
        else if (from & FromHost && !s.empty() && !x.lib())
            x.hint(510, a.e->loc, "the program treats the host '" + s + "' differently from all others: that is a way in for whoever has or fakes that name");
    s.clear();
    const bool any_case = StringView(what).find("case") != StringView::npos, counted = !bounded || a[2].cint();
    if (x.constant_text(p, s, w) && x.constant_text(q, t, w) && !any_case && counted) {
        if (most < INT64_MAX) s = s.substr(0, usize(most)), t = t.substr(0, usize(most));
        return Val::num(s < t ? -1 : s > t);
    }
    same_as(x, a[0], a[1]);
    const int d = counted ? differ(x, p, q, most, w, any_case) : -1;
    if (d == 0) return Val::num(0);
    Src from = x.text_from(p, w) | x.text_from(q, w);
    Val r = x.fresh(Types::int_type, from, from != 0, a.e->loc, -1, 1);
    if (d > 0) x.syms[r.sym].not0 = true;
    else if (!counted && a[2].k == VK::Int && (x.constant_text(p, s, w) || x.constant_text(q, s, w)))
        x.syms[r.sym].op = SOp::Same, x.syms[r.sym].shift = i128(x.lessons.size()), x.lessons.push_back({{}, 0, w, false, s, a[2]});
    else if (counted && !any_case) teaches(x, r, p, q, most, w), teaches(x, r, q, p, most, w);
    return r;
}

static Val duplicate(X& x, A& a, u32 w, const char* what) {
    Val p = a[0];
    if (x.use(p, a.e)) return {};
    Val n = a.n() > 1 ? x.length_up_to(p, w, a[1], a.e, what) : x.length(p, w, a.e, what);
    if (x.halt != Halt::No) return {};
    Val size = n.k == VK::Int ? x.arith(ExprKind::Mul, x.arith(ExprKind::Add, n, Val::num(1), Types::ulong_type, a.e), Val::num(w), Types::ulong_type, a.e) : Val();
    Val q = x.heap(size, How::Malloc, a.e, false, true);
    x.copied_to(q, p);
    if (n.k == VK::Int) x.copy_text(q, p, n, w, a.e);
    else x.obj(q.obj).fill_from = x.text_from(p, w);
    return q;
}

// mbstowcs and the like: the text at s gets characters of the size `to` instead of `from`, and goes to d when that is not null, where
// there is room for n of them. The same text always has the same length, or never makes sense
static Val transcoded(X& x, A& a, Val d, Val s, Val n, u32 from, u32 to, const char* what) {
    if (x.use(d, a.e) | x.use(s, a.e) | x.use(n, a.e)) return {};
    const Val len = x.length(s, from, a.e, what);
    if (x.halt != Halt::No) return {};
    const Vec<Val> it{s};
    Val all;
    String text;
    if (const X::Answer* old = x.asked_before(a.f, it); old && x.still(*old)) all = old->v;
    else if (x.constant_text(s, text, from) && text.find('?') == String::npos) all = Val::num(i64(text.size()));
    else if (all = Val::num(-1); x.fork(a.e)) all = x.fresh(Types::ulong_type, x.text_from(s, from), false, a.e->loc, 0, (len.k == VK::Int ? x.range(len, Types::ulong_type).hi : i128{1} << 47) * (to == 1 ? 4 : 1));
    x.answered(a.f, it, all);
    i64 at;
    if (Obj* o = from == 4 && len.cint() ? x.target(s, &at) : nullptr; o && !o->scalar && !o->opaque)
        for (i64 k = 0; k < len.i && x.grow(*o, at + 4 * k + 4) && o->s[usize(at + 4 * k)] == BKnown; ++k) {
            u32 c = 0;
            std::memcpy(&c, o->b.data() + at + 4 * k, 4);
            if (c < 0x80) continue;
            x.fails(a.e->loc, all, String("this text holds a character that '") + what + "' cannot convert: it sets errno and returns -1, which nobody looks at");
            break;
        }
    if (d.zero() || x.halt != Halt::No) return all;
    const Rng have = x.range(all, Types::ulong_type), most = n.k == VK::Int ? x.range(n, Types::ulong_type) : Rng{0, INT64_MAX};
    if (d.k == VK::Unk) x.wild(nullptr);
    x.room(d, n, to, a.e, what);
    if (x.halt == Halt::No && most.hi && x.usable(d, Acc::Write, a.e, what)) x.blur_near(d, min<i128>(min(have.hi + 1, most.hi) * to, most_bytes), x.text_from(s, from));
    if (all.i != -1 && have.hi < most.lo && d.k == VK::Ptr) x.text_goes(d, to, all, X::Len::Exactly, {});
    return all.i == -1 || have.hi <= most.lo ? all : x.fresh(Types::ulong_type, all.from, false, a.e->loc, 0, min(have.hi, most.hi));
}

// The same with a pointer to s, which is null afterwards when all of it went to d
static Val transcoded_from(X& x, A& a, u32 from, u32 to, const char* what) {
    const Val r = transcoded(x, a, a[0], x.load(a[1], Types::ulong_type, a.e), a[2], from, to, what);
    if (!a[0].zero() && x.halt == Halt::No) x.store(a[1], Types::ulong_type, Val::unk(), a.e);
    return r;
}

static Val math1(X& x, A& a, f64 (*fn)(f64)) {
    Val v = a[a.n() - 1];
    if (x.use(v, a.e)) return {};
    return v.cflt() ? Val::flt(fn(v.f)) : a.f->ty->base->is_float() ? x.fresh(a.f->ty->base, v.from, false, a.e->loc) : Val();
}

static Val put_text(X& x, A& a, usize k, u32 w, const char* what, const Val* to = nullptr) {
    Val p = a[k];
    if (x.use(p, a.e)) return Val();
    // __ftl_put_fmt_str: the width, flags and the precision come after the text
    const bool sized = a.n() == 4 && k == 0;
    const i64 width = sized && a[1].cint() ? max<i64>(a[1].i, 0) : 0, prec = sized && a[3].cint() && a[3].i >= 0 ? a[3].i : INT64_MAX;
    if (p.k == VK::Unk) x.was_freed(p, Acc::Read, a.e, what);
    if (p.k == VK::Unk) return x.sink_add(prec < INT64_MAX || width ? x.fresh(Types::ulong_type, p.from, false, a.e->loc, width, max<i64>(width, min<i64>(prec, 1 << 20))) : Val(), nullptr, p.from, true), Val();
    if (x.sinks.empty()) x.shown(p, x.text_from(p, w), a.e, what, to);
    Val n = sized ? x.length_up_to(p, w, a[3], a.e, what) : x.length(p, w, a.e, what);
    if (x.halt != Halt::No) return {};
    String s;
    bool known = !x.sinks.empty() && n.cint() && x.constant_text(p, s, w);
    if (known && i64(s.size()) > prec) s.resize(usize(prec));
    if (width) {
        Rng r = x.range(n, Types::ulong_type);
        known = known && i64(s.size()) >= width;
        if (r.lo < width) n = x.fresh(Types::ulong_type, n.from, x.ends(n), a.e->loc, width, max<i128>(r.hi, width));
    }
    x.sink_add(n, known ? &s : nullptr, x.text_from(p, w), true);
    return {};
}

// A number that printf or snprintf puts out: the number, and unless it is the plain way to do that, a width, flags and
// a precision
static Val put_number(X& x, A& a) {
    enum : i64 { Plus = 4, Space = 8, Unsigned = 16, Hex = 32, Octal = 128, Alt = 256 };  // of the FmtXxx in parser_impl.h
    for (Val v : a.v) x.use(v, a.e);
    if (x.sinks.empty()) return x.whole_random(a[0], "printf"), Val();
    StringView what = fn_name(a.f).substr(10);  // __ftl_put_
    const Val& v = a[0];
    bool plain = !what.starts_with("fmt_");
    if (!plain) what.remove_prefix(4);
    i64 width = plain || !a[1].cint() ? 0 : max<i64>(a[1].i, 0), flags = plain || !a[2].cint() ? what == "u64" ? i64{Unsigned} : 0 : a[2].i, prec = plain || !a[3].cint() ? -1 : a[3].i;
    if (what == "char") return x.sink_add(Val::num(max<i64>(width, 1)), nullptr, v.from, true), Val();
    if (what != "i32" && what != "i64" && what != "u64" && what != "int") {
        const bool real = what == "f64" || what == "ld";
        const i64 most = real ? longest(x, v, char(a[4].i), prec, what == "ld") + !!(flags & (Plus | Space)) : 340;
        if (const String s = what == "f64" && !width && !flags ? as_text(v, char(a[4].i), prec) : ""; !s.empty()) return x.sink_add(Val::num(i64(s.size())), &s, v.from), Val();
        return x.sink_add(x.fresh(Types::ulong_type, v.from, false, a.e->loc, max<i64>(width, 1), max(width, most)), nullptr, v.from), Val();
    }
    const Type* t = what == "i32" ? Types::int_type : Types::long_type;
    Rng r = x.range(v, t);
    if (flags & Unsigned && r.lo < 0) r = {0, r.hi < 0 ? r.hi + (i128{1} << 64) : max<i128>(r.hi, UINT64_MAX)};
    int base = flags & Hex ? 16 : flags & Octal ? 8 : 10;
    String s;
    if (plain && v.cint()) s = flags & Unsigned ? std::to_string(u64(v.i)) : std::to_string(v.i);
    r = s.empty() ? padded(digits(r, base), r, base, width, prec, flags & (Plus | Space) && !(flags & Unsigned), flags & Alt) : Rng{i128(s.size()), i128(s.size())};
    x.sink_add(x.fresh(Types::ulong_type, v.from, x.ends_real(v), a.e->loc, r.lo, r.hi), s.empty() ? nullptr : &s, v.from);
    return {};
}

// long double: 80 bits in memory, followed here with the precision of double
static Val ld_get(X& x, const Val& p) {
    i64 at;
    Obj* o = x.target(p, &at);
    if (!o || o->opaque || o->scalar || at < 0 || !x.grow(*o, at + 10) || at + 10 > i64(o->s.size())) return {};
    if (o->s[usize(at)] == BSide) {
        u32 k = 0;
        std::memcpy(&k, o->b.data() + at, 4);
        return k < o->side.size() && o->side[k].v.k == VK::Flt ? o->side[k].v : Val();
    }
    for (i64 k = 0; k < 10; ++k)
        if (o->s[usize(at + k)] != BKnown) return {};
    u64 m;
    u16 se;
    std::memcpy(&m, o->b.data() + at, 8), std::memcpy(&se, o->b.data() + at + 8, 2);
    f64 v = std::ldexp(f64(m), int(se & 0x7fff) - 16383 - 63);
    return Val::flt(se & 0x8000 ? -v : v);
}

static Val ld_put(X& x, const Val& p, const Val& v) {
    i64 at;
    Obj* o = x.target(p, &at);
    if (!o || o->opaque || o->scalar || at < 0 || !x.grow(*o, at + 16)) return p;
    x.set_state(*o, at, 16, BUnk);
    x.changed(*o);
    if (v.k == VK::Flt) x.put_side(*o, at, 16, v);
    return p;
}

template <ExprKind k> static Val ld_arith(X& x, A& a) { return ld_put(x, a[0], x.arith_fp(k, ld_get(x, a[1]), ld_get(x, a[2]), Types::double_type, a.e)); }

// 0 equal, 1 greater, 2 less
static Val ld_compare(X& x, A& a) {
    Val u = ld_get(x, a[0]), v = ld_get(x, a[1]);
    if (x.branch(x.compare(ExprKind::Lt, u, v, Types::double_type, a.e), Types::int_type, a.e)) return Val::num(2);
    if (x.halt != Halt::No) return {};
    return Val::num(x.branch(x.compare(ExprKind::Gt, u, v, Types::double_type, a.e), Types::int_type, a.e->args()[0]));
}

static const NativeEntry ld_table[] = {
    {"__ftl_ld_bits", [](X& x, A& a) {
        if (!a[1].cint() || !a[2].cint()) return ld_put(x, a[0], Val());
        f64 v = std::ldexp(f64(u64(a[1].i)), int(a[2].i & 0x7fff) - 16383 - 63);
        return ld_put(x, a[0], Val::flt(a[2].i & 0x8000 ? -v : v));
    }},
    {"__ftl_ld_add", ld_arith<ExprKind::Add>}, {"__ftl_ld_sub", ld_arith<ExprKind::Sub>},
    {"__ftl_ld_mul", ld_arith<ExprKind::Mul>}, {"__ftl_ld_div", ld_arith<ExprKind::Div>},
    {"__ftl_ld_neg", [](X& x, A& a) { return ld_put(x, a[0], x.negate(ld_get(x, a[1]), Types::double_type, a.e)); }},
    {"__ftl_ld_cmp", ld_compare}, {"__ftl_ld_cmps", ld_compare},
    {"__ftl_ld_from_i64", [](X& x, A& a) { return ld_put(x, a[0], x.convert(a[1], Types::long_type, Types::double_type, a.e)); }},
    {"__ftl_ld_from_u64", [](X& x, A& a) { return ld_put(x, a[0], x.convert(a[1], Types::ulong_type, Types::double_type, a.e)); }},
    {"__ftl_ld_from_f64", [](X& x, A& a) { return ld_put(x, a[0], a[1]); }},
    {"__ftl_ld_to_f64", [](X& x, A& a) { return ld_get(x, a[0]); }},
    {"__ftl_ld_to_f32", [](X& x, A& a) { return x.convert(ld_get(x, a[0]), Types::double_type, Types::float_type, a.e); }},
    {"__ftl_ld_to_i64", [](X& x, A& a) { return x.convert(ld_get(x, a[0]), Types::double_type, Types::long_type, a.e); }},
    {"__ftl_x87_sqrtl", [](X& x, A& a) {
        Val v = ld_get(x, a[1]);
        if (v.k != VK::Flt) return ld_put(x, a[0], Val());
        if (!v.sym) return ld_put(x, a[0], v.f < 0 ? Val() : Val::flt(std::sqrt(v.f)));
        const Sym s = x.syms[v.sym];
        return ld_put(x, a[0], x.derived_fp(SOp::FSqrt, Types::double_type, s.flo > 0 ? std::sqrt(s.flo) : 0, s.fhi > 0 ? std::sqrt(s.fhi) : 0, s.wide, v,
                                            Types::double_type, Val(), a.e->loc));
    }},
    {"__ftl_x87_fabsl", [](X& x, A& a) {
        Val v = ld_get(x, a[1]);
        return ld_put(x, a[0], v.cflt() ? Val::flt(std::fabs(v.f)) : Val());
    }},
};

static Val quiet(X&, A&) { return {}; }
static Val zero(X&, A&) { return Val::num(0); }
static Val stop(X& x, A&) { return x.at_end(), x.left = true, x.end_way(), Val(); }

// Functions whose result is what the program was told by the system: success or not
static Val status(X& x, A& a) { return x.fresh(Types::int_type, FromSystem, true, a.e->loc, -1, 0); }

static const NativeEntry memory_table[] = {
    // when there is none left for a container, the program ends
    {"malloc", [](X& x, A& a) { return alloc(x, a, a[0], How::Malloc, false, !(x.lib() && !x.frames.back().f->c_runtime), "malloc"); }},
    {"valloc", [](X& x, A& a) { return alloc(x, a, a[0], How::Malloc, false, true, "valloc"); }},
    {"aligned_alloc", [](X& x, A& a) { return alloc(x, a, a[1], How::Malloc, false, true, "aligned_alloc"); }},
    {"memalign", [](X& x, A& a) { return alloc(x, a, a[1], How::Malloc, false, true, "memalign"); }},
    {"calloc", [](X& x, A& a) {
        Val m = a[0], n = a[1];
        if (x.use(m, a.e) | x.use(n, a.e)) return x.heap(Val(), How::Malloc, a.e, true, true);
        Val s = x.arith(ExprKind::Mul, m, n, Types::ulong_type, a.e);
        s.neg = m.neg | n.neg;
        return alloc(x, a, s, How::Malloc, true, true, "calloc");
    }},
    {"realloc", [](X& x, A& a) {
        Val p = a[0];
        if (x.use(p, a.e)) return x.heap(Val(), How::Malloc, a.e, false, true);
        if (a[1].zero() && p.k == VK::Ptr) return x.release(p, How::Malloc, a.e), Val::num(0);  // as glibc does
        Val q = alloc(x, a, a[1], How::Malloc, false, true, "realloc");
        if (x.halt != Halt::No) return q;
        if (p.k == VK::Unk && q.k == VK::Ptr && !(p.nul && !x.syms[p.nul].r.hi)) {  // what was there goes along, known or not
            x.obj(q.obj).fill = BUnk;
            if (u32 from = x.behind(p)) {
                const i64 at = p.i + X::ahead, there = i64(x.obj(from).b.size()) - at, size = x.obj(q.obj).size;
                x.copy(q.obj, 0, from, at, size < 0 ? there : min(there, size));
            }
        }
        if (p.k == VK::Unk && q.nul) x.release(p, How::Malloc, a.e), x.syms[q.nul].revive_syms[0] = p.nul, x.syms[q.nul].revive_syms[1] = p.res;
        if (p.k != VK::Ptr) return q;
        i64 at;
        Obj* o = x.target(p, &at);
        if (o && o->kind == OK::Heap && !o->freed && at == 0 && q.k == VK::Ptr) {
            Obj& n = x.obj(q.obj);
            i64 k = o->size < 0 ? i64(o->b.size()) : o->size;
            if (o->size < 0 && o->fill != BUndef) n.fill = BUnk;
            if (n.size >= 0) k = min(k, n.size);
            x.copy(q.obj, 0, p.obj, 0, k), x.moved(p.obj, q.obj);
            x.obj(q.obj).how = How::Malloc;
        }
        // when it fails, the old memory stays, and is lost if nothing else points to it
        if (o && o->kind == OK::Heap && q.nul) x.syms[q.nul].revive = p.obj;
        x.release(p, How::Malloc, a.e);
        return q;
    }, true},
    {"free", [](X& x, A& a) {
        Val p = a[a.n() - 1];
        x.release(p, marked(a.e, How::Malloc), a.e);
        return Val();
    }, true},
    // Element a[0] of a container that has a[1]
    {"__ftl_hard_index", [](X& x, A& a) {
        if (!a[0].cint() || !a[1].cint() || u64(a[0].i) < u64(a[1].i)) return a[0];
        if (a[0].i == a[1].i && !x.lib() && !leads_there(x.reached, a.e)) return a[0];  // &v[0] of an empty v is only an address
        X::On on = x.about(a[0], a[1]);
        x.report(129, x.user_loc(a.e->loc), a[1].i ? "there is no element " + num_text(a[0].i) + ": the last one is " + num_text(a[1].i - 1) : String("this wants an element of something that is empty"));
        return Val();
    }},
    {"__ftl_alloc_raw", [](X& x, A& a) { return alloc(x, a, a[0], How::New, false, false, "new"); }},
    {"__ftl_alloc", zeroed_or_array},
    {"__ftl_alloc_aligned", zeroed_or_array},
    {"__ftl_pure_virtual", [](X& x, A&) {
        // when nobody knows of which class the object is, it is one that has this function
        Val id = x.class_number();
        if (x.halt == Halt::No) id.cint() ? x.end_way() : void((x.stranger = x.epoch, x.halt = Halt::Library));
        return Val();
    }},
    // new where the program could catch what it throws. Nothing is said about ways on which there is no memory left
    {"__ftl_new_or_throw", [](X& x, A& a) { return alloc(x, a, a[0], How::New, false, false, "new"); }},
    {"__ftl_new_handled", [](X& x, A& a) { return alloc(x, a, a[0], How::New, false, a[2].cint() && a[2].i, "new"); }},
    {"__ftl_new_zero_or_throw", [](X& x, A& a) { return alloc(x, a, a[0], How::New, a[1].i, false, "new"); }},
    {"__ftl_new_array_or_throw", [](X& x, A& a) {
        Val n = a[0];
        if (x.use(n, a.e)) return x.heap(Val(), How::NewArray, a.e, a[3].i, false);
        Val s = x.arith(ExprKind::Mul, n, a[1], Types::ulong_type, a.e);
        s.neg = n.neg;
        if (a[2].i) s = x.arith(ExprKind::Add, s, a[2], Types::ulong_type, a.e), s.neg = n.neg;
        return alloc(x, a, s, How::NewArray, a[3].i, false, "new[]");
    }},
    {"__ftl_new_probe", [](X&, A&) { return Val::num(1); }},
    {"operator new", [](X& x, A& a) { return alloc(x, a, a[0], How::New, false, false, "operator new"); }},
    {"operator new[]", [](X& x, A& a) { return alloc(x, a, a[0], How::NewArray, false, false, "operator new[]"); }},
    {"operator delete", [](X& x, A& a) { return x.release(a[0], How::New, a.e), Val(); }, true},
    {"operator delete[]", [](X& x, A& a) { return x.release(a[0], How::NewArray, a.e), Val(); }, true},
    {"__ftl_alloc_exc", [](X& x, A& a) {
        Val p = x.heap(a[a.n() - 1], How::Malloc, a.e, true, false);
        x.obj(p.obj).shared = true;
        return p;
    }},
    {"__ftl_alloca", [](X& x, A& a) {
        Val n = a[0];
        if (x.use(n, a.e)) return Val();
        x.big_size(n, a.e, "alloca", false);
        if (x.halt != Halt::No) return Val();
        u32 id = x.new_obj(OK::Stack, n.cint() && n.i >= 0 ? n.i : -1, x.user_loc(a.e->loc));
        if (!n.cint()) x.obj(id).vsize = n;
        x.obj(id).how = How::Alloca, x.obj(id).sized = x.rests_on(n);
        x.stack_objs = true;
        return Val::ptr(id);
    }},
    {"memcpy", [](X& x, A& a) { return x.move_bytes(a[0], a[1], a[2], a.e, "memcpy", x.lib()); }, true},
    {"mempcpy", [](X& x, A& a) { return x.move_bytes(a[0], a[1], a[2], a.e, "mempcpy", x.lib()), x.arith(ExprKind::Add, a[0], a[2], Types::long_type, a.e); }, true},
    {"memmove", [](X& x, A& a) { return x.move_bytes(a[0], a[1], a[2], a.e, "memmove", true); }, true},
    {"bcopy", [](X& x, A& a) { return x.move_bytes(a[1], a[0], a[2], a.e, "bcopy", true); }, true},
    {"wmemcpy", [](X& x, A& a) { return x.move_bytes(a[0], a[1], x.arith(ExprKind::Mul, a[2], Val::num(4), Types::ulong_type, a.e), a.e, "wmemcpy", false); }, true},
    {"wmemmove", [](X& x, A& a) { return x.move_bytes(a[0], a[1], x.arith(ExprKind::Mul, a[2], Val::num(4), Types::ulong_type, a.e), a.e, "wmemmove", true); }, true},
    {"memset", [](X& x, A& a) { return x.fill_bytes(a[0], a[1], a[2], 1, a.e, "memset"); }, true},
    {"wmemset", [](X& x, A& a) { return x.fill_bytes(a[0], a[1], a[2], 4, a.e, "wmemset"); }, true},
    {"bzero", [](X& x, A& a) { return x.fill_bytes(a[0], Val::num(0), a[1], 1, a.e, "bzero"); }, true},
    {"explicit_bzero", [](X& x, A& a) { return x.fill_bytes(a[0], Val::num(0), a[1], 1, a.e, "explicit_bzero"); }, true},
    {"memcmp", [](X& x, A& a) {
        Val n = a[2];
        if (x.use(n, a.e)) return Val();
        same_as(x, a[0], a[1]);
        x.region(a[0], n, Acc::Read, a.e, "memcmp"), x.region(a[1], n, Acc::Read, a.e, "memcmp");
        return Val::unk(Src(x.text_from(a[0]) | x.text_from(a[1])));
    }},
    {"memchr", [](X& x, A& a) { return find_byte(x, a, "memchr"); }},
    {"__ftl_memchr_long", [](X& x, A& a) { return find_byte(x, a, "memchr"); }},
    {"wmemchr", [](X& x, A& a) { return find_byte(x, a, "wmemchr", 4); }},
    {"memrchr", [](X& x, A& a) { return find_byte(x, a, "memrchr", 1, true); }},
    {"__ftl_find_swar", find_bytes}, {"__ftl_find_linear", find_bytes},
    {"__ftl_mismatch", [](X& x, A& a) { return find_difference(x, a, "memcmp"); }},
    {"__ftl_mismatch_words", [](X& x, A& a) { return find_difference(x, a, "memcmp"); }},
    {"__ftl_mismatch16", [](X& x, A& a) { return find_difference(x, a, "memcmp"); }},
    {"__ftl_mismatch32", [](X& x, A& a) { return find_difference(x, a, "memcmp"); }},
    {"__ftl_memeq", same_bytes}, {"__ftl_memeq_long", same_bytes}, {"__ftl_memeq32", same_bytes}, {"__ftl_memeq_mid", same_bytes},
};

// Bits of a number: exact for one that is known
template <class F> static Val bits(X& x, A& a, i64 lo, i64 hi, F of) {
    Val v = a[0];
    if (x.use(v, a.e)) return {};
    return v.cint() ? Val::num(of(u64(v.i))) : x.fresh(Types::int_type, v.from, false, a.e->loc, lo, hi);
}

// The storage of a vector changes its size
static Val vec_capacity(X& x, A& a) {
    Val v = a[0], n = x.arith(ExprKind::Mul, a[1], a[2], Types::long_type, a.e);
    i64 at;
    Obj* o = x.target(v, &at);
    if (!o || o->opaque) return Val::num(0);
    Val old = x.load(v, Types::ulong_type, a.e), len = v;
    len.i += 8;
    len = x.arith(ExprKind::Mul, x.load(len, Types::long_type, a.e), a[2], Types::long_type, a.e);
    Val p = x.heap(n, How::Malloc, a.e, false, false);
    x.obj(p.obj).shared = true;
    if (old.k == VK::Ptr) {
        x.move_bytes(p, old, len, a.e, "vector", true);
        x.release(old, How::Malloc, a.e);
    }
    x.store(v, Types::ulong_type, p, a.e);
    v.i += 16;
    x.store(v, Types::long_type, a[1], a.e);
    return Val::num(0);
}

static Val take_node(X& x, A& a) {
    Val p = x.heap(a[0], How::Malloc, a.e, false, false);
    x.obj(p.obj).shared = true;
    return p;
}

static const NativeEntry container_table[] = {
    {"__ftl_vec_set_capacity", vec_capacity, true}, {"__ftl_vec_set_capacity_slow", vec_capacity, true}, {"__ftl_um_vec_set_capacity", vec_capacity, true},
    {"__ftl_vec_reservation", [](X&, A&) { return Val::num(0); }},
    {"__ftl_free_later", [](X& x, A& a) { return x.release(a[0], How::Malloc, a.e), Val(); }, true},
    {"__ftl_str_usable_for", [](X&, A& a) { return a[1]; }},  // what malloc gave, as if it were no more than what was asked for
    {"__ftl_node_take", take_node}, {"__ftl_node_alloc", take_node}, {"__ftl_um_alloc", take_node},
    {"__ftl_node_free", [](X& x, A& a) { return x.release(a[0], How::Malloc, a.e), Val(); }, true},
    {"__ftl_um_node_free", [](X& x, A& a) { return x.release(a[0], How::Malloc, a.e), Val(); }, true},
};

static const NativeEntry string_table[] = {
    {"strlen", [](X& x, A& a) { Val p = a[0]; return x.use(p, a.e) ? Val() : x.length(p, 1, a.e, "strlen"); }},
    {"wcslen", [](X& x, A& a) { Val p = a[0]; return x.use(p, a.e) ? Val() : x.length(p, 4, a.e, "wcslen"); }},
    {"strnlen", [](X& x, A& a) { Val p = a[0]; return x.use(p, a.e) ? Val() : x.length_up_to(p, 1, a[1], a.e, "strnlen"); }},
    {"wcsnlen", [](X& x, A& a) { Val p = a[0]; return x.use(p, a.e) ? Val() : x.length_up_to(p, 4, a[1], a.e, "wcsnlen"); }},
#define TWO_WAYS(str, wcs, ...) \
    {str, [](X& x, A& a) { constexpr u32 w = 1; constexpr const char* what = str; __VA_ARGS__ }}, \
    {wcs, [](X& x, A& a) { constexpr u32 w = 4; constexpr const char* what = wcs; __VA_ARGS__ }}
#define BOTH_SET Val p = a[0], q = a[1]; if (x.use(p, a.e) | x.use(q, a.e)) return Val();
    TWO_WAYS("strcpy", "wcscpy", BOTH_SET return x.copy_string(p, q, nullptr, w, a.e, what, false);),
    TWO_WAYS("stpcpy", "wcpcpy", BOTH_SET Val n = x.length(q, w, a.e, what); x.copy_string(p, q, nullptr, w, a.e, what, false);
             return n.k == VK::Int ? x.arith(ExprKind::Add, p, x.arith(ExprKind::Mul, n, Val::num(w), Types::long_type, a.e), Types::long_type, a.e) : Val();),
    TWO_WAYS("strncpy", "wcsncpy", BOTH_SET return x.copy_string(p, q, &a[2], w, a.e, what, false);),
    TWO_WAYS("strcat", "wcscat", BOTH_SET return x.copy_string(p, q, nullptr, w, a.e, what, true);),
    TWO_WAYS("strncat", "wcsncat", BOTH_SET return x.copy_string(p, q, &a[2], w, a.e, what, true);),
    TWO_WAYS("strcmp", "wcscmp", return compare_text(x, a, w, false, what);),
    TWO_WAYS("strncmp", "wcsncmp", return compare_text(x, a, w, true, what);),
    TWO_WAYS("strcasecmp", "wcscasecmp", return compare_text(x, a, w, false, what);),
    TWO_WAYS("strncasecmp", "wcsncasecmp", return compare_text(x, a, w, true, what);),
    TWO_WAYS("strcoll", "wcscoll", return compare_text(x, a, w, false, what);),
    TWO_WAYS("strchr", "wcschr", return find_char(x, a, w, what);),
    TWO_WAYS("strrchr", "wcsrchr", return find_char(x, a, w, what);),
    TWO_WAYS("strdup", "wcsdup", return duplicate(x, a, w, what);),
    {"strndup", [](X& x, A& a) { return duplicate(x, a, 1, "strndup"); }},
    TWO_WAYS("strstr", "wcsstr", BOTH_SET return find_char(x, a, w, what, x.length(q, w, a.e, what));),
    TWO_WAYS("strpbrk", "wcspbrk", BOTH_SET x.length(q, w, a.e, what); return find_char(x, a, w, what);),
    {"strtok", [](X& x, A& a) { return a[0].k == VK::Ptr ? find_char(x, a, 1, "strtok") : Val(); }},
    {"atoi", [](X& x, A& a) { return number_from_text(x, a, Types::int_type, a[0], 1, "atoi"); }},
    {"atol", [](X& x, A& a) { return number_from_text(x, a, Types::long_type, a[0], 1, "atol"); }},
    {"atoll", [](X& x, A& a) { return number_from_text(x, a, Types::long_type, a[0], 1, "atoll"); }},
    {"atof", [](X& x, A& a) { return number_from_text(x, a, Types::double_type, a[0], 1, "atof"); }},
#define TO_NUMBER(name, type, w) {name, [](X& x, A& a) { if (a[1].k == VK::Ptr) x.store(a[1], Types::long_type, Val(), a.e); \
        return number_from_text(x, a, Types::type, a[0], w, name); }}
    TO_NUMBER("strtol", long_type, 1), TO_NUMBER("strtoll", long_type, 1), TO_NUMBER("strtoul", ulong_type, 1), TO_NUMBER("strtoull", ulong_type, 1),
    TO_NUMBER("strtod", double_type, 1), TO_NUMBER("strtof", float_type, 1),
    {"__ftl_x87_strtold", [](X& x, A& a) {
        if (a[2].k == VK::Ptr) x.store(a[2], Types::long_type, Val(), a.e);
        number_from_text(x, a, Types::double_type, a[1], 1, "strtold");
        if (a[0].k == VK::Ptr) x.havoc(a[0]);
        return a[0];
    }},
    TO_NUMBER("wcstol", long_type, 4), TO_NUMBER("wcstoll", long_type, 4), TO_NUMBER("wcstoul", ulong_type, 4), TO_NUMBER("wcstoull", ulong_type, 4),
    TO_NUMBER("wcstod", double_type, 4), TO_NUMBER("wcstof", float_type, 4),
    {"mbstowcs", [](X& x, A& a) { return transcoded(x, a, a[0], a[1], a[2], 1, 4, "mbstowcs"); }},
    {"wcstombs", [](X& x, A& a) { return transcoded(x, a, a[0], a[1], a[2], 4, 1, "wcstombs"); }},
    {"mbsrtowcs", [](X& x, A& a) { return transcoded_from(x, a, 1, 4, "mbsrtowcs"); }},
    {"wcsrtombs", [](X& x, A& a) { return transcoded_from(x, a, 4, 1, "wcsrtombs"); }},
    {"abs", [](X& x, A& a) { return Val::unk(a[0].from); }},
    {"imaxabs", [](X& x, A& a) {
        Val v = a[0];
        if (x.use(v, a.e) || v.k != VK::Int) return Val::unk(v.from);
        Rng r = x.range(v, Types::long_type);
        if (!v.sym) return Val::num(v.i < 0 ? i64(0 - u64(v.i)) : v.i);
        if (r.lo >= 0) return v;
        return x.derived(SOp::Abs, Types::long_type, {0, min<i128>(max(-r.lo, r.hi), INT64_MAX)}, x.ends_real(v), v, Types::long_type, Val(), a.e->loc);
    }},
};

static const NativeEntry output_table[] = {
    {"__ftl_printf", [](X& x, A& a) { return x.formatted(a[0], a[1], 1, a.e, nullptr, nullptr, "printf"); }},
    {"printf", [](X& x, A& a) { return x.formatted(a[0], a[1], 1, a.e, nullptr, nullptr, "printf"); }},
    {"vprintf", [](X& x, A& a) { return x.formatted(a[0], a[1], 1, a.e, nullptr, nullptr, "vprintf"); }},
    {"wprintf", [](X& x, A& a) { return x.formatted(a[0], a[1], 4, a.e, nullptr, nullptr, "wprintf"); }},
    {"vwprintf", [](X& x, A& a) { return x.formatted(a[0], a[1], 4, a.e, nullptr, nullptr, "vwprintf"); }},
    {"fprintf", [](X& x, A& a) { return x.formatted(a[1], a[2], 1, a.e, nullptr, nullptr, "fprintf", &a[0]); }},
    {"vfprintf", [](X& x, A& a) { return x.formatted(a[1], a[2], 1, a.e, nullptr, nullptr, "vfprintf", &a[0]); }},
    {"fwprintf", [](X& x, A& a) { return x.formatted(a[1], a[2], 4, a.e, nullptr, nullptr, "fwprintf", &a[0]); }},
    {"vfwprintf", [](X& x, A& a) { return x.formatted(a[1], a[2], 4, a.e, nullptr, nullptr, "vfwprintf", &a[0]); }},
    {"dprintf", [](X& x, A& a) { return x.formatted(a[1], a[2], 1, a.e, nullptr, nullptr, "dprintf"); }},
    {"sprintf", [](X& x, A& a) { return x.formatted(a[1], a[2], 1, a.e, &a[0], nullptr, "sprintf"); }},
    {"vsprintf", [](X& x, A& a) { return x.formatted(a[1], a[2], 1, a.e, &a[0], nullptr, "vsprintf"); }},
    {"snprintf", [](X& x, A& a) { return x.formatted(a[2], a[3], 1, a.e, &a[0], &a[1], "snprintf"); }},
    {"vsnprintf", [](X& x, A& a) { return x.formatted(a[2], a[3], 1, a.e, &a[0], &a[1], "vsnprintf"); }},
    {"swprintf", [](X& x, A& a) { return x.formatted(a[2], a[3], 4, a.e, &a[0], &a[1], "swprintf"); }},
    {"vswprintf", [](X& x, A& a) { return x.formatted(a[2], a[3], 4, a.e, &a[0], &a[1], "vswprintf"); }},
    {"asprintf", [](X& x, A& a) {
        Val r = x.formatted(a[1], a[2], 1, a.e, nullptr, nullptr, "asprintf");
        x.store(a[0], Types::long_type, x.heap(Val(), How::Malloc, a.e, false, false), a.e);
        return r;
    }},
    // either there is new memory, or the answer says why not and the pointer stays as it was
    {"posix_memalign", [](X& x, A& a) {
        if (!x.fork(a.e)) return x.fresh(Types::int_type, FromSystem, true, a.e->loc, 12, 22);
        Val p = alloc(x, a, a[2], How::Malloc, false, false, "posix_memalign");
        if (x.halt == Halt::No) x.store(a[0], Types::long_type, p, a.e);
        return Val::num(0);
    }},
    {"syslog", [](X& x, A& a) { return x.formatted(a[1], a[2], 1, a.e, nullptr, nullptr, "syslog"), Val(); }},
    // printf with a constant format, taken apart by the compiler
    {"__ftl_put_fmt_cstr", [](X& x, A& a) { return put_text(x, a, 0, 1, "printf"); }},
    {"__ftl_put_fmt_wstr", [](X& x, A& a) { return put_text(x, a, 0, 4, "printf"); }},
    {"__ftl_put_fmt_str", [](X& x, A& a) { return put_text(x, a, 0, 1, "printf"); }},
    {"__ftl_fprint_s", [](X& x, A& a) { return put_text(x, a, 1, 1, "fprintf", &a[0]), Val(); }},
    {"__ftl_put_str", [](X& x, A& a) {
        String s;
        Val n = a[1];
        if (!x.sinks.empty() && n.cint() && x.constant_text(a[0], s)) s = s.substr(0, usize(n.i)), x.sink_add(n, &s, 0);
        else x.sink_add(n, nullptr, 0, true);
        return Val();
    }},
    {"__ftl_put_char", [](X& x, A& a) {
        Val c = a[0];
        x.use(c, a.e);
        String s(1, c.cint() ? char(c.i) : ' ');
        x.sink_add(Val::num(1), c.cint() ? &s : nullptr, c.from, true);
        return Val();
    }},
    {"__ftl_out_begin", quiet}, {"__ftl_out_end", quiet}, {"__ftl_before_stderr", quiet}, {"__ftl_osb_take", quiet},
    {"__ftl_sink_open", [](X& x, A& a) {
        x.sinks.push_back({a[0].obj, a[1], a[2], {}, {}, true, {0, 0}, 0, false});
        return Val();
    }},
    {"__ftl_sink_close", [](X& x, A& a) { return x.sink_close(a.e, "snprintf"); }},
    {"puts", [](X& x, A& a) { return put_text(x, a, a.n() - 1, 1, "puts"), Val(); }},
    {"fputs", [](X& x, A& a) { return put_text(x, a, 0, 1, "fputs", &a[1]), Val(); }},
    {"fputws", [](X& x, A& a) { return put_text(x, a, 0, 4, "fputws", &a[1]), Val(); }},
    {"perror", [](X& x, A& a) { return a[0].k == VK::Ptr ? put_text(x, a, 0, 1, "perror") : Val(); }},
    {"putchar", [](X& x, A& a) { Val c = a[a.n() - 1]; return x.use(c, a.e), Val(); }},
    {"fputc", [](X& x, A& a) { Val c = a[0]; return x.use(c, a.e), Val(); }},
    {"putc", [](X& x, A& a) { Val c = a[0]; return x.use(c, a.e), Val(); }},
    {"fputwc", [](X& x, A& a) { Val c = a[0]; return x.use(c, a.e), Val(); }},
    {"putwc", [](X& x, A& a) { Val c = a[0]; return x.use(c, a.e), Val(); }},
    {"fflush", [](X&, A&) { return Val(); }},
};

// The day of a time. It only fails for a year that no int can hold, and nobody asks for that
static Val calendar(X& x, A& a) { return x.store(a[1], Types::int_type, Val::unk(), a.e), x.havoc(a[1]), a[1]; }

// "Thu Jan  1 00:00:00 1970\n"
static Val date_text(X& x, A& a) {
    Val p = a[1];
    if (x.use(p, a.e) || !x.region(p, Val::num(26), Acc::Write, a.e, "asctime_r")) return p;
    return x.printed(p, 26, 1, FromSystem, false), x.known_length(p, 1, Val::num(25)), p;
}

static const NativeEntry misc_table[] = {
    {"exit", stop}, {"_exit", stop}, {"_Exit", stop}, {"quick_exit", stop}, {"abort", stop}, {"longjmp", stop}, {"siglongjmp", stop}, {"_longjmp", stop},
    {"__ftl_exit", stop}, {"__builtin_trap", stop}, {"__builtin_unreachable", stop},
    {"setjmp", zero}, {"_setjmp", zero}, {"sigsetjmp", zero}, {"__builtin_is_constant_evaluated", zero}, {"__ftl_cap_level", zero},
    {"__ftl_cap_unwind", quiet}, {"__ftl_statics_register", quiet}, {"atexit", zero}, {"srand", quiet}, {"srandom", quiet}, {"tzset", quiet},
    {"__ftl_alloca_mark", zero}, {"__ftl_alloca_release", quiet},
    {"rand", [](X& x, A& a) { return x.fresh(Types::int_type, FromRand, true, x.user_loc(a.e->loc), 0, INT32_MAX); }},
    {"random", [](X& x, A& a) { return x.fresh(Types::long_type, FromRand, true, x.user_loc(a.e->loc), 0, INT32_MAX); }},
    {"rand_r", [](X& x, A& a) { return x.fresh(Types::int_type, FromRand, true, x.user_loc(a.e->loc), 0, INT32_MAX); }},
    {"arc4random", [](X& x, A& a) { return x.fresh(Types::uint_type, FromRand, true, x.user_loc(a.e->loc)); }},
    {"localtime_r", calendar}, {"gmtime_r", calendar}, {"asctime_r", date_text},
    {"time", [](X& x, A& a) {
        Val t = x.fresh(Types::long_type, FromSystem, false, a.e->loc, 0, i128{1} << 40);
        if (a[0].k == VK::Ptr) x.store(a[0], Types::long_type, t, a.e);
        return t;
    }},
    {"clock", [](X& x, A& a) { return x.fresh(Types::long_type, FromSystem, false, a.e->loc, 0, i128{1} << 50); }},
    // whether a character is of a class: when it is, it lies between these two
    {"__ftl_ctype_is", [](X& x, A& a) {
        Val c = a[0];
        if (x.use(c, a.e) || c.k != VK::Int || !a[1].cint()) return x.fresh(Types::int_type, c.from, true, a.e->loc, 0, 255);
        const i64 bits = a[1].i;
        if (!c.sym) {
            const int k = int(c.i & 255);
            return Val::num(k > 127 ? 0 : ((std::isupper(k) ? 1 : 0) | (std::islower(k) ? 2 : 0) | (std::isdigit(k) ? 4 : 0) | (std::isspace(k) ? 8 : 0) | (std::ispunct(k) ? 16 : 0) | (std::isxdigit(k) ? 32 : 0)) & bits);
        }
        return x.derived(SOp::Class, Types::int_type, {0, bits}, true, c, Types::int_type, Val::num(bits), a.e->loc);
    }},
    {"getpid", [](X& x, A& a) { return x.fresh(Types::int_type, FromSystem, false, a.e->loc, 1, 1 << 22); }},
    {"__builtin_popcountll", [](X& x, A& a) { return bits(x, a, 0, 64, [](u64 v) { return i64(__builtin_popcountll(v)); }); }},
    {"__builtin_ctzll", [](X& x, A& a) { return bits(x, a, 0, 63, [](u64 v) { return v ? i64(__builtin_ctzll(v)) : i64(0); }); }},
    {"__builtin_clzll", [](X& x, A& a) { return bits(x, a, 0, 63, [](u64 v) { return v ? i64(__builtin_clzll(v)) : i64(63); }); }},
    {"__builtin_ftl_mulhi_u64", [](X& x, A& a) {
        Val u = a[0], v = a[1];
        if (x.use(u, a.e) | x.use(v, a.e)) return Val();
        return u.cint() && v.cint() ? Val::num(i64(u64(u128(u64(u.i)) * u64(v.i) >> 64))) : Val::unk(Src(u.from | v.from));
    }},
    // whoever waits for a lock gets it in the end
    {"__ftl_mutex_lock_slow", [](X& x, A& a) { return a[0].k == VK::Ptr ? (x.store(a[0], Types::int_type, Val::num(1), a.e), Val()) : Val(); }},
    {"__ftl_assert_fail", [](X& x, A& a) {
        String s;
        // assert(0) in a function that nobody calls says just that, and so does one that something led to that is not known. When it
        // looks at what comes from outside, it does what it is there for, and only hurts when somebody else can stop the program
        const bool known = x.entry == x.start && x.last_open < x.frames.back().epoch && std::none_of(x.made.begin(), x.made.end(), [&](const X::Made& m) { return any_of(x.frames, [&](const X::Frame& f) { return f.id == m.frame; }); });
        if (x.sure && (x.chosen || known) && !x.lib()) {
            x.constant_text(a[0], s);
            x.report(617, a.e->loc, "this assertion can fail" + (s.empty() ? String() : ": nothing makes sure that '" + s + "' holds"), {}, x.chosen && !by_others(x.chosen));
        }
        return x.end_way(), Val();
    }},
    {"__assert_fail", stop},
    {"sin", [](X& x, A& a) { return math1(x, a, [](f64 v) { return std::sin(v); }); }},
    {"cos", [](X& x, A& a) { return math1(x, a, [](f64 v) { return std::cos(v); }); }},
    {"tan", [](X& x, A& a) { return math1(x, a, [](f64 v) { return std::tan(v); }); }},
    {"exp", [](X& x, A& a) { return math1(x, a, [](f64 v) { return std::exp(v); }); }},
    {"log", [](X& x, A& a) { return math1(x, a, [](f64 v) { return std::log(v); }); }},
    {"log10", [](X& x, A& a) { return math1(x, a, [](f64 v) { return std::log10(v); }); }},
    {"log2", [](X& x, A& a) { return math1(x, a, [](f64 v) { return std::log2(v); }); }},
    {"pow", [](X& x, A& a) {
        Val u = a[0], v = a[1];
        if (x.use(u, a.e) | x.use(v, a.e)) return Val();
        return u.cflt() && v.cflt() ? Val::flt(std::pow(u.f, v.f)) : x.fresh(Types::double_type, Src(u.from | v.from), false, a.e->loc);
    }},
};

// The function that stands for f, if there is one. All of these are part of the library: a function of the user's that
// has the same name is not looked for here
Exec::Known Exec::native(const Func* f) {
    if (auto it = native_of.find(f); it != native_of.end()) return it->second;
    static const UnorderedMap<u32, Known>* const names = [] {
        auto* m = new UnorderedMap<u32, Known>;
        auto add = [&](const NativeEntry* t, usize n) {
            for (usize k = 0; k < n; ++k) (*m)[interner().intern(t[k].name)] = {t[k].fn, t[k].carries};
        };
        add(memory_table, std::size(memory_table)), add(container_table, std::size(container_table)), add(string_table, std::size(string_table));
        add(output_table, std::size(output_table)), add(misc_table, std::size(misc_table)), add(ld_table, std::size(ld_table));
        NativeTables s = stream_tables();
        add(s.input, s.inputs), add(s.system, s.systems);
        for (NativeTable t : {windows_natives(), record_natives()}) add(t.all, t.n);
        return m;
    }();
    Known n{nullptr, false};
    StringView name = fn_name(f);
    if (auto it = names->find(f->name); it != names->end() && !f->cls) n = it->second;
    else if (name.starts_with("__ftl_put_")) n.fn = put_number;
    else if (name.starts_with("__ftl_x87_") && f->ty->base->is_aggregate()) n.fn = [](X& x, A& a) { return ld_put(x, a[0], Val()); };
    else if (StringView u = f->runtime ? StringView() : usual_name(name); !u.empty() && names->contains(interner().intern(u))) n = names->find(interner().intern(u))->second;
    else n.fn = stream_native(f, name);
    static const UnorderedSet<StringView> asking = {"strchr", "wcschr", "strrchr", "wcsrchr", "strstr", "wcsstr", "strpbrk", "wcspbrk", "memchr", "wmemchr", "strcmp", "wcscmp",
        "strncmp", "wcsncmp", "strcasecmp", "wcscasecmp", "strncasecmp", "wcsncasecmp", "memcmp", "wmemcmp", "atoi", "atol", "atoll", "atof"};
    if (n.fn && asking.contains(name)) n.asks = true;
    static const u32 string_type = interner().intern("__ftl_string");
    if (!n.fn && name.starts_with("__ftl_str_") && !f->params.empty() && f->params[0]->ty->is_ptr())
        if (const Type* s = f->params[0]->ty->base; s->is_struct() && s->sd && s->sd->name == string_type && !(Types::pointee_cv(f->params[0]->ty) & Type::cv_const)) n.text = true;
    return native_of[f] = n;
}

// The object that a pointer leads to, known or not
u32 Exec::led_to(const Val& p) const { return p.k == VK::Ptr ? p.obj : p.k == VK::Unk ? syms[place_of(p)].behind : 0; }

bool Exec::still(const Answer& a) const {
    for (usize k = 0; k < a.args.size(); ++k)
        if (const u32 id = led_to(a.args[k]))
            if (const Obj& o = obj(id); o.ver != a.vers[k] || o.freed || o.ended) return false;
    return true;
}

Exec::Answer* Exec::asked_before(const Func* f, const Vec<Val>& args) {
    for (Answer& a : answers)
        if (a.f == f && a.args.size() == args.size() && std::equal(args.begin(), args.end(), a.args.begin(), [&](const Val& x, const Val& y) { return alike(x, y); })) return &a;
    return nullptr;
}

void Exec::answered(const Func* f, const Vec<Val>& args, const Val& v) {
    Answer* a = asked_before(f, args);
    if (!a) {
        if (answers.size() > 15) answers.erase(answers.begin());
        a = &answers.emplace_back(f, args);
    }
    a->v = v, a->vers.clear();
    for (const Val& p : args) {
        const u32 id = p.k == VK::Unk ? behind(p) : led_to(p);
        a->vers.push_back(id ? obj(id).ver : 0);
    }
}

// v is what f answers now. When it was asked the same before, that is the answer
Val Exec::same_answer(const Func* f, const Vec<Val>& args, Val v, SrcLoc at) {
    if (halt != Halt::No || (v.k != VK::Unk && !v.sym && !v.nul)) return v;
    for (const Val& a : args)
        if (a.k == VK::Undef || (a.k == VK::Unk && !behind(a))) return v;
    if (const Answer* a = asked_before(f, args); a && still(*a)) return a->v;
    if (v.k == VK::Unk && f->ty->base->is_integer()) v = fresh(f->ty->base, v.from, false, at);
    return answered(f, args, v), v;
}

}
