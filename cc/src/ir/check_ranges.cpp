// The range of every number (-fchecked): the smallest and the largest value that an integer can have, at each place of a
// function. What cannot fail goes: overflow tests, index tests, and checks of an object that is known.
//
// The walk goes down the dominator tree. A branch, a test that did not stop the program and a check that passed narrow the
// ranges for the blocks below. The values of a loop start with what enters the loop and grow, walk by walk, until nothing
// changes: a range that grew jumps to the next constant of the function, in the end to the limit of its type. One more walk
// narrows them to what the loop really computes, and changes the code.
#include "ir/alive.h"
#include "ir/builder.h"
#include "ir/cfg.h"
#include "ir/checks.h"
#include "ir/passes.h"
#include "ir/util.h"

namespace Ftl::IR {

namespace {

constexpr Between nothing = {1, 0};

struct Numbers {
    using Big = __int128;
    static constexpr int more_walks = 12;

    const Module& m;
    Function& f;
    InstMap<Between> now;
    struct Undo {
        i32 id;
        Between was;
    };
    Vec<Undo> undo;
    // Sums, differences and products of which a test has shown that they do not overflow.
    struct Exact {
        const Inst *x, *y;
        Op op;
    };
    Vec<Exact> exact;
    // For each phi, where the ranges begin that its operands have at the ends of the blocks they come from.
    InstMap<u32> slot;
    Vec<Between> edges;
    struct Head {
        Inst* phi;
        int grown;
        bool sums;
    };
    Vec<Head> heads;
    Vec<i64> stops;
    struct Table {
        i64 global;
        Ty mem;
        bool sign;
        u32 stride, first;
        Between r;
    };
    Vec<Table> tables;
    Vec<Pair<Inst*, bool>> quotients;
    // Bytes, counted from a pointer, that are in one object, which is alive. Null is no such pointer, but may still be possible.
    struct Room {
        Between bytes;
        bool lasts = false, unless_null = false;
    };
    WhileAlive<Room> alive;
    BlockMap<u8> reached;
    // What this function adds to what is known of the whole program
    struct Said {
        u32 of;  // which of Module::known
        Given is;
    };
    Vec<Said>* tell = nullptr;
    InstMap<u8> waits;          // for the result of a function that did not return so far: this value does not exist yet
    bool first = true, growing = true, folding = false, everything = false, woke = false;
    // No execution gets here: a branch wants a value that its operand does not have.
    bool never = false;
    bool changed = false, dropped = false;
    int inner = 0;

    Numbers(const Module& module, Function& fn) : m(module), f(fn), now(fn, nothing), slot(fn, 0u), alive(fn), reached(fn) {}

    static Between whole(Ty t) { return t == Ty::I32 ? Between{INT32_MIN, INT32_MAX} : Between{INT64_MIN, INT64_MAX}; }
    static bool number(const Inst* v) { return v->ty == Ty::I32 || v->ty == Ty::I64; }
    static bool in(Big lo, Big hi, Ty t) {
        Between w = whole(t);
        return lo >= w.lo && hi <= w.hi;
    }
    // Numbers that must be in the range of the type, or else the result has left it.
    static Between wrapped(Big lo, Big hi, Ty t, bool safe) {
        Between w = whole(t);
        if (in(lo, hi, t)) return {i64(lo), i64(hi)};
        if (!safe || lo > w.hi || hi < w.lo) return w;
        return {lo < w.lo ? w.lo : i64(lo), hi > w.hi ? w.hi : i64(hi)};
    }

    void narrow(const Inst* v, Between r) {
        undo.push_back({v->id, now[v]});
        now[v] = r;
    }
    void back_to(usize to) {
        while (undo.size() > to) {
            now[undo.back().id] = undo.back().was;
            undo.pop_back();
        }
    }

    // What v can be here. A narrower range of what v was computed from narrows v, too.
    Between get(const Inst* v, int d = 3) {
        if (v->is_const()) {
            i64 k = wrap_to(v->ty, v->imm);
            return {k, k};
        }
        if (!number(v)) return whole(Ty::I64);
        Between r = now[v];
        if (r.none()) r = whole(v->ty);
        if (!d || r.one()) return r;
        switch (v->op) {
            case Op::SExt: case Op::ZExt: case Op::Trunc: case Op::Copy: case Op::Select: case Op::Neg: break;
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Shl: case Op::Sar: case Op::Shr: case Op::And:
                if (v->ops[1]->is_const()) break;
                return r;
            default: return r;
        }
        Between s = meet(r, eval(v, d - 1));
        return s.none() ? r : s;
    }

    bool is_exact(const Inst* i) const {
        if (i->nsw) return true;
        for (usize k = exact.size(), n = 0; k-- > 0 && n < 24; ++n) {
            const Exact& e = exact[k];
            if (e.op == i->op && ((e.x == i->ops[0] && e.y == i->ops[1]) || (e.op != Op::Sub && e.x == i->ops[1] && e.y == i->ops[0])))
                return true;
        }
        return false;
    }

    static void arithmetic(Op op, Between x, Between y, Big& lo, Big& hi) {
        if (op == Op::Add) {
            lo = Big(x.lo) + y.lo, hi = Big(x.hi) + y.hi;
        } else if (op == Op::Sub) {
            lo = Big(x.lo) - y.hi, hi = Big(x.hi) - y.lo;
        } else {
            Big c[4] = {Big(x.lo) * y.lo, Big(x.lo) * y.hi, Big(x.hi) * y.lo, Big(x.hi) * y.hi};
            lo = hi = c[0];
            for (Big v : c) lo = v < lo ? v : lo, hi = v > hi ? v : hi;
        }
    }
    // The bits that all numbers of x have in common with their sign: they are from -2^k to 2^k - 1.
    static int bits(Between x) {
        u64 a = u64(x.lo < 0 ? ~x.lo : x.lo), b = u64(x.hi < 0 ? ~x.hi : x.hi);
        return std::bit_width(max(a, b));
    }

    Between eval(const Inst* i, int d) {
        const Ty t = i->ty;
        const Between all = whole(t);
        const i64 width = t == Ty::I32 ? 32 : 64;
        auto op = [&](usize k) { return get(i->ops[k], d); };
        switch (i->op) {
            case Op::Const: return get(i);
            case Op::Copy: return i->ops[0]->ty == t ? op(0) : all;
            case Op::Add:
            case Op::Sub:
            case Op::Mul: {
                if (i->ops[0]->ty != t || i->ops[1]->ty != t) return all;
                Big lo, hi;
                arithmetic(i->op, op(0), op(1), lo, hi);
                return wrapped(lo, hi, t, !in(lo, hi, t) && is_exact(i));
            }
            case Op::Neg: {
                Between x = op(0);
                return wrapped(-Big(x.hi), -Big(x.lo), t, i->nsw);
            }
            case Op::Not: {
                Between x = op(0);
                return {~x.hi, ~x.lo};
            }
            case Op::Shl: {
                Between x = op(0), s = op(1);
                if (s.lo < 0 || s.hi >= width) return all;
                Big lo = Big(x.lo) << (x.lo < 0 ? s.hi : s.lo), hi = Big(x.hi) << (x.hi < 0 ? s.lo : s.hi);
                return wrapped(lo, hi, t, i->nsw);
            }
            case Op::Sar:
            case Op::Shr: {
                Between x = op(0), s = op(1);
                if (s.lo < 0 || s.hi >= width) s = {0, width - 1};
                if (i->op == Op::Shr && x.lo < 0) {
                    if (x.hi < 0 && s.one() && s.lo > 0) {
                        u64 mask = t == Ty::I32 ? 0xffffffffu : ~u64{0};
                        return {i64((u64(x.lo) & mask) >> s.lo), i64((u64(x.hi) & mask) >> s.lo)};
                    }
                    return s.lo > 0 ? Between{0, i64((t == Ty::I32 ? 0xffffffffu : ~u64{0}) >> s.lo)} : all;
                }
                return {x.lo >> (x.lo < 0 ? s.lo : s.hi), x.hi >> (x.hi < 0 ? s.hi : s.lo)};
            }
            case Op::And: {
                Between x = op(0), y = op(1);
                if (y.one() && y.lo >= 0 && (u64(y.lo) & (u64(y.lo) + 1)) == 0 && x.lo >= 0 && x.hi <= y.lo) return x;
                if (x.lo >= 0 && y.lo >= 0) return {0, min(x.hi, y.hi)};
                if (y.lo >= 0) return {0, y.hi};
                if (x.lo >= 0) return {0, x.hi};
                int k = max(bits(x), bits(y));
                i64 low = k >= 63 ? INT64_MIN : -(i64{1} << k);
                return meet(all, {low, max(x.hi, y.hi)});
            }
            case Op::Or: {
                Between x = op(0), y = op(1);
                int k = max(bits(x), bits(y));
                i64 top = k >= 63 ? INT64_MAX : (i64{1} << k) - 1;
                if (x.lo >= 0 && y.lo >= 0) return {max(x.lo, y.lo), min(top, y.hi > INT64_MAX - x.hi ? INT64_MAX : x.hi + y.hi)};
                if (x.hi < 0 || y.hi < 0) return {x.hi < 0 && y.hi < 0 ? max(x.lo, y.lo) : x.hi < 0 ? x.lo : y.lo, -1};
                return meet(all, {min(x.lo, y.lo), top});
            }
            case Op::Xor: {
                Between x = op(0), y = op(1);
                int k = max(bits(x), bits(y));
                i64 top = k >= 63 ? INT64_MAX : (i64{1} << k) - 1;
                if (x.lo >= 0 && y.lo >= 0) return {0, min(top, y.hi > INT64_MAX - x.hi ? INT64_MAX : x.hi + y.hi)};
                return meet(all, {-top - 1, top});
            }
            case Op::SDiv: {
                Between x = op(0), y = op(1);
                if (y.lo > 0) return {x.lo < 0 ? x.lo / y.lo : x.lo / y.hi, x.hi < 0 ? x.hi / y.hi : x.hi / y.lo};
                if (x.lo == all.lo) return all;
                i64 top = max(x.lo < 0 ? -x.lo : x.lo, x.hi < 0 ? -x.hi : x.hi);
                return {-top, top};
            }
            case Op::UDiv: {
                Between x = op(0), y = op(1);
                if (x.lo >= 0 && y.lo > 0) return {x.lo / y.hi, x.hi / y.lo};
                if (x.lo >= 0) return {0, x.hi};
                if (y.lo > 1) return {0, i64((t == Ty::I32 ? 0xffffffffu : ~u64{0}) / u64(y.lo))};
                return all;
            }
            case Op::SRem: {
                Between x = op(0), y = op(1);
                if (y.lo == all.lo) return x.lo >= 0 ? Between{0, x.hi} : all;
                i64 top = max(y.lo < 0 ? -y.lo : y.lo, y.hi < 0 ? -y.hi : y.hi) - 1;
                if (top < 0) return all;
                return {x.lo >= 0 ? 0 : max(x.lo, -top), x.hi <= 0 ? 0 : min(x.hi, top)};
            }
            case Op::URem: {
                Between x = op(0), y = op(1);
                if (y.lo <= 0) return x.lo >= 0 ? Between{0, x.hi} : all;
                if (x.lo >= 0 && x.hi < y.lo) return x;
                return {0, x.lo >= 0 ? min(x.hi, y.hi - 1) : y.hi - 1};
            }
            case Op::SExt: return i->ops[0]->ty == Ty::I32 ? op(0) : all;
            case Op::ZExt: {
                if (i->ops[0]->ty != Ty::I32) return all;
                Between x = op(0);
                constexpr i64 k = i64{1} << 32;
                return x.lo >= 0 ? x : x.hi < 0 ? Between{x.lo + k, x.hi + k} : Between{0, k - 1};
            }
            case Op::Trunc: {
                if (t != Ty::I32 || !number(i->ops[0])) return all;
                Between x = op(0);
                return all.has(x) ? x : all;
            }
            case Op::SExt8: return within_bits(op(0), {INT8_MIN, INT8_MAX});
            case Op::ZExt8: return within_bits(op(0), {0, UINT8_MAX});
            case Op::SExt16: return within_bits(op(0), {INT16_MIN, INT16_MAX});
            case Op::ZExt16: return within_bits(op(0), {0, UINT16_MAX});
            case Op::Popcnt:
            case Op::Clz:
            case Op::Ctz: return {0, width};
            case Op::Ovf: return {0, 1};
            case Op::Select: {
                if (!number(i->ops[1]) || !number(i->ops[2])) return all;
                if (inner == 2) return join(get(i->ops[1], 0), get(i->ops[2], 0));
                const usize mark = undo.size(), marked = exact.size();
                const bool was = never;
                Between r = nothing;
                ++inner;
                for (int k = 1; k <= 2; ++k) {
                    never = false;
                    assume(i->ops[0], k == 1, 3);
                    if (!never) r = join(r, get(i->ops[k], d));
                    back_to(mark), exact.resize(marked);
                }
                never = was, --inner;
                return r.none() ? all : r;
            }
            case Op::Load: return loaded(i);
            case Op::Arg: case Op::Call: { // small ones are extended by whoever passes or returns them
                Between r = i->mem == Ty::I8 || i->mem == Ty::I16 ? type_range(i->mem, i->mem_signed) : all;
                const Given* g = given_of(i);
                return g && !meet(r, g->number).none() ? meet(r, g->number) : r;
            }
            default: break;
        }
        return is_compare(i->op) ? Between{0, 1} : all;
    }
    static Between within_bits(Between x, Between b) { return b.has(x) ? x : b; }

    static Between type_range(Ty mem, bool sign) {
        switch (mem) {
            case Ty::I8: return sign ? Between{INT8_MIN, INT8_MAX} : Between{0, UINT8_MAX};
            case Ty::I16: return sign ? Between{INT16_MIN, INT16_MAX} : Between{0, UINT16_MAX};
            case Ty::I32: return sign ? Between{INT32_MIN, INT32_MAX} : Between{0, UINT32_MAX};
            default: return whole(Ty::I64);
        }
    }
    // Where in a global variable an address is: a multiple of stride, plus off.
    struct Place {
        const Inst* global = nullptr;
        i64 off = 0;
        u64 stride = 0;
    };
    static bool placed(const Inst* address, Place& p) {
        const Inst* work[6] = {address};
        for (usize n = 1; n;) {
            const Inst* a = work[--n];
            if (a->op == Op::Add && n + 2 <= 6) {
                work[n++] = a->ops[0], work[n++] = a->ops[1];
            } else if (a->op == Op::GlobalAddr && !p.global) {
                p.global = a;
            } else if (a->is_const()) {
                if (__builtin_add_overflow(p.off, a->imm, &p.off)) return false;
            } else {
                u64 s = 1;
                if (a->op == Op::Shl && a->ops[1]->is_const() && u64(a->ops[1]->imm) < 16) s = u64{1} << a->ops[1]->imm;
                else if (a->op == Op::Mul && a->ops[1]->is_const() && a->ops[1]->imm > 0 && a->ops[1]->imm < (1 << 16)) s = u64(a->ops[1]->imm);
                p.stride = std::gcd(p.stride, s);
            }
        }
        return p.global;
    }
    static u32 first_of(const Place& p, u64 stride) {
        return stride ? u32(((p.off % i64(stride)) + i64(stride)) % i64(stride)) : u32(p.off);
    }
    // The numbers that the program keeps there
    static const Held* held(const Module& m, const Place& p, Ty mem) {
        auto it = std::ranges::partition_point(m.held, [&](const Held& h) { return h.global < p.global->imm; });
        for (; it != m.held.end() && it->global == p.global->imm; ++it)
            if (it->first == first_of(p, it->stride) && it->width == ty_size(mem)) return &*it;
        return nullptr;
    }

    // A load gives what its type can hold, or what is in a table that nobody writes to, or what the program keeps there.
    Between loaded(const Inst* i) {
        Between r = whole(i->ty);
        if (i->boolean && i->mem == Ty::I8) return {0, 1};
        if (i->mem != Ty::I8 && i->mem != Ty::I16 && i->mem != Ty::I32 && i->mem != i->ty) return r;
        if (i->mem != i->ty) r = type_range(i->mem, i->mem_signed);
        Place p;
        if (!placed(i->ops[0], p)) return r;
        const Inst* g = p.global;
        if (const Held* h = held(m, p, i->mem)) {
            Between s = meet(r, m.known[h->at + (i->mem != i->ty && !i->mem_signed)].number);
            return s.none() ? r : s;
        }
        const i64 off = p.off;
        const u64 stride = p.stride;
        if (!stride) return r;
        const u8* data = nullptr;
        u64 size = 0, given = 0;
        if (g->imm < 0) {
            if (usize(-1 - g->imm) >= f.local_consts.size()) return r;
            const Vec<u8>& local = f.local_consts[-1 - g->imm];
            data = local.data(), size = given = local.size();
        } else {
            if (usize(g->imm) >= m.written_globals.size() || m.written_globals[g->imm]) return r;
            const Global& gl = m.globals[g->imm];
            if (gl.tls || !gl.relocs.empty()) return r;
            data = gl.data.data(), size = gl.size, given = gl.zero ? 0 : gl.data.size();
        }
        const u32 w = ty_size(i->mem), at0 = u32(((off % i64(stride)) + i64(stride)) % i64(stride));
        if (w > size || size / stride > 8192) return r;
        for (const Table& k : tables)
            if (k.global == g->imm && k.mem == i->mem && k.sign == i->mem_signed && k.stride == stride && k.first == at0) return meet(k.r, r);
        Between seen = nothing;
        for (u64 at = at0; at + w <= size; at += stride) {
            u64 v = 0;
            for (u32 q = 0; q < w; ++q) v |= u64{at + q < given ? data[at + q] : u8{0}} << (8 * q);
            i64 x = i->mem_signed && w < 8 ? i64(v << (64 - 8 * w)) >> (64 - 8 * w) : i64(v);
            if (i->ty == Ty::I32) x = i32(u32(x));
            seen = join(seen, {x, x});
        }
        if (seen.none()) seen = r;
        tables.push_back({g->imm, i->mem, i->mem_signed, u32(stride), at0, seen});
        return meet(seen, r).none() ? r : meet(seen, r);
    }

    // v is known to be in r here, and with that what v was computed from.
    void learn(const Inst* v, Between r, int d = 5) {
        if (v->is_const()) {
            i64 k = wrap_to(v->ty, v->imm);
            if (k < r.lo || k > r.hi) never = true;
            return;
        }
        if (!number(v)) return;
        Between c = get(v, 2), n = meet(c, r);
        if (n.none()) {
            never = true;
            return;
        }
        if (n == now[v]) return;
        narrow(v, n);
        if (!d) return;
        const Ty t = v->ty;
        // x is, modulo 2^32 or 2^64, one of the numbers from lo to hi.
        auto back = [&](const Inst* x, Big lo, Big hi, bool safe) {
            if (x->ty != t) return;
            Between w = whole(t);
            if (in(lo, hi, t)) learn(x, {i64(lo), i64(hi)}, d - 1);
            else if (safe && lo <= w.hi && hi >= w.lo) learn(x, {lo < w.lo ? w.lo : i64(lo), hi > w.hi ? w.hi : i64(hi)}, d - 1);
        };
        switch (v->op) {
            case Op::Copy: learn(v->ops[0], n, d - 1); break;
            case Op::SExt:
                if (v->ops[0]->ty == Ty::I32) learn(v->ops[0], meet(n, whole(Ty::I32)), d - 1);
                break;
            case Op::ZExt:
                if (v->ops[0]->ty != Ty::I32) break;
                if (n.hi <= INT32_MAX) learn(v->ops[0], n, d - 1);
                else if (n.lo > INT32_MAX) learn(v->ops[0], {n.lo - (i64{1} << 32), n.hi - (i64{1} << 32)}, d - 1);
                break;
            case Op::Trunc:
                if (t == Ty::I32 && v->ops[0]->ty == Ty::I64 && whole(Ty::I32).has(get(v->ops[0], 2))) learn(v->ops[0], n, d - 1);
                break;
            case Op::Add: {
                Between x = get(v->ops[0], 2), y = get(v->ops[1], 2);
                back(v->ops[0], Big(n.lo) - y.hi, Big(n.hi) - y.lo, is_exact(v));
                back(v->ops[1], Big(n.lo) - x.hi, Big(n.hi) - x.lo, is_exact(v));
                break;
            }
            case Op::Sub: {
                Between x = get(v->ops[0], 2), y = get(v->ops[1], 2);
                back(v->ops[0], Big(n.lo) + y.lo, Big(n.hi) + y.hi, is_exact(v));
                back(v->ops[1], Big(x.lo) - n.hi, Big(x.hi) - n.lo, is_exact(v));
                break;
            }
            case Op::Neg:
                if (n.lo > INT64_MIN) back(v->ops[0], -Big(n.hi), -Big(n.lo), v->nsw);
                break;
            case Op::Shl:
            case Op::Mul: {
                const Inst* k = v->ops[1];
                if (!k->is_const() || v->ops[0]->ty != t) break;
                i64 by = v->op == Op::Mul ? wrap_to(t, k->imm) : k->imm >= 0 && k->imm < 32 ? i64{1} << k->imm : 0;
                Between x = get(v->ops[0], 2);
                if (by <= 0 || (!in(Big(x.lo) * by, Big(x.hi) * by, t) && !is_exact(v))) break;
                learn(v->ops[0], {n.lo / by + (n.lo % by > 0), n.hi / by - (n.hi % by < 0)}, d - 1);
                break;
            }
            case Op::Sar: {
                const Inst* k = v->ops[1];
                if (!k->is_const() || k->imm < 0 || k->imm >= (t == Ty::I32 ? 32 : 64)) break;
                Big lo = Big(n.lo) << k->imm, hi = ((Big(n.hi) + 1) << k->imm) - 1;
                Between w = whole(t);
                learn(v->ops[0], {lo < w.lo ? w.lo : i64(lo), hi > w.hi ? w.hi : i64(hi)}, d - 1);
                break;
            }
            case Op::Select:
                // Which side was it?
                for (int k = 1; k <= 2; ++k)
                    if (number(v->ops[k]) && meet(get(v->ops[k], 1), n).none()) {
                        assume(v->ops[0], k == 2, d - 1);
                        learn(v->ops[3 - k], n, d - 1);
                        break;
                    }
                break;
            default:
                if (is_boolean(v) && n.one() && is_compare(v->op)) assume(v, n.lo != 0, d - 1);
                break;
        }
    }

    // A branch on c went one way.
    void assume(const Inst* c, bool truth, int d = 6) {
        if (c->is_const()) {
            if ((c->imm != 0) != truth) never = true;
            return;
        }
        if (!d || never) return;
        switch (c->op) {
            case Op::And:
                if (truth) assume(c->ops[0], true, d - 1), assume(c->ops[1], true, d - 1);
                break;
            case Op::Or:
                if (!truth) assume(c->ops[0], false, d - 1), assume(c->ops[1], false, d - 1);
                break;
            case Op::Xor:
                if (c->ops[1]->is_const(1) && is_boolean(c->ops[0])) assume(c->ops[0], !truth, d - 1);
                break;
            case Op::ZExt:
            case Op::Copy: assume(c->ops[0], truth, d - 1); break;
            case Op::Ovf:
                if (!truth && !(c->imm & ovf_unsigned)) no_overflow(c);
                return;
            default: break;
        }
        if (is_int_compare(c->op) && c->ops.size() == 2) return compared(truth ? c->op : inverted_compare(c->op), c->ops[0], c->ops[1], d);
        if (!number(c)) return;
        Between r = get(c, 2);
        if (!truth) learn(c, {0, 0}, d - 1);
        else if (r.lo == 0) learn(c, {1, r.hi}, d - 1);
        else if (r.hi == 0) learn(c, {r.lo, -1}, d - 1);
    }
    void no_overflow(const Inst* c) {
        const Inst *x = c->ops[0], *y = c->ops[1];
        const Op op = ovf_arith(c->imm);
        if (!number(x) || x->ty != y->ty) return;
        exact.push_back({x, y, op});
        const Between w = whole(x->ty);
        auto cut = [&](const Inst* v, Big lo, Big hi) {
            if (lo <= w.hi && hi >= w.lo) learn(v, {lo < w.lo ? w.lo : i64(lo), hi > w.hi ? w.hi : i64(hi)}, 3);
        };
        for (int k = 0; k < 2; ++k) {
            Between a = get(k ? x : y);
            const Inst* v = k ? y : x;
            if (op == Op::Add) cut(v, Big(w.lo) - a.hi, Big(w.hi) - a.lo);
            else if (op == Op::Mul && a.lo > 0) cut(v, w.lo / a.lo, w.hi / a.lo);
            else if (op == Op::Sub && !k) cut(v, Big(w.lo) + a.lo, Big(w.hi) + a.hi);
            else if (op == Op::Sub) cut(v, Big(a.lo) - w.hi, Big(a.hi) - w.lo);
        }
    }
    void compared(Op op, const Inst* a, const Inst* b, int d) {
        if (!number(a) || a->ty != b->ty) return;
        if (op == Op::Ne || op == Op::Eq) {
            // Tests of a truth value, and of the bits of a mask.
            if (b->is_const(0) && is_boolean(a)) return assume(a, op == Op::Ne, d - 1);
            Between x = get(a), y = get(b);
            if (op == Op::Eq) {
                learn(a, y, d - 1), learn(b, x, d - 1);
                return;
            }
            for (int k = 0; k < 2; ++k, std::swap(x, y), std::swap(a, b)) {
                if (!y.one()) continue;
                if (x.one() && x.lo == y.lo) never = true;
                else if (x.lo == y.lo) learn(a, {x.lo + 1, x.hi}, d - 1);
                else if (x.hi == y.lo) learn(a, {x.lo, x.hi - 1}, d - 1);
            }
            return;
        }
        if (op == Op::Sgt || op == Op::Sge || op == Op::Ugt || op == Op::Uge) std::swap(a, b), op = mirrored_compare(op);
        // a is below b, or not above it.
        const i64 less = op == Op::Slt || op == Op::Ult;
        Between x = get(a), y = get(b);
        const Between w = whole(a->ty);
        if (op == Op::Ult || op == Op::Ule) {
            // The numbers below zero are the largest.
            if (y.lo < 0) {
                if (x.lo < 0) {
                    if (y.hi < 0 && x.hi < 0) below(a, x, b, y, less, w, d);
                    return;
                }
                // a is not negative, b can be both: nothing to learn unless b cannot be negative.
                return;
            }
            if (y.hi - less < 0) {
                never = true;
                return;
            }
            learn(a, {0, y.hi - less}, d - 1);
            x = get(a);
            if (x.lo >= 0 && x.lo + less > y.lo) learn(b, {x.lo + less, y.hi}, d - 1);
            return;
        }
        below(a, x, b, y, less, w, d);
    }
    void below(const Inst* a, Between x, const Inst* b, Between y, i64 less, Between w, int d) {
        if ((less && y.hi == w.lo) || (less && x.lo == w.hi)) {
            never = true;
            return;
        }
        if (y.hi - less < x.hi) learn(a, {w.lo, y.hi - less}, d - 1);
        if (x.lo + less > y.lo) learn(b, {x.lo + less, w.hi}, d - 1);
    }

    // The distance of an access from the start of an object that is known: the parts that are not constant, and a constant.
    bool distance(const Inst* a, const Inst* root, SmallVec<const Inst*, 4>& parts, i64& off) const {
        const Inst* work[8] = {a};
        bool found = false;
        for (usize n = 1; n;) {
            const Inst* v = work[--n];
            if (v->op == Op::Add && v->ty == Ty::I64 && n + 2 <= 8) {
                work[n++] = v->ops[1], work[n++] = v->ops[0];
            } else if (!found && (v == root || (v->op == root->op && v->imm == root->imm && root->op != Op::Alloca))) {
                found = true;
            } else if (v->is_const()) {
                if (__builtin_add_overflow(off, v->imm, &off)) return false;
            } else {
                if (parts.size() == 4) return false;
                parts.push_back(v);
            }
        }
        return found;
    }
    // What every caller, or every return of the function that is called, gives
    const Given* given_of(const Inst* v) const {
        const Function* g = v->op == Op::Arg ? &f : v->op == Op::Call ? v->callee : nullptr;
        if (!g || !g->given || (v->op == Op::Arg && usize(v->imm) >= g->params.size())) return nullptr;
        return &g->given[v->op == Op::Arg ? usize(v->imm) : g->params.size()];
    }
    Room room_of(const Inst* v, int d = 4) {
        if (is_object(v)) return {{0, object_size(&m, v) - 1}, true};
        if (v->is_const(0)) return {whole(Ty::I64), true, true};
        Room own;
        if (const Room* r = alive.find(v)) own = *r;
        else if (const Given* g = given_of(v); g && g->lasts) own = {g->room, true, true};
        if (own.unless_null) own.unless_null = get(v).lo <= 0;
        if (!d || own.lasts) return own;
        if (v->op == Op::Select) {
            const Room a = room_of(v->ops[1], d - 1), b = room_of(v->ops[2], d - 1);
            return {meet(a.bytes, b.bytes), a.lasts && b.lasts, a.unless_null || b.unless_null};
        }
        const Inst* p = pointer_operand(v);
        if (!p) return own;
        const Room from = room_of(p, d - 1);
        if (from.bytes.none() || from.unless_null) return own;
        Between by = get(v->ops[v->ops[0] == p]);
        if (v->op == Op::Sub) by = by.lo == INT64_MIN ? whole(Ty::I64) : Between{-by.hi, -by.lo};
        const Big lo = Big(from.bytes.lo) - by.lo, hi = Big(from.bytes.hi) - by.hi;
        if (lo > hi || !in(lo, hi, Ty::I64)) return own;
        return {from.lasts ? Between{i64(lo), i64(hi)} : join(own.bytes, {i64(lo), i64(hi)}), from.lasts, false};
    }
    // Check i did not stop the program.
    void learn_room(const Inst* i) {
        if (check_var_size(i) || check_mode(i) != CheckMode::Full) return;
        const auto [from, off] = pointer_offset(i->ops[0]);
        const Between here = {off, off + check_size(i) - 1};
        const Room* r = alive.find(from);
        alive.learn(from, {r ? join(r->bytes, here) : here});
    }

    // An access to an object that is known: whether it passes for certain. If it does not, what it says about the numbers it is made of.
    bool access(const Inst* i) {
        if (i->op != Op::Check || check_var_size(i) || check_mode(i) == CheckMode::Range) return false;
        const Inst* root = base_offset(i->ops[1], false).base;
        const i64 size = object_size(&m, root), n = check_size(i);
        const Between here = {0, n - 1};
        if (last())
            if (const Room r = room_of(i->ops[0]); !r.unless_null && r.bytes.has(here)) return true;
        Between room = {0, size - 1};
        if (size < 0) {
            if (!last()) return false;
            const Room r = room_of(root);
            if (r.unless_null) return false;
            room = r.bytes;
        }
        if (room.none() || Big(room.hi) - room.lo < n - 1) return false;
        SmallVec<const Inst*, 4> parts;
        i64 off = 0;
        if (!distance(i->ops[0], root, parts, off) || parts.empty()) return false;
        Big lo = off, hi = off;
        for (const Inst* p : parts) {
            Between r = get(p, 4);
            lo += r.lo, hi += r.hi;
        }
        if (lo >= room.lo && hi + n - 1 <= room.hi) return true;
        if (size < 0) return false;
        for (const Inst* p : parts) {
            Between r = get(p, 4);
            Big low = Big(0) - (hi - r.hi), high = Big(size - n) - (lo - r.lo);
            if (in(low, high, Ty::I64)) learn(p, {i64(low), i64(high)});
        }
        return false;
    }

    // ---- what this function tells the others ----
    static Between cut(Between v, u32 width, bool sign) {  // to so many bytes
        const Between t = width == 8 ? whole(Ty::I64) : type_range(width == 4 ? Ty::I32 : width == 2 ? Ty::I16 : Ty::I8, sign);
        return t.has(v) ? v : t;
    }
    Given about(const Inst* v) {
        Given g;
        if (!number(v)) return g.number = {0, 0}, g;
        g.number = get(v, 4);
        if (v->ty != Ty::I64) return g;
        const Room r = room_of(v);
        if (r.bytes.none()) return g;
        g.room = r.bytes, g.lasts = r.lasts;
        const Between n = meet(g.number, {r.unless_null ? 0 : 1, INT64_MAX});
        if (!n.none()) g.number = n;
        return g;
    }
    void say(const Inst* i) {
        auto to = [&](const Function* g, usize k) { return u32(g->given - m.known.data() + isize(k)); };
        if (i->op == Op::Call && i->callee && i->callee->given) {
            const Function* g = i->callee;
            const usize n = g->params.size();
            if (any_of(i->ops, [&](const Inst* o) { return waits[o] != 0; })) return;
            for (usize k = 0; k < n; ++k) {
                const Inst* o = k < i->ops.size() && i->ops[k]->ty == g->params[k] ? i->ops[k] : nullptr;
                tell->push_back({to(g, k), o ? about(o) : Given{whole(Ty::I64), nothing}});
            }
            tell->push_back({to(g, n), {}});
        } else if (i->op == Op::Ret && f.given && !i->ops.empty() && !waits[i->ops[0]]) {
            Given g = about(i->ops[0]);
            const Op from = base_offset(i->ops[0]).base->op;
            if (from != Op::GlobalAddr && from != Op::StrAddr && from != Op::Call) g.room = nothing, g.lasts = false;  // it may be a variable of this function
            tell->push_back({to(&f, f.params.size()), g});
        } else if (Place p; i->op == Op::Store && placed(i->ops[0], p)) {
            const Held* h = held(m, p, i->mem);
            if (!h || waits[i->ops[1]]) return;
            const Between v = number(i->ops[1]) ? get(i->ops[1], 4) : whole(Ty::I64);
            for (bool sign : {true, false}) tell->push_back({h->at + !sign, {cut(v, h->width, sign), nothing}});
        }
    }

    void fold(Inst* i) {
        if (never) return;
        if (i->op == Op::Ovf && !(i->imm & ovf_unsigned)) {
            Big lo, hi;
            const Op op = ovf_arith(i->imm);
            if (!number(i->ops[0]) || i->ops[0]->ty != i->ops[1]->ty) return;
            arithmetic(op, get(i->ops[0]), get(i->ops[1]), lo, hi);
            bool known = in(lo, hi, i->ops[0]->ty);
            for (usize k = exact.size(), n = 0; !known && k-- > 0 && n < 24; ++n)
                known = exact[k].op == op && exact[k].x == i->ops[0] && exact[k].y == i->ops[1];
            if (known) become_const(i, 0), changed = true;
            return;
        }
        if ((i->op == Op::Add || i->op == Op::Sub || i->op == Op::Mul) && i->ty == Ty::I32 && !i->nsw && i->ops[0]->ty == i->ty && i->ops[1]->ty == i->ty) {
            Big lo, hi;
            arithmetic(i->op, get(i->ops[0]), get(i->ops[1]), lo, hi);
            if (in(lo, hi, i->ty)) i->nsw = true, touch(i);
            return;
        }
        if (is_div(i->op) && number(i) && i->ops[1]->is_const()) {
            const i64 c = i->ops[1]->imm;
            Between x = get(i->ops[0]);
            if (c > 0 && x.lo >= 0 && (i->op == Op::SDiv || i->op == Op::SRem)) i->set_op(i->op == Op::SDiv ? Op::UDiv : Op::URem), changed = true;
            if (c > 0 && c < (i64{1} << 30) && x.lo >= 0 && x.hi < 2 * c) quotients.push_back({i, x.hi < c});
            return;
        }
        if (!is_int_compare(i->op) || i->ops.size() != 2 || !number(i->ops[0]) || i->ops[0]->ty != i->ops[1]->ty) return;
        int v = decide(i->op, get(i->ops[0]), get(i->ops[1]), i->ops[0]->ty);
        if (v >= 0) become_const(i, v), changed = true;
    }
    static int decide(Op op, Between a, Between b, Ty t) {
        Big x[2] = {a.lo, a.hi}, y[2] = {b.lo, b.hi};
        if (op >= Op::Ult) {
            const Big k = Big(1) << (t == Ty::I32 ? 32 : 64);
            for (Big* v : {x, y}) {
                if (v[0] >= 0) continue;
                if (v[1] >= 0) v[0] = 0, v[1] = k - 1;
                else v[0] += k, v[1] += k;
            }
        }
        switch (op) {
            case Op::Eq: return x[1] < y[0] || x[0] > y[1] ? 0 : x[0] == x[1] && y[0] == y[1] ? 1 : -1;
            case Op::Ne: return x[1] < y[0] || x[0] > y[1] ? 1 : x[0] == x[1] && y[0] == y[1] ? 0 : -1;
            case Op::Slt: case Op::Ult: return x[1] < y[0] ? 1 : x[0] >= y[1] ? 0 : -1;
            case Op::Sle: case Op::Ule: return x[1] <= y[0] ? 1 : x[0] > y[1] ? 0 : -1;
            case Op::Sgt: case Op::Ugt: return x[0] > y[1] ? 1 : x[1] <= y[0] ? 0 : -1;
            default: return x[0] >= y[1] ? 1 : x[1] < y[0] ? 0 : -1;
        }
    }

    // A counter that starts in r and is changed by a constant in each turn never gets to the other end of its type.
    Between begin(const Inst* p, Between r) const {
        const Block* b = p->block;
        const Between w = whole(p->ty);
        i64 up = 0, down = 0;
        for (usize k = 0; k < p->ops.size(); ++k) {
            const Inst* v = p->ops[k];
            if (b->preds[k]->rpo < b->rpo || v == p) continue;
            if ((v->op != Op::Add && v->op != Op::Sub) || v->ops[0] != p || !v->ops[1]->is_const()) return r;
            i64 s = wrap_to(p->ty, v->ops[1]->imm);
            if (s <= -(i64{1} << 30) || s >= i64{1} << 30) return r;
            if (v->op == Op::Sub) s = -s;
            up = max(up, s), down = min(down, s);
        }
        if (up && r.hi <= w.hi - up) r.hi = w.hi - up;
        if (down && r.lo >= w.lo - down) r.lo = w.lo - down;
        return r;
    }
    Between grow(Head& h, Between old, Between r) const {
        const Between w = whole(h.phi->ty);
        ++h.grown;
        const bool far = everything || h.sums || h.grown > 2;
        if (r.lo < old.lo) {
            auto it = std::upper_bound(stops.begin(), stops.end(), r.lo);
            old.lo = far || it == stops.begin() || it[-1] < w.lo ? w.lo : it[-1];
        }
        if (r.hi > old.hi) {
            auto it = std::lower_bound(stops.begin(), stops.end(), r.hi);
            old.hi = far || it == stops.end() || *it > w.hi ? w.hi : *it;
        }
        return old;
    }
    Between entering(const Inst* p) const {
        Between r = nothing;
        for (usize k = 0; k < p->ops.size(); ++k) r = join(r, edges[slot[p] + k]);
        return r;
    }
    static bool is_head(const Block* b) {
        return any_of(b->preds, [&](const Block* p) { return p->rpo >= b->rpo; });
    }
    Between of_phi(Inst* p, bool head) {
        Between r = entering(p), old = now[p];
        const Between w = whole(p->ty);
        if (!head) return r.none() ? w : r;
        if (first) return r.none() ? w : begin(p, r);
        if (growing) {
            if (old.has(r)) return old;
            for (Head& h : heads)
                if (h.phi == p) return grow(h, old, r);
            return w;
        }
        Between s = meet(old, r);
        return s.none() ? old : s;
    }

    bool is_waiting(const Inst* i) const {
        if (i->op == Op::Call) return given_of(i) && given_of(i)->number.none();
        if (i->op == Op::Phi) return entering(i).none();
        if (i->op == Op::Select) return waits[i->ops[0]] || (waits[i->ops[1]] && waits[i->ops[2]]);
        return any_of(i->ops, [&](const Inst* o) { return waits[o] != 0; });
    }
    void visit(Block* b) {
        if (b != f.blocks[0] && b->preds.size() == 1) along(b->preds[0], b);
        never |= b != f.blocks[0] && b->preds.size() > 1 && !reached[b];
        const bool head = is_head(b);
        for (Inst* i : b->insts) {
            if (i->op == Op::Check) {
                const bool passes = access(i);
                if (passes && folding && !never && !is_given(i)) {
                    changed = true;
                    if (object_size(&m, base_offset(i->ops[1], false).base) >= 0) i->dead = dropped = true;
                    else set_imm(i, check_imm(CheckMode::Full, check_size(i), check_given, check_site(i)));  // other passes want to know it
                }
                if (last() && !passes) learn_room(i);
                continue;
            }
            if (last()) {
                if (tell && !never) say(i);
                alive.at(b, i);
                if (const Given* g = given_of(i); g && !g->lasts && !g->room.none()) alive.learn(i, {g->room, false, true});
            }
            if (number(i)) {
                now[i] = i->op == Op::Phi ? of_phi(i, head) : eval(i, 3);
                if (folding && i->op != Op::Phi) fold(i);
            }
            if (tell && number(i))
                if (const u8 w = is_waiting(i); w != waits[i]) waits[i] = w, woke = true;
        }
        for (usize k = 0; k < b->succs.size(); ++k) {
            Block* s = b->succs[k];
            const bool phis = !s->insts.empty() && s->insts[0]->op == Op::Phi;
            if (!phis && s->preds.size() == 1) continue;
            const usize mark = undo.size(), marked = exact.size();
            const bool was = never;
            along(b, s);
            if (!never && !reached[s]) reached[s] = 1, woke |= s->rpo <= b->rpo;
            if (!phis) {
                back_to(mark), exact.resize(marked), never = was;
                continue;
            }
            for (usize q = 0; q < s->preds.size(); ++q) {
                if (s->preds[q] != b) continue;
                for (Inst* p : s->phis())
                    if (number(p)) edges[slot[p] + q] = never || (tell && waits[p->ops[q]]) ? nothing : get(p->ops[q], 4);
            }
            back_to(mark), exact.resize(marked), never = was;
        }
    }
    void along(const Block* from, const Block* to) {
        const Inst* t = from->terminator();
        if (!t || t->op != Op::CondBr || from->succs.size() != 2 || from->succs[0] == from->succs[1]) return;
        assume(t->ops[0], from->succs[0] == to);
    }

    void walk() {
        struct At {
            Block* b;
            usize kid, undo, exact;
            bool never;
            WhileAlive<Room>::Mark alive;
        };
        Vec<At> path;
        auto enter = [&](Block* b) {
            path.push_back({b, 0, undo.size(), exact.size(), never, last() ? alive.enter(b) : WhileAlive<Room>::Mark{}});
            visit(b);
        };
        never = woke = false;
        enter(f.blocks[0]);
        while (!path.empty()) {
            At& at = path.back();
            if (Block* c = at.b->next_dom_child(at.kid)) {
                enter(c);
                continue;
            }
            back_to(at.undo), exact.resize(at.exact), never = at.never;
            if (last()) alive.leave(at.alive);
            path.pop_back();
        }
    }

    bool settled() const {
        return !woke && std::ranges::all_of(heads, [&](const Head& h) { return now[h.phi].has(entering(h.phi)); });
    }
    bool last() const { return !growing; }

    void prepare() {
        for (i64 k : {i64{0}, i64{-1}, i64{1}, i64{INT32_MIN}, i64{INT32_MAX}}) stops.push_back(k);
        for (Block* b : f.blocks) {
            const bool head = is_head(b);
            for (Inst* i : b->insts) {
                if (i->op == Op::Phi && number(i)) {
                    slot[i] = u32(edges.size());
                    edges.resize(edges.size() + i->ops.size(), nothing);
                    if (!head) continue;
                    bool sums = false;
                    for (usize k = 0; k < i->ops.size(); ++k)
                        if (b->preds[k]->rpo >= b->rpo) {
                            Op op = i->ops[k]->op;
                            sums |= op == Op::Add || op == Op::Sub || op == Op::Mul || op == Op::Shl;
                        }
                    heads.push_back({i, 0, sums});
                } else if (is_int_compare(i->op) && i->ops[1]->is_const() && stops.size() < 300) {
                    i64 k = wrap_to(i->ops[1]->ty, i->ops[1]->imm);
                    if (k > INT64_MIN && k < INT64_MAX) stops.push_back(k - 1), stops.push_back(k), stops.push_back(k + 1);
                } else if (i->op == Op::And && i->ops[1]->is_const() && stops.size() < 300) {
                    stops.push_back(wrap_to(i->ty, i->ops[1]->imm));
                }
            }
        }
        std::ranges::sort(stops);
        stops.erase(std::unique(stops.begin(), stops.end()), stops.end());
    }

    void run() {
        prepare();
        if (any_of(f.blocks, is_head)) {  // without a loop, one walk sees everything
            walk();
            first = false;
            for (int k = 0; !settled(); ++k) {
                everything = k >= more_walks;
                if (k >= 2 * more_walks)
                    for (const Head& h : heads) now[h.phi] = whole(h.phi->ty);
                walk();
            }
        }
        growing = false, folding = !tell;
        walk();
        if (dropped)
            for (Block* b : f.blocks) b->erase_if([](const Inst* i) { return i->op == Op::Check && i->dead; });
        for (auto [i, below] : quotients) fold_small_quotient(f, i, below), changed = true;
    }
};

// What every call of a function passes, what it returns, and which numbers a global variable has, in the whole program: starts with
// nothing, looks at what each function that can run does with what is known so far, and adds that, until nothing is new.
struct Everywhere {
    using Said = Numbers::Said;
    // How a function uses a global variable
    struct Use {
        i64 global;
        u64 stride;
        i64 off;
        u32 width;
    };
    struct Part {
        Function* f;
        u32 at = 0;             // its first one in Module::known
        bool open = false;      // something else calls it, too
        bool runs = false, again = true;
        Vec<Use> uses;
        Vec<i64> lost;          // global variables that it does something else with
        Vec<u32> needs;         // which of Module::known it looks at
        Vec<Said> said;
    };
    Module& m;
    const Outside& outside;
    Vec<Part> parts;
    UnorderedMap<const Function*, u32> part_of;
    Vec<u32> owner;             // of each of Module::known: the function, or none
    Vec<u8> grown;
    static constexpr u32 none = ~0u;

    static bool library(const Function* f) { return f->c_runtime && !f->user_body; }
    static Given either(const Given& a, const Given& b) {
        if (a.number.none() || b.number.none()) return a.number.none() ? b : a;
        const Between room = meet(a.room, b.room);
        return {join(a.number, b.number), room.none() ? nothing : room, a.lasts && b.lasts && !room.none()};
    }

    // Loads and stores of a global variable, and every other use of its address
    static void find_uses(Part& p) {
        Function& f = *p.f;
        InstMap<i64> from(f, -1);
        auto names = [&](const Inst* v) { return v->op == Op::GlobalAddr && v->imm >= 0 ? v->imm : from[v]; };
        for (const Block* b : f.blocks)
            for (const Inst* i : b->insts)
                for (usize k = 0; k < i->ops.size(); ++k) {
                    const i64 g = names(i->ops[k]);
                    if (g < 0) continue;
                    if (i->op == Op::Add && from[i] < 0) {
                        from[i] = g;
                        continue;
                    }
                    if (is_check(i) || is_int_compare(i->op) || (i->op == Op::MemCopy && k == 1)) continue;
                    if (i->op == Op::Call && k == 0 && i->callee && i->callee->is_runtime && i->callee->name == "memset" && i->ops[1]->is_const(0)) continue;
                    const bool number = i->mem == Ty::I8 || i->mem == Ty::I16 || i->mem == Ty::I32 || i->mem == Ty::I64;
                    if (i->op == Op::Load && !number) continue;
                    Numbers::Place at;
                    if (k == 0 && number && (i->op == Op::Load || i->op == Op::Store) && Numbers::placed(i->ops[0], at)) p.uses.push_back({g, at.stride, at.off, ty_size(i->mem)});
                    else p.lost.push_back(g);
                }
    }
    // Which places of the global variables hold numbers that all come from stores that are known, and what they begin with
    void find_held(Vec<Given>& begin) {
        Vec<Use> uses;
        Vec<u8> lost(m.globals.size(), 0);
        for (Part& p : parts) {
            uses.insert(uses.end(), p.uses.begin(), p.uses.end());
            for (i64 g : p.lost) lost[usize(g)] = 1;
        }
        for (const Global& g : m.globals)
            for (const Global::Reloc& r : g.relocs)
                if (r.global_index >= 0) lost[usize(r.global_index)] = 1;
        for (i64 g : outside.globals) lost[usize(g)] = 1;
        if (m.asm_fixes)
            for (const auto& [f, fixes] : *m.asm_fixes)
                for (const AsmFix& x : fixes) if (x.global >= 0) lost[usize(x.global)] = 1;
        std::ranges::sort(uses, [](const Use& a, const Use& b) { return a.global < b.global; });
        for (usize k = 0, end; k < uses.size(); k = end) {
            const i64 g = uses[k].global;
            u64 stride = 0;
            for (end = k; end < uses.size() && uses[end].global == g; ++end) stride = std::gcd(stride, uses[end].stride);
            const Global& v = m.globals[usize(g)];
            if (lost[usize(g)] || v.tls || v.library || v.lazy_guard || v.where != Global::Here || v.code || v.readonly || !v.size || stride > v.size || v.name.starts_with("__ftl") || set_at_start(v.name) || (usize(g) < m.written_globals.size() && !m.written_globals[usize(g)])) continue;
            Vec<Pair<u32, u32>> cells;
            bool good = true;
            for (usize q = k; q < end && good; ++q) {
                Numbers::Place at{nullptr, uses[q].off, uses[q].stride};
                const Pair<u32, u32> c = {Numbers::first_of(at, stride), uses[q].width};
                good = (stride || at.off >= 0) && c.first + c.second <= (stride ? stride : v.size);
                if (!contains(cells, c)) cells.push_back(c);
                good = good && cells.size() <= 64;
            }
            std::ranges::sort(cells, [](const auto& a, const auto& b) { return a.first < b.first; });
            for (usize q = 1; q < cells.size(); ++q) good = good && cells[q - 1].first + cells[q - 1].second <= cells[q].first;
            if (!good) continue;
            for (auto [first, width] : cells) {
                Between is[2] = {v.data.size() < v.size || v.zero ? Between{0, 0} : nothing, v.data.size() < v.size || v.zero ? Between{0, 0} : nothing};
                for (const Global::Reloc& r : v.relocs) good = good && (stride ? r.offset % stride : r.offset) + 8 <= first;
                if (!v.zero)
                    for (u64 at = first; at + width <= v.data.size(); at += stride) {
                        u64 x = 0;
                        for (u32 q = 0; q < width; ++q) x |= u64{v.data[at + q]} << (8 * q);
                        const i64 s = width < 8 ? i64(x << (64 - 8 * width)) >> (64 - 8 * width) : i64(x);
                        is[0] = join(is[0], {s, s}), is[1] = join(is[1], {i64(x), i64(x)});
                        if (!stride) break;
                    }
                if (!good) break;
                m.held.push_back({g, u32(stride), first, width, u32(begin.size())});
                begin.push_back({is[0], nothing}), begin.push_back({is[1], nothing});
            }
        }
    }

    void find_parts(const Vec<i32>& same_as) {
        const usize n = m.funcs.size();
        for (usize k = 0; k < n; ++k) {
            Function* f = m.funcs[k];
            f->given = nullptr;
            if (f->blocks.empty() || library(f) || same_as[k] >= 0) continue;
            part_of.emplace(f, u32(parts.size()));
            parts.push_back({f});
        }
        for (usize k = 0; k < n; ++k)
            if (same_as[k] >= 0)
                if (auto it = part_of.find(m.funcs[usize(same_as[k])]); it != part_of.end()) part_of.emplace(m.funcs[k], it->second);
        auto open = [&](const Function* f) {
            if (auto it = part_of.find(f); f && it != part_of.end()) parts[it->second].open = true;
        };
        open(m.main), open(m.unit_init);
        for (const Global& g : m.globals) open(g.code);
        for (const auto& [f, name] : m.host_exports) open(f);
        if (m.asm_fixes)
            for (const auto& [f, fixes] : *m.asm_fixes)
                for (const AsmFix& x : fixes) open(x.fn);
        for (Function* f : m.funcs) {
            for (const Function* g : f->fnptr_table) open(g);
            if (f->shared || f->address_used || f->naked_asm || (f->is_runtime && !f->tmpl_inst && f->dispatch_arg < 0 && f->name.starts_with("__ftl_"))) open(f);
        }
        for (const Function* f : outside.called) open(f);
    }

    bool run(const Vec<i32>& same_as) {
        find_parts(same_as);
        if (parts.empty()) return false;
        Vec<u32> all(parts.size());
        for (u32 k = 0; k < all.size(); ++k) all[k] = k;
        auto each = [&](const Vec<u32>& of, auto&& fn) {
            u64 work = 0;
            for (u32 k : of) work += u64(parts[k].f->next_id);
            parallel_for(of, work * work_ns, [&](u32 k) { fn(parts[k]); });
        };
        each(all, [](Part& p) { compute_rpo(*p.f), compute_dominators(*p.f), find_uses(p); });
        const Given anything = {{INT64_MIN, INT64_MAX}, nothing};
        Vec<Given> begin;
        for (u32 k = 0; k < parts.size(); ++k) {
            Part& p = parts[k];
            p.at = u32(begin.size());
            begin.resize(begin.size() + p.f->params.size(), p.open ? anything : Given{});
            begin.push_back({});
            owner.resize(begin.size(), k);
            p.runs = p.open;
        }
        m.held.clear();
        find_held(begin);
        owner.resize(begin.size(), none), grown.assign(begin.size(), 0);
        m.known = begin;
        for (auto [f, k] : part_of) const_cast<Function*>(f)->given = &m.known[parts[k].at];
        each(all, [&](Part& p) {
            for (u32 k = 0; k < p.f->params.size(); ++k) p.needs.push_back(p.at + k);
            for (const Inst* i : insts_of(*p.f)) {
                if (i->op == Op::Call && Numbers::number(i) && i->callee && i->callee->given) p.needs.push_back(u32(i->callee->given - m.known.data()) + u32(i->callee->params.size()));
                if (Numbers::Place at; i->op == Op::Load && Numbers::placed(i->ops[0], at))
                    if (const Held* h = Numbers::held(m, at, i->mem)) p.needs.push_back(h->at), p.needs.push_back(h->at + 1);
            }
            std::ranges::sort(p.needs), p.needs.erase(std::unique(p.needs.begin(), p.needs.end()), p.needs.end());
        });
        Vec<u32> begins(begin.size() + 1, 0), readers;  // who looks at what
        for (const Part& p : parts) for (u32 k : p.needs) ++begins[k + 1];
        for (usize k = 1; k < begins.size(); ++k) begins[k] += begins[k - 1];
        readers.resize(begins.back());
        Vec<u32> fill(begins.begin(), begins.end() - 1), seen(begin.size(), 0);
        for (u32 q = 0; q < parts.size(); ++q) for (u32 k : parts[q].needs) readers[fill[k]++] = q;
        auto look = [&](const Vec<u32>& of) {
            each(of, [&](Part& p) {
                p.said.clear(), p.again = false;
                Numbers n(m, *p.f);
                n.tell = &p.said, n.waits = InstMap<u8>(*p.f, 0);
                n.run();
            });
        };
        auto fixed = [&](const Said& s) {  // what else may call it can pass anything
            const u32 q = owner[s.of];
            return s.is.number.none() || (q != none && parts[q].open && s.of < parts[q].at + parts[q].f->params.size());
        };
        bool jumped = false;
        for (u32 round = 1;; ++round) {
            Vec<u32> of;  // the large ones last, when the others have said what they can
            for (u32 most : {4000u, none})
                if (of.empty()) for (u32 k : all) if (parts[k].runs && parts[k].again && u32(parts[k].f->next_id) <= most) of.push_back(k);
            if (of.empty()) break;
            look(of);
            for (u32 q : of)
                for (const Said& s : parts[q].said) {
                    if (const u32 o = owner[s.of]; o != none && !parts[o].runs) parts[o].runs = parts[o].again = true;
                    if (fixed(s)) continue;
                    Given& was = m.known[s.of];
                    Given is = either(was, s.is);
                    if (is == was) continue;
                    if (seen[s.of] != round) seen[s.of] = round, ++grown[s.of];
                    if (grown[s.of] > 3) {
                        if (is.number.lo < was.number.lo) is.number.lo = INT64_MIN;
                        if (is.number.hi > was.number.hi) is.number.hi = INT64_MAX;
                        if (!(is.room == was.room)) is.room = nothing, is.lasts = false;
                        jumped = true;
                    }
                    was = is;
                    for (u32 k = begins[s.of]; k < begins[s.of + 1]; ++k) parts[readers[k]].again = true;
                }
        }
        if (jumped) {  // what went to the end of its type goes back to what the program does
            Vec<u32> of;
            for (u32 k : all) if (parts[k].runs) of.push_back(k);
            look(of);
            for (const Part& p : parts) for (const Said& s : p.said) if (!fixed(s)) begin[s.of] = either(begin[s.of], s.is);
            std::ranges::copy(begin, m.known.begin());
        }
        for (Part& p : parts) if (!p.runs) p.f->given = nullptr;
        return true;
    }
};

}

template <class F> static void each_argument(Function& f, F&& say) {
    if (!f.given) return;
    Block* b = f.blocks[0];
    usize k = b->insts.size() - 1;
    while (k > 0 && b->insts[k - 1]->op != Op::Arg) --k;
    for (Inst* i : Vec<Inst*>(f.blocks[0]->insts.begin(), f.blocks[0]->insts.end()))
        if (i->op == Op::Arg && usize(i->imm) < f.params.size()) say(b, k, i, f.given[i->imm]);
}

// With FTLC_VERIFY_KNOWN the program finds out by itself whether all of that is true, and nothing makes use of it. The report names
// the function and, instead of a line, the parameter. The result comes after the last one, and 100 stands for a variable.
static void verify_known(Module& m) {
    const i64 there = i64(m.globals.size());
    m.globals.push_back({.name = "__ftl_known", .size = 16});
    for (Function* f : m.funcs) {
        auto test = [&](Block* b, usize at, Inst* v, const Given& g, u32 what) {
            if (g.number.none()) return at;
            const usize before = b->insts.size();
            m.strings.push_back("r" + f->name + ":" + std::to_string(what) + ":1"), m.string_used.push_back(true);
            const i64 site = check_imm(CheckMode::Full, 1, 0, u32(m.strings.size()));
            IRBuilder in = IRBuilder(*f).at_index(b, at);
            Inst *good = in.make(Op::GlobalAddr, Ty::I64), *bad = in.constant(Ty::I64, 8);
            good->imm = there;
            auto look = [&](Inst* a) { in.make(Op::Check, Ty::None, {a, a})->imm = site; };
            auto number = [&](i64 n) { return in.constant(v->ty, v->ty == Ty::I32 ? std::clamp<i64>(n, INT32_MIN, INT32_MAX) : n); };
            look(in.make(Op::Select, Ty::I64, {in.make(Op::Sge, Ty::I32, {v, number(g.number.lo)}), good, bad}));
            look(in.make(Op::Select, Ty::I64, {in.make(Op::Sle, Ty::I32, {v, number(g.number.hi)}), good, bad}));
            if (v->ty == Ty::I64 && !g.room.none() && g.room.hi < INT64_MAX && g.room.lo > INT64_MIN)
                for (i64 k : {g.room.lo, g.room.hi})
                    look(in.make(Op::Select, Ty::I64, {in.make(Op::Eq, Ty::I32, {v, number(0)}), good, in.make(Op::Add, Ty::I64, {v, in.constant(Ty::I64, k)})}));
            return at + b->insts.size() - before;
        };
        each_argument(*f, [&](Block* b, usize at, Inst* i, const Given& g) { if (Numbers::number(i)) test(b, at, i, g, u32(i->imm)); });
        for (Block* b : f->blocks)
            for (usize k = 0; k < b->insts.size(); ++k) {
                Inst* i = b->insts[k];
                if (!Numbers::number(i)) continue;
                const usize next = k + 1;
                usize at = next;
                if (i->op == Op::Call && i->callee && i->callee->given) at = test(b, next, i, i->callee->given[i->callee->params.size()], u32(i->callee->params.size()));
                else if (Numbers::Place p; i->op == Op::Load && Numbers::placed(i->ops[0], p))
                    if (const Held* h = Numbers::held(m, p, i->mem)) at = test(b, next, i, m.known[h->at + (i->mem != i->ty && !i->mem_signed)], 100);
                k = at - 1;
            }
    }
    for (Function* f : m.funcs) f->given = nullptr;
    m.held.clear(), m.known.clear();
}

// What the code calls and touches that Everywhere does not look at: the library, and what became a part of it, such as the handler of a signal
Outside find_outside(const Module& m) {
    Outside o;
    for (const Function* f : m.funcs) {
        if (!Everywhere::library(f)) continue;
        for (const Inst* i : insts_of(*f))
            if (i->op == Op::Call && i->callee) o.called.push_back(i->callee);
            else if (i->op == Op::GlobalAddr && i->imm >= 0) o.globals.push_back(i->imm);
    }
    return o;
}
void know_everywhere(Module& m, const Outside& outside, const Vec<i32>& same_as) {
    if (Everywhere(m, outside).run(same_as) && std::getenv("FTLC_VERIFY_KNOWN")) verify_known(m);
}

// What every caller, or a function that is called, has shown of a pointer, as a check that is known to pass: for all passes that look for those
bool write_given(Function& f) {
    bool any = false;
    auto write = [&](Block* b, usize at, Inst* v, const Given& g) {
        if (g.room.none() || g.number.lo <= 0) return;
        const i64 lo = max<i64>(g.room.lo, -(i64{1} << 30)), size = min<i64>(g.room.hi - lo + 1, check_max_size);
        IRBuilder in = IRBuilder(f).at_index(b, at);
        Inst* c = in.make(Op::Check, Ty::None, {lo ? in.make(Op::Add, Ty::I64, {v, in.constant(Ty::I64, lo)}) : v, v});
        c->imm = check_imm(CheckMode::Full, u32(size), check_given), any = true;
    };
    for (Block* b : f.blocks)
        for (usize k = b->insts.size(); k-- > 0;)
            if (Inst* i = b->insts[k]; i->op == Op::Call && i->ty == Ty::I64 && i->callee && i->callee->given) write(b, k + 1, i, i->callee->given[i->callee->params.size()]);
    each_argument(f, [&](Block* b, usize at, Inst* i, const Given& g) { if (i->ty == Ty::I64) write(b, at, i, g); });
    return any;
}

// Whether a signed number is divided that may be known not to be negative: `n % 8` is `n & 7` then. Not one that comes from
// memory or from a caller and that no test looks at. Or whether a test looks at something like `1000 / n`
static bool divides_known(const Function& f) {
    Vec<u8> tested;
    for (const Inst* i : insts_of(f)) {
        if ((i->op != Op::SDiv && i->op != Op::SRem) || i->ops[0]->is_const() == i->ops[1]->is_const() || (i->ops[1]->is_const() && i->ops[1]->imm <= 1)) continue;
        if (tested.empty()) {
            tested.resize(usize(f.next_id), 0);
            for (const Inst* c : insts_of(f))
                if (is_int_compare(c->op)) tested[c->ops[0]->id] = tested[c->ops[1]->id] = 1;
        }
        const Inst* work[16] = {i->ops[0]};
        bool may = !i->ops[0]->is_const() || tested[i->id];
        for (usize at = 0, n = 1; at < n && may; ++at) {
            const Inst* x = work[at];
            if (x->is_const() || tested[x->id]) continue;
            if (x->op == Op::Load || x->op == Op::Arg || x->op == Op::Call) may = x->mem == Ty::I8 || x->mem == Ty::I16;
            else if (x->op == Op::Sub && !x->ops[1]->is_const()) may = false;
            else if (x->op == Op::Add || x->op == Op::Sub || x->op == Op::Mul || x->op == Op::SExt)
                for (const Inst* o : x->ops)
                    if (n < 16) work[n++] = o;
        }
        if (may) return true;
    }
    return false;
}

// Works out the ranges, and folds what they decide. Only functions with tests that can stop the program are worth it, and
// those that divide signed numbers
bool fold_known_ranges(const Module& m, Function& f) {
    bool worth = false;
    if (checked)
        for (const Block* b : f.blocks) {
            const Inst* t = b->terminator();
            worth |= t && t->op == Op::CondBr && b->succs.size() == 2 && (stops_program(b->succs[0]) || stops_program(b->succs[1]));
            for (const Inst* i : b->insts) worth |= i->op == Op::Check && (!m.known.empty() || object_size(&m, base_offset(i->ops[1], false).base) >= 0);
            if (worth) break;
        }
    if (!worth && !divides_known(f)) return false;
    compute_rpo(f);
    compute_dominators(f);
    Numbers n(m, f);
    n.run();
    return n.changed;
}

}
