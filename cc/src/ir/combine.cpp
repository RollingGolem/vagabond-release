// MIT License, see LICENSE

#include "ir/builder.h"
#include "ir/passes.h"
#include "ir/util.h"

// The same values with fewer operations. It runs at the end, when the passes that look for shapes are through:
//  - what only moves, clears, sets or turns bits of one value: `(n & 0xff00) >> 8 | (n & 0xff) << 8`, `x - x % 8`, `x & 4 ? 8 : 0`,
//    `(x >> 3 & 7) == 5`, and masks for bits that nobody reads
//  - logic of two or three values: `(x & ~y) | (~x & y)`
//  - sums with more than one constant: `x + 8 + y + 1`
namespace Ftl::IR {
namespace {

// A bit is 0, 1, a bit of some value (its number), or the opposite of one (its number + 64)
constexpr u8 bit_0 = 128, bit_1 = 129, bit_mixed = 255;
constexpr u8 turned(u8 a) { return a >= bit_0 ? a ^ 1 : a ^ 64; }
constexpr u8 bit_and(u8 a, u8 b) {
    if (a == bit_0 || b == bit_0) return bit_0;
    if (a == bit_1 || a == b) return b;
    return b == bit_1 ? a : a == turned(b) ? bit_0 : bit_mixed;
}
constexpr u8 bit_or(u8 a, u8 b) {
    const u8 r = bit_and(turned(a), turned(b));
    return r == bit_mixed ? r : turned(r);
}
constexpr u8 bit_xor(u8 a, u8 b) {
    if (a >= bit_0) return a == bit_0 ? b : turned(b);
    if (b >= bit_0) return b == bit_0 ? a : turned(a);
    return a == b ? bit_0 : a == turned(b) ? bit_1 : bit_mixed;
}
struct Bits {
    u8 b[64];
    u8& operator[](int j) { return b[j]; }
    u8 operator[](int j) const { return b[j]; }
    // Eight at a time
    u64 eight(int k) const {
        u64 v;
        std::memcpy(&v, b + 8 * k, 8);
        return v;
    }
    void eight(int k, u64 v) { std::memcpy(b + 8 * k, &v, 8); }
    void fill(int from, int to, u8 v) { std::memset(b + from, v, usize(to - from)); }
};
constexpr u64 eight_0 = bit_0 * 0x0101010101010101u;
constexpr u64 turned_eight(u64 a) { return a ^ ((~a & eight_0) >> 1 | (a & eight_0) >> 7); }
// All ones in the bytes for which k has a bit
constexpr u64 spread(u64 k) { return ((((k & 0xff) * 0x0101010101010101u & 0x8040201008040201u) + 0x7f7f7f7f7f7f7f7fu) >> 7 & 0x0101010101010101u) * 255; }
// a + b + carry. No for a carry that depends on two bits
bool add_bits(const Bits& a, const Bits& b, u8 carry, int w, Bits& r) {
    for (int j = 0; j < w; ++j) {
        const u8 p = a[j], q = b[j];
        u8 s = bit_xor(p, q);
        if (s != bit_mixed) s = bit_xor(s, carry);
        else if ((s = bit_xor(p, carry)) != bit_mixed) s = bit_xor(s, q);
        else if ((s = bit_xor(q, carry)) != bit_mixed) s = bit_xor(s, p);
        if (s == bit_mixed) return false;
        r[j] = s;
        // two of three
        if (p == q) carry = p;
        else if (p == carry || q == carry || p == turned(q)) continue;
        else if (carry == turned(p)) carry = q;
        else if (carry == turned(q)) carry = p;
        else if (carry >= bit_0) carry = carry == bit_0 ? bit_and(p, q) : bit_or(p, q);
        else if (p >= bit_0) carry = p == bit_0 ? bit_and(q, carry) : bit_or(q, carry);
        else if (q >= bit_0) carry = q == bit_0 ? bit_and(p, carry) : bit_or(p, carry);
        else carry = bit_mixed;
        if (carry == bit_mixed) return j == w - 1;
    }
    return true;
}
struct BitStep {
    Op op;
    int by = 0;
};
void step_bits(const BitStep& s, const Bits& in, Bits& out, int w) {
    auto copy = [&](int from, int to, int n) { std::memcpy(out.b + to, in.b + from, usize(n)); };
    switch (s.op) {
        case Op::Shl: copy(0, s.by, w - s.by), out.fill(0, s.by, bit_0); break;
        case Op::Shr: copy(s.by, 0, w - s.by), out.fill(w - s.by, w, bit_0); break;
        case Op::Sar: copy(s.by, 0, w - s.by), out.fill(w - s.by, w, in[w - 1]); break;
        case Op::Rotl: copy(0, s.by, w - s.by), copy(w - s.by, 0, s.by); break;
        case Op::Bswap:
            for (int k = 0; k < w / 8; ++k) out.eight(k, in.eight(w / 8 - 1 - k));
            break;
        case Op::SExt8: copy(0, 0, 8), out.fill(8, w, in[7]); break;
        case Op::SExt16: copy(0, 0, 16), out.fill(16, w, in[15]); break;
        case Op::ZExt8: copy(0, 0, 8), out.fill(8, w, bit_0); break;
        case Op::ZExt16: copy(0, 0, 16), out.fill(16, w, bit_0); break;
        default: copy(0, 0, w); break;
    }
}
constexpr u64 low_ones(int n) { return n >= 64 ? ~u64{0} : (u64{1} << n) - 1; }

constexpr u64 logic_steps[256] = {
#include "ir/logic.inc"
};

// What the walk does with an operation
constexpr u8 improves = 1; // looks for something shorter
constexpr u8 follows = 2;  // wants to know which of its bits are read
constexpr u8 parts = 4;    // it reads only some bits of its operands, or decides something by them
constexpr u8 moves = 8, logic = 16, sums = 32;
struct Kinds {
    u8 of[256];
    constexpr Kinds() : of{} {
        auto add = [this](u8 kind, InitList<Op> ops) { for (Op op : ops) of[int(op)] |= kind; };
        using enum Op;
        add(improves | follows, {And, Or, Xor, Not, Neg, Add, Sub, SExt, SExt8, SExt16, ZExt8, ZExt16, Select, Shl, Shr, Sar, Rotl, Eq, Ne});
        add(improves, {Ult, Ule, Ugt, Uge, Slt, Sle, Sgt, Sge});
        add(follows, {Copy, Phi, Trunc, ZExt, Mul, Bswap});
        add(parts, {And, Or, Xor, Not, Neg, Add, Sub, SExt, SExt8, SExt16, ZExt8, ZExt16, Select, Shl, Shr, Sar, Rotl, Copy, Phi, Trunc, ZExt, Mul, Store, CondBr});
        add(moves, {And, Or, Xor, Not, Neg, Add, Sub, SExt, SExt8, SExt16, ZExt8, ZExt16, Select, Shl, Shr, Sar, Rotl, Eq, Ne, Trunc, ZExt, Bswap, Slt, Sge});
        add(logic, {And, Or, Xor, Not});
        add(sums, {Add, Sub, Neg, Not, Shl, Mul, Trunc});
    }
};
constexpr Kinds kinds;
constexpr u8 kind_of(const Inst* v) { return kinds.of[int(v->op)]; }

// `& mask`, then `^ turn` or `| set`, after up to two steps
struct BitPlan {
    BitStep step[2];
    int steps = 0, cost = 0;
    bool sign = false, masks = false; // sign: x is made wider with its sign first
    u64 mask = 0, turn = 0, set = 0;
};

class Combiner {
public:
    Combiner(Function& fn, bool and_nots) : f(fn), rep(fn), about(usize(fn.next_id) + usize(fn.next_id) / 16 + 8), and_not(and_nots) {
        for (const Inst* i : insts_of(f))
            for (const Inst* o : i->ops) ++first[o->id].uses;
    }
    bool run() {
        if (f.blocks.size() > 1) compute_rpo(f), compute_dominators(f), compute_loop_depth(f);
        for (usize bi = f.blocks.size(); bi-- > 0;) {
            Block* b = f.blocks[bi];
            for (usize k = b->insts.size(); k-- > 0;) {
                Inst* i = b->insts[k];
                if (i->dead) continue;
                if (kind_of(i) & improves && word(i)) {
                    const u64 need = read_of(i);
                    if (Inst* v = better(b, k, i, need)) {
                        replace(i, v, need);
                        continue;
                    }
                }
                note_reads(i);
            }
        }
        if (!changed) return false;
        rep.apply(f, true);
        if (narrowed)
            for (Inst* i : insts_of(f)) { // bits that nobody reads may be others now, such as those that a shift pushes out
                auto partly = [&](const Inst* v) { return read_of(v) != full(v->ty); };
                if (i->nsw && (partly(i) || any_of(i->ops, partly))) i->nsw = false, touch(i);
            }
        return true;
    }

private:
    struct About { // starts with zeros
        u32 uses, seen : 30; // seen: how many of the uses the walk from the end has passed
        u32 asked : 1;       // something is decided by it, so that a comparison should stay one
        u32 mixed : 1;       // it is made of two values
        u64 read;            // the bits that the uses read
        const Inst* user;
    };
    Function& f;
    Replacer rep;
    Vec<About> about;
    About* first = about.data();
    usize room = about.size();
    bool and_not, changed = false, narrowed = false;

    static bool word(const Inst* v) { return v->ty == Ty::I32 || v->ty == Ty::I64; }
    static int width(Ty t) { return t == Ty::I64 ? 64 : 32; }
    static u64 full(Ty t) { return t == Ty::I64 ? ~u64{0} : t == Ty::I32 ? 0xffffffffu : 0; }
    About& of(const Inst* v) {
        if (usize(v->id) >= room) [[unlikely]] about.resize(usize(f.next_id) * 2), first = about.data(), room = about.size();
        return first[v->id];
    }
    Inst* arg(const Inst* v, usize k) { return rep.resolve(v->ops[k]); }
    bool only_here(const Inst* v) { return of(v).uses == 1; }
    // Whether the operation can be done again in block b instead: nobody else needs it, and it does not leave a loop's outside
    bool taken_in(const Inst* v, const Block* b) { return only_here(v) && (v->block == b || v->block->loop_depth >= b->loop_depth); }

    u64 read_of(const Inst* i) {
        const About& a = of(i);
        return a.seen == a.uses ? a.read : full(i->ty);
    }
    // Which bits of operand j the instruction reads, when `d` are the ones of its own that somebody reads
    static u64 reads(const Inst* u, usize j, u64 d) {
        const u64 all = full(u->ops[j]->ty);
        if (!word(u) && u->op != Op::Store) return all; // vectors are shifted by the whole number
        switch (u->op) {
            case Op::And: return (j == 0 && u->ops[1]->is_const() ? d & u64(u->ops[1]->imm) : d) & all;
            case Op::Or: case Op::Xor: case Op::Not: case Op::Copy: case Op::Phi: case Op::Trunc: case Op::ZExt: return d & all;
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Neg: return low_ones(d ? 64 - std::countl_zero(d) : 0) & all;
            case Op::ZExt8: return d & 0xff;
            case Op::ZExt16: return d & 0xffff;
            case Op::SExt8: return (d & 0xff) | (d >> 8 ? 0x80 : 0);
            case Op::SExt16: return (d & 0xffff) | (d >> 16 ? 0x8000 : 0);
            case Op::SExt: return (d & all) | (d >> 32 ? 0x80000000u : 0);
            case Op::Select: return j == 0 ? all : d & all;
            case Op::Shl: case Op::Shr: case Op::Sar: case Op::Rotl: {
                const int w = width(u->ty);
                // For `x & ((1 << n) - 1)` the back end wants to know whether n is masked
                if (j) return u->op == Op::Shl && u->ops[0]->is_const() ? all : u64(w - 1);
                if (!u->ops[1]->is_const() || u->op == Op::Rotl) return all;
                const int by = int(u->ops[1]->imm & (w - 1));
                if (u->op == Op::Shl) return (d >> by) & all;
                return ((d << by) & all) | (u->op == Op::Sar && by && d >> (w - by) ? u64{1} << (w - 1) : 0);
            }
            case Op::Store:
                return j == 1 && (u->mem == Ty::I8 || u->mem == Ty::I16 || u->mem == Ty::I32) ? all & low_ones(8 * int(ty_size(u->mem))) : all;
            default: return all;
        }
    }
    [[gnu::always_inline]] void note_reads(const Inst* i) {
        if (kind_of(i) & parts || ((i->op == Op::Eq || i->op == Op::Ne) && of(i).asked)) return note_parts(i);
        for (Inst* o : i->ops)
            if (const Inst* v = rep.resolve(o); kind_of(v) & follows) {
                About& a = of(v);
                ++a.seen, a.read = full(v->ty), a.user = i;
            }
    }
    void note_parts(const Inst* i) {
        const u64 d = word(i) ? read_of(i) : 0;
        const bool asks = i->op == Op::CondBr || i->op == Op::Phi || (of(i).asked && (kind_of(i) & logic || i->op == Op::Eq || i->op == Op::Ne) && i->op != Op::Not);
        for (usize j = 0; j < i->ops.size(); ++j) {
            const Inst* v = arg(i, j);
            if (!(kind_of(v) & follows)) continue;
            About& o = of(v);
            ++o.seen, o.read |= reads(i, j, d), o.user = i;
            o.asked |= asks || (i->op == Op::Select && !j);
        }
    }
    Inst* make(IRBuilder& ib, Op op, Ty ty, InitList<Inst*> ops) {
        Inst* v = ib.make(op, ty, ops);
        for (Inst* o : ops) ++of(o).uses;
        return v;
    }
    Inst* number(IRBuilder& ib, Ty ty, u64 v) { return ib.constant(ty, i64(v)); }
    Inst* number(IRBuilder&& ib, Ty ty, u64 v) { return number(ib, ty, v); }
    // `i` has lost its last use
    void release(Inst* i) {
        for (usize j = 0; j < i->ops.size(); ++j) {
            Inst* o = arg(i, j);
            About& a = of(o);
            if (--a.uses == 0 && o != i && !o->dead && !a.seen && is_pure(o->op)) release(o), kill(o);
        }
    }
    void replace(Inst* i, Inst* v, u64 need) {
        const About was = of(i);
        About& now = of(v);
        now.uses += was.uses, now.seen += was.seen, now.read |= was.read, now.asked |= was.asked, now.user = was.user;
        narrowed |= need != full(i->ty);
        rep.set(i, v);
        release(i);
        kill(i);
        changed = true;
    }

    Inst* better(Block* b, usize& k, Inst* i, u64 need) {
        switch (i->op) {
            case Op::Eq: case Op::Ne:
                if (Inst* v = i->ops[1]->is_const() ? compared(b, k, i) : nullptr) return v;
                if (of(i).asked || of(i).seen != of(i).uses) return nullptr;
                break;
            case Op::Ult: case Op::Ule: case Op::Ugt: case Op::Uge:
                if (Inst* v = carried(b, k, i)) return v;
                return without_one(b, k, i, false);
            case Op::Slt: case Op::Sle: case Op::Sgt: case Op::Sge: return without_one(b, k, i, true);
            case Op::And: case Op::Or: case Op::Xor:
                if (is_question(arg(i, 0)) || is_question(arg(i, 1)))
                    if (Inst* v = merged_tests(b, k, i)) return v;
                break;
            case Op::Select:
                if (i->ty == Ty::I64 && !(need >> 32))
                    if (Inst* v = lower_half(b, k, i)) return v;
                break;
            case Op::Shr:
                if (i->ops[1]->is_const(32) && i->ty == Ty::I64)
                    if (Inst* v = carried(b, k, i)) return v;
                [[fallthrough]];
            case Op::Shl: case Op::Sar: case Op::Rotl:
                if (!i->ops[1]->is_const()) return nullptr;
                // an index: the addition or the address does it
                if (i->op == Op::Shl && i->ops[1]->imm <= 3 && only_here(i) && of(i).user && of(i).user->op == Op::Add) return nullptr;
                break;
            default: break;
        }
        const bool sum = i->op == Op::Add || i->op == Op::Sub;
        if (need != full(i->ty) && !i->ops.back()->is_const() && (sum || i->op == Op::Or || i->op == Op::Xor)) {
            const u64 looked = sum ? low_ones(64 - std::countl_zero(need | 1)) : need; // a carry comes from below
            for (const usize j : {1, 0})
                if (!(looked & ~known_zero_bits(arg(i, j))) && (j || i->op != Op::Sub)) return arg(i, 1 - j);
        }
        u8 inner = 0; // what can be taken in
        for (usize j = 0; j < i->ops.size(); ++j)
            if (const Inst* o = arg(i, j); kind_of(o) & ~inner & (moves | logic | sums) && taken_in(o, b)) inner |= kind_of(o);
        if (inner & moves || i->op == Op::Select || is_question(i)) {
            if (Inst* v = moved_bits(b, k, i, need)) return v;
        }
        if (need != full(i->ty) || i->op == Op::ZExt8 || i->op == Op::ZExt16)
            if (Inst* v = unread(b, k, i, need)) return v;
        if (inner & logic && (sum || kind_of(i) & logic))
            if (Inst* v = shorter_logic(b, k, i, need)) return v;
        if (inner & logic && i->op == Op::Add)
            if (Inst* v = rounded_up(b, k, i)) return v;
        if (!sum && i->op != Op::Neg && i->op != Op::Not) return nullptr;
        return inner & sums || i->ops[0]->is_const() || wide_number(i->ty, i->ops.back()->is_const() ? u64(i->ops.back()->imm) : 0) ? shorter_sum(b, k, i, need) : nullptr;
    }

    static bool moves_bits(const Inst* v) {
        switch (v->op) {
            case Op::And: case Op::Or: case Op::Xor: case Op::Not: case Op::Neg: case Op::Add: case Op::Sub: case Op::Bswap: case Op::Select:
            case Op::SExt8: case Op::SExt16: case Op::ZExt8: case Op::ZExt16: case Op::ZExt: return true;
            case Op::SExt: return v->ty == Ty::I64;
            case Op::Trunc: return v->ty == Ty::I32;
            case Op::Shl: case Op::Shr: case Op::Sar: case Op::Rotl: return v->ops[1]->is_const();
            case Op::Eq: case Op::Ne: return v->ops[1]->is_const();
            case Op::Slt: case Op::Sge: return v->ops[1]->is_const(0);
            default: return false;
        }
    }
    static bool wide_number(Ty t, u64 v) { return t == Ty::I64 && !fits_i32(i64(v)); }
    static bool is_question(const Inst* v) { return is_compare(v->op); }
    // Instructions, roughly. asked: a jump or a choice reads the flags of a comparison
    int cost_of(const Inst* v, bool asked) {
        switch (v->op) {
            case Op::ZExt: case Op::Trunc: return 0;
            case Op::Bswap: return v->ty == Ty::I64 ? 2 : 1;
            case Op::Eq: case Op::Ne: case Op::Slt: case Op::Sge: {
                const bool test = v->ops[1]->is_const(0) && arg(v, 0)->op == Op::And && only_here(arg(v, 0));
                return (asked ? 1 : 3) - test;
            }
            case Op::Select: {
                const Inst* c = arg(v, 0);
                return 1 + v->ops[1]->is_const() + v->ops[2]->is_const() + !(is_question(c) || (c->op == Op::And && only_here(c)));
            }
            case Op::And: case Op::Or: case Op::Xor: case Op::Add: case Op::Sub:
                for (const Inst* o : v->ops) if (o->is_const() && wide_number(v->ty, u64(o->imm))) return v->op == Op::And && o->imm == 0xffffffff ? 1 : 2;
                return 1;
            default: return 1;
        }
    }
    u32 arrived = 0; // how often `source` has come to a value that stays
    // The one value that `v` is made of, or itself where there are two. Nothing for a number. `cost`: what its operations take
    Inst* source(Inst* v, const Block* b, bool top, bool asked, int depth, int& cost) {
        if (v->is_const()) return nullptr;
        if (!word(v) || !(kind_of(v) & moves) || of(v).mixed || depth > 8 || (!top && !taken_in(v, b)) || !moves_bits(v)) return ++arrived, v;
        Inst* x = nullptr;
        int c = cost_of(v, asked);
        for (usize j = 0; j < v->ops.size(); ++j) {
            Inst* s = source(arg(v, j), b, false, v->op == Op::Select && !j, depth + 1, c);
            if (s && x && s != x) return of(v).mixed = true, v;
            if (s) x = s;
        }
        if (!x || !word(x)) return v;
        cost += c;
        return x;
    }
    // What is known about the bits of a value that stays
    const Inst* last_own = nullptr;
    Bits last_bits;
    const Bits& own_bits(const Inst* x) {
        if (x != last_own) own_bits(x, last_bits), last_own = x;
        return last_bits;
    }
    static void own_bits(const Inst* x, Bits& r) {
        const u64 most = known_umax(x), zero = known_zero_bits(x);
        const int w = width(x->ty), top = most ? 64 - std::countl_zero(most) : 0;
        const bool extended = x->mem_signed && (x->op == Op::Load || x->op == Op::Arg || x->op == Op::Call);
        for (int k = 0; k < w / 8; ++k) {
            const u64 none = spread(zero >> 8 * k);
            r.eight(k, ((0x0706050403020100u + 0x0808080808080808u * u64(k)) & ~none) | (eight_0 & none));
        }
        if (extended)
            if (const int sign = 8 * int(ty_size(x->mem)) - 1; sign < w) r.fill(sign, w, r[sign]);
        if (top < w) r.fill(top, w, bit_0);
    }
    u8 given[4]; // bits that are one here
    int givens = 0;
    bool bits_of(Inst* v, const Inst* x, Bits& r) {
        const int w = width(v->ty);
        if (v == x) {
            r = own_bits(x);
            for (int n = 0; n < givens; ++n)
                for (int j = 0; j < w; ++j) r[j] = r[j] == given[n] ? bit_1 : r[j] == turned(given[n]) ? bit_0 : r[j];
            return true;
        }
        if (v->is_const()) {
            for (int k = 0; k < w / 8; ++k) r.eight(k, eight_0 | (spread(u64(v->imm) >> 8 * k) & 0x0101010101010101u));
            return true;
        }
        Bits a, b;
        if (!bits_of(arg(v, 0), x, a)) return false;
        const int from = width(v->ops[0]->ty);
        switch (v->op) {
            case Op::And: case Op::Or: case Op::Xor:
                if (v->ops[1]->is_const()) {
                    for (int k = 0; k < w / 8; ++k) {
                        const u64 p = a.eight(k), one = spread(u64(v->ops[1]->imm) >> 8 * k);
                        r.eight(k, v->op == Op::And ? (p & one) | (eight_0 & ~one) : v->op == Op::Or ? (p & ~one) | (bit_1 * 0x0101010101010101u & one) : (p & ~one) | (turned_eight(p) & one));
                    }
                    return true;
                }
                if (!bits_of(arg(v, 1), x, b)) return false;
                for (int j = 0; j < w; ++j) {
                    r[j] = v->op == Op::And ? bit_and(a[j], b[j]) : v->op == Op::Or ? bit_or(a[j], b[j]) : bit_xor(a[j], b[j]);
                    if (r[j] == bit_mixed) return false;
                }
                return true;
            case Op::Not:
                for (int k = 0; k < w / 8; ++k) r.eight(k, turned_eight(a.eight(k)));
                return true;
            case Op::Add: return bits_of(arg(v, 1), x, b) && add_bits(a, b, bit_0, w, r);
            case Op::Sub:
                if (!bits_of(arg(v, 1), x, b)) return false;
                for (int k = 0; k < w / 8; ++k) b.eight(k, turned_eight(b.eight(k)));
                return add_bits(a, b, bit_1, w, r);
            case Op::Neg:
                for (int k = 0; k < w / 8; ++k) b.eight(k, turned_eight(a.eight(k))), a.eight(k, eight_0);
                return add_bits(a, b, bit_1, w, r);
            case Op::Shl: case Op::Shr: case Op::Sar: case Op::Rotl:
                step_bits({v->op, int(v->ops[1]->imm & (w - 1))}, a, r, w);
                return true;
            case Op::Bswap: case Op::SExt8: case Op::SExt16: case Op::ZExt8: case Op::ZExt16:
                if (from != w) return false;
                step_bits({v->op}, a, r, w);
                return true;
            case Op::Trunc: case Op::ZExt: case Op::SExt:
                std::memcpy(r.b, a.b, usize(min(from, w)));
                if (from < w) r.fill(from, w, v->op == Op::SExt ? a[from - 1] : bit_0);
                return true;
            case Op::Eq: case Op::Ne: {
                u8 same = bit_1;
                for (int j = 0; j < from && same != bit_mixed; ++j) same = bit_and(same, u64(v->ops[1]->imm) >> j & 1 ? a[j] : turned(a[j]));
                if (same == bit_mixed) return false;
                r.fill(1, w, bit_0);
                r[0] = v->op == Op::Eq ? same : turned(same);
                return true;
            }
            case Op::Slt: case Op::Sge:
                r.fill(1, w, bit_0);
                r[0] = v->op == Op::Slt ? a[from - 1] : turned(a[from - 1]);
                return true;
            case Op::Select: {
                u8 c = bit_0;
                for (int j = 0; j < from && c != bit_mixed; ++j) c = bit_or(c, a[j]);
                if (c == bit_mixed || givens == 4) return false;
                given[givens++] = c; // each side knows how the question was answered
                bool ok = bits_of(arg(v, 1), x, a);
                given[givens - 1] = turned(c);
                ok = ok && bits_of(arg(v, 2), x, b);
                --givens;
                if (!ok) return false;
                for (int j = 0; j < w; ++j) {
                    const u8 p = a[j], q = b[j];
                    if (p == q) {
                        r[j] = p;
                        continue;
                    }
                    const u8 yes = bit_and(c, p), no = bit_and(turned(c), q);
                    if (yes == bit_mixed || no == bit_mixed || (r[j] = bit_or(yes, no)) == bit_mixed) return false;
                }
                return true;
            }
            default: return false;
        }
    }
    // A mask that has `keep` and not `clear`, as short as possible
    static u64 mask_for(u64 clear, u64 keep, int w) {
        u64 best = keep;
        int least = 99;
        for (const u64 m : {u64{0xff}, u64{0xffff}, u64{0xffffffff}, ~clear & low_ones(w), keep, low_ones(64 - std::countl_zero(keep | 1))}) {
            if ((m & clear) || (m & keep) != keep) continue;
            const i64 v = w == 32 ? i64(i32(m)) : i64(m);
            const int c = m == 0xff || m == 0xffff ? 0 : v >= -128 && v < 128 ? 1 : m == 0xffffffff && w == 64 ? 1 : fits_i32(v) ? 2 : 3;
            if (c < least) least = c, best = m;
        }
        return best;
    }
    static void complete(BitPlan p, const Bits& have, const Bits& want, u64 need, int w, BitPlan& best) {
        u64 keep = 0, clear = 0, set = 0, turn = 0, fill = 0;
        for (u64 m = need; m; m &= m - 1) {
            const int j = std::countr_zero(m);
            const u64 bit = u64{1} << j;
            const u8 h = have[j], t = want[j];
            if (h == t) keep |= h < bit_0 ? bit : 0;
            else if (p.cost + 1 >= best.cost) return;
            else if (h == bit_0 && t == bit_1) fill |= bit;
            else if (h >= bit_0) return;
            else if (t == turned(h)) turn |= bit;
            else if (t == bit_0) clear |= bit;
            else if (t == bit_1) set |= bit;
            else return;
        }
        const Ty ty = w == 64 ? Ty::I64 : Ty::I32;
        if (turn) clear |= set;
        if (clear) {
            p.masks = true, p.mask = mask_for(clear, keep | turn, w);
            p.cost += 1 + (wide_number(ty, p.mask) && p.mask != 0xffffffff);
        }
        if (turn) {
            p.turn = turn | set | fill;
            if (p.turn == need) p.turn = low_ones(w);
            p.cost += 1 + wide_number(ty, p.turn);
        } else if (set | fill) {
            p.set = set | fill;
            p.cost += 1 + wide_number(ty, p.set);
        }
        if (p.cost < best.cost) best = p;
    }
    static void plan(const Bits& own, const Bits& want, u64 need, int w, bool sign, BitPlan& best) {
        auto consider = [&](InitList<BitStep> steps) {
            BitPlan p;
            p.sign = sign, p.cost = sign;
            for (const BitStep& s : steps) p.step[p.steps++] = s, p.cost += s.op == Op::Bswap && w == 64 ? 2 : 1;
            if (p.cost >= best.cost) return;
            Bits have[3];
            have[0] = own;
            for (int j = 0; j < p.steps; ++j) step_bits(p.step[j], have[j], have[j + 1], w);
            complete(p, have[p.steps], want, need, w, best);
        };
        consider({});
        int lo = -1, hi = -1;
        for (u64 m = need; m; m &= m - 1)
            if (const int j = std::countr_zero(m); want[j] < bit_0) lo = lo < 0 ? j : lo, hi = j;
        const int d = (want[lo] & 63) - lo, top = want[hi] & 63;
        if (d > 0) consider({{Op::Shr, d}}), consider({{Op::Sar, d}});
        if (d < 0) consider({{Op::Shl, -d}});
        if (d) consider({{Op::Rotl, -d & (w - 1)}});
        else consider({{Op::SExt8}}), consider({{Op::SExt16}});
        if (const int up = w - 1 - top; up > 0 && up + d > 0 && up + d < w) consider({{Op::Shl, up}, {Op::Sar, up + d}});
        const int e = ((want[lo] & 63) ^ (w - 8)) - lo;
        if (!e) consider({{Op::Bswap}});
        else consider({{Op::Bswap}, {e > 0 ? Op::Shr : Op::Shl, e > 0 ? e : -e}}), consider({{Op::Bswap}, {Op::Rotl, -e & (w - 1)}});
    }
    // One operation on values that stay as they are. It can go if nobody reads what it changes
    Inst* unread(Block* b, usize& k, Inst* i, u64 need) {
        Inst* x = arg(i, 0);
        const bool with_number = i->ops.size() == 2 && i->ops[1]->is_const();
        const u64 c = with_number ? u64(i->ops[1]->imm) : 0;
        u64 left = need; // the bits that somebody reads and that it changes
        switch (i->op) {
            case Op::And: case Op::Or: case Op::Xor: left &= i->op == Op::And ? ~c : c; break;
            case Op::Add: case Op::Sub: left &= ~low_ones(std::countr_zero(c)); break;
            case Op::ZExt8: case Op::SExt8: left &= ~u64{0xff}; break;
            case Op::ZExt16: case Op::SExt16: left &= ~u64{0xffff}; break;
            case Op::Shl:
                if (!with_number || need & ~low_ones(int(c & (width(i->ty) - 1)))) return nullptr;
                return number(IRBuilder(f).at(b, k), i->ty, 0);
            default: return nullptr;
        }
        if ((!with_number && i->ops.size() == 2) || x->ty != i->ty) return nullptr;
        if (left && (i->op == Op::And || i->op == Op::ZExt8 || i->op == Op::ZExt16)) {
            left &= ~known_zero_bits(x);
            if (left) left &= low_ones(64 - std::countl_zero(known_umax(x) | 1));
        }
        if (i->op == Op::And && left && !(need & c)) return number(IRBuilder(f).at(b, k), i->ty, 0);
        return left ? nullptr : x;
    }
    Inst* moved_bits(Block* b, usize& k, Inst* i, u64 need) {
        BitPlan best;
        arrived = 0;
        Inst* x = source(i, b, true, false, 0, best.cost);
        if (!x || x == i || (best.cost < 2 && need == full(i->ty))) return nullptr;
        Bits want, inner;
        if (!bits_of(i, x, want)) return nullptr;
        for (int level = 0;; ++level) {
            if (Inst* v = moved_from(b, k, i, x, want, need, best)) return v;
            // The same from further back, if nothing else needs x: two halves swapped, then the bytes in them
            if (level == 4 || arrived != of(x).uses || !(kind_of(x) & moves) || !(x->block == b || x->block->loop_depth >= b->loop_depth)) return nullptr;
            arrived = 0;
            Inst* y = source(x, b, true, false, 0, best.cost);
            if (!y || y == x || !bits_of(x, y, inner)) return nullptr;
            for (int j = 0; j < width(i->ty); ++j)
                if (want[j] < bit_0) want[j] = want[j] < 64 ? inner[want[j]] : turned(inner[want[j] & 63]);
            x = y;
        }
    }
    Inst* moved_from(Block* b, usize& k, Inst* i, Inst* x, const Bits& want, u64 need, BitPlan& best) {
        u64 from = 0, ones = 0; // the bits of x that count, and what is always 1
        need &= full(i->ty);
        for (u64 m = need; m; m &= m - 1) {
            const int j = std::countr_zero(m);
            if (want[j] < bit_0) from |= u64{1} << (want[j] & 63);
            else if (want[j] == bit_1) ones |= u64{1} << j;
        }
        auto ib = IRBuilder(f).at(b, k);
        if (!from) return number(ib, i->ty, ones);
        // 32 bits are enough where the others are 0
        const bool wide = i->ty == Ty::I64, narrow_x = x->ty == Ty::I32;
        int w = from >> 32 ? 64 : 32;
        for (u64 m = wide ? need >> 32 << 32 : 0; m && w == 32; m &= m - 1)
            if (want[std::countr_zero(m)] != bit_0) w = 64;
        need &= low_ones(w);
        Bits own = own_bits(x);
        if (w == 64 && narrow_x) std::fill(own.b + 32, own.b + 64, bit_0);
        const int before = best.cost;
        plan(own, want, need, w, false, best);
        if (w == 64 && narrow_x) {
            std::fill(own.b + 32, own.b + 64, own[31]);
            plan(own, want, need, w, true, best);
        }
        if (best.cost >= before) return nullptr;
        const Ty ty = w == 64 ? Ty::I64 : Ty::I32;
        Inst* v = x->ty == ty ? x : make(ib, w == 32 ? Op::Trunc : best.sign ? Op::SExt : Op::ZExt, ty, {x});
        for (int s = 0; s < best.steps; ++s) {
            const BitStep& t = best.step[s];
            v = t.by ? make(ib, t.op, ty, {v, number(ib, ty, u64(t.by))}) : make(ib, t.op, ty, {v});
        }
        if (best.masks) v = make(ib, Op::And, ty, {v, number(ib, ty, best.mask)});
        if (best.turn == low_ones(w)) v = make(ib, Op::Not, ty, {v});
        else if (best.turn) v = make(ib, Op::Xor, ty, {v, number(ib, ty, best.turn)});
        else if (best.set) v = make(ib, Op::Or, ty, {v, number(ib, ty, best.set)});
        return i->ty == ty ? v : make(ib, wide ? Op::ZExt : Op::Trunc, i->ty, {v});
    }

    // `(x >> 3 & 7) == 5` is `(x & 56) == 40`, `x + 5 == 7` is `x == 2`
    Inst* compared(Block* b, usize& k, Inst* i) {
        Inst* v = arg(i, 0);
        if (!word(v) || !(kind_of(v) & (moves | sums)) || !taken_in(v, b)) return nullptr;
        const u64 all = full(v->ty), other = u64(i->ops[1]->imm) & all;
        auto ib = IRBuilder(f).at(b, k);
        auto never = [&] { return number(ib, i->ty, i->op == Op::Ne); };
        auto equal = [&](Inst* x, u64 to) { return make(ib, i->op, i->ty, {x, number(ib, x->ty, to)}); };
        if (v->nsw && (v->op == Op::Shl || v->op == Op::Mul) && v->ops[1]->is_const()) {
            const i64 by = v->op == Op::Mul ? v->ops[1]->imm : i64{1} << (v->ops[1]->imm & (width(v->ty) - 1));
            const i64 to = v->ty == Ty::I64 ? i64(other) : i64(i32(other));
            if (by > 0) return to % by ? never() : equal(arg(v, 0), u64(to / by));
        }
        if (v->op == Op::And && !other)
            for (const usize j : {0, 1})
                if (Inst *bit = arg(v, j), *x = arg(v, 1 - j); bit->op == Op::Shl && arg(bit, 0)->is_const(1) && taken_in(bit, b) && !bit->ops[1]->is_const()) {
                    Inst* low = make(ib, Op::And, v->ty, {make(ib, Op::Shr, v->ty, {x, arg(bit, 1)}), number(ib, v->ty, 1)}); // x & 1 << n
                    if (i->op == Op::Eq || of(i).asked || of(i).seen != of(i).uses) return equal(low, 0);
                    return v->ty == i->ty ? low : make(ib, Op::Trunc, i->ty, {low});
                }
        if (v->op == Op::And && !other && v->ops[1]->is_const())
            if (const Inst* x = arg(v, 0); !(kind_of(x) & moves) || !taken_in(x, b)) return nullptr; // it is one test
        int cost = cost_of(i, true);
        Bits r, own;
        if (Inst* x = moves_bits(v) ? source(v, b, true, false, 0, cost) : nullptr; x && x != v && bits_of(v, x, r)) {
            own = own_bits(x);
            u64 mask = 0, to = 0, open = 0;
            for (int j = 0; j < width(v->ty); ++j) {
                const bool one = other >> j & 1;
                if (r[j] >= bit_0) {
                    if ((r[j] == bit_1) != one) return never();
                    continue;
                }
                const u64 bit = u64{1} << (r[j] & 63);
                const bool set = one != (r[j] >= 64);
                if (mask & bit && (to & bit) != (set ? bit : 0)) return never();
                mask |= bit, to |= set ? bit : 0;
            }
            for (int j = 0; j < width(x->ty); ++j) open |= own[j] < bit_0 ? u64{1} << j : 0;
            for (int j = 0; j < width(x->ty); ++j) // a sign that is there more than once
                if (own[j] < bit_0 && own[j] != j) open &= ~(u64{1} << j);
            if (!mask || (mask & ~open)) return nullptr;
            const bool low = x->ty == Ty::I64 && !(mask >> 32);
            const Ty ty = low ? Ty::I32 : x->ty;
            auto word_of_x = [&] { return low ? make(ib, Op::Trunc, ty, {x}) : x; };
            const bool plain = mask == open && std::all_of(own.b, own.b + width(x->ty), [&](const u8& c) { return c >= bit_0 || c == u8(&c - own.b); });
            if (plain && cost > 1 + wide_number(x->ty, to)) return equal(x, to);
            const u64 below = open & ~mask;
            if (cost > 1 && !to && !(below & (below + 1)) && mask > below && fits_i32(i64(below + 1)) && plain_top(own, x))
                return make(ib, i->op == Op::Eq ? Op::Ult : Op::Uge, i->ty, {x, number(ib, x->ty, below + 1)});
            const int more = wide_number(ty, mask);
            const bool single = !(mask & (mask - 1));
            if ((!to || single) && cost > 1 + more) {
                Inst* bits = make(ib, Op::And, ty, {word_of_x(), number(ib, ty, mask)});
                return make(ib, !to == (i->op == Op::Eq) ? Op::Eq : Op::Ne, i->ty, {bits, number(ib, ty, 0)});
            }
            if (cost > 2 + more + wide_number(ty, to)) return equal(make(ib, Op::And, ty, {word_of_x(), number(ib, ty, mask)}), to);
            return nullptr;
        }
        Sum s;
        if (!(kind_of(v) & sums) || v->op == Op::Shl) return nullptr;
        add_up(v, 1, 0, b, s);
        if (s.n != 1 || s.cost < 1) return nullptr;
        const u64 rest = other - s.number;
        const Sum::Term& t = s.term[0];
        if (t.times != 1 && t.times != -1) return nullptr;
        return equal(t.low ? make(ib, Op::Trunc, Ty::I32, {t.v}) : t.v, t.times == 1 ? rest : -rest);
    }
    // x in ZExt(x)
    Inst* half(const Inst* v, usize k) {
        const Inst* o = arg(v, k);
        return o->op == Op::ZExt && o->ops[0]->ty == Ty::I32 ? arg(o, 0) : nullptr;
    }
    // x in ~x, however it is written
    Inst* inverted(const Inst* v) {
        if (v->op == Op::Not || (v->op == Op::Xor && v->ops[1]->is_const(-1))) return arg(v, 0);
        return v->op == Op::Sub && arg(v, 0)->is_const(-1) ? arg(v, 1) : nullptr;
    }
    // The addition knows whether it has gone over the end: `(uint64_t)x + y > 0xffffffff` and `x > ~y` are `x + y < y`
    Inst* carried(Block* b, usize& k, Inst* i) {
        Inst *s = arg(i, 0), *x = nullptr, *y = nullptr;
        bool over = i->op == Op::Shr || i->op == Op::Ugt || i->op == Op::Uge;
        if (i->ops[1]->is_const()) {
            const i64 most = 0xffffffff, at = i->ops[1]->imm;
            if (s->op != Op::Add || s->ty != Ty::I64 || s->block != b) return nullptr;
            if (i->op != Op::Shr && at != most + (i->op == Op::Uge || i->op == Op::Ult)) return nullptr;
            x = half(s, 0), y = half(s, 1);
        } else if (i->op != Op::Shr) {
            const bool turn = inverted(s); // ~y < x
            const Inst* n = turn ? s : arg(i, 1);
            if (!(turn || inverted(n)) || !taken_in(n, b) || (turn ? i->op == Op::Ugt || i->op == Op::Ule : i->op == Op::Ult || i->op == Op::Uge)) return nullptr;
            if (turn) over = i->op == Op::Ult;
            x = turn ? arg(i, 1) : s, y = inverted(n), s = nullptr;
        }
        if (!x || !y || y->is_const()) return nullptr;
        Vec<Inst*> same; // further down: this sum, or its lower half
        for (usize j = k + 1; j < b->insts.size() && j < k + 16; ++j) {
            Inst* o = b->insts[j];
            if (o->dead || rep.resolve(o) != o || o->ty != x->ty) continue;
            if (s ? o->op == Op::Trunc && arg(o, 0) == s : o->op == Op::Add && ((arg(o, 0) == x && arg(o, 1) == y) || (arg(o, 0) == y && arg(o, 1) == x))) same.push_back(o);
        }
        if (s && same.size() + 1 != of(s).uses) return nullptr;
        auto ib = IRBuilder(f).at(b, k);
        Inst* sum = make(ib, Op::Add, x->ty, {x, y});
        Inst* c = make(ib, over ? Op::Ult : Op::Uge, Ty::I32, {sum, y});
        for (Inst* o : same) take_over(o, sum);
        return i->op == Op::Shr ? make(ib, Op::ZExt, Ty::I64, {c}) : c;
    }
    // `x < y + 1` is `x <= y`, where y + 1 does not go over the end
    Inst* without_one(Block* b, usize& k, Inst* i, bool sign) {
        for (const usize j : {0, 1}) {
            const Inst* s = arg(i, j);
            if (s->op != Op::Add || !s->ops[1]->is_const(1) || !word(s) || !taken_in(s, b)) continue;
            Inst* y = arg(s, 0);
            if (sign ? !s->nsw : known_umax(y) >= full(y->ty)) continue;
            Op op;
            switch (j ? i->op : mirrored_compare(i->op)) { // as if y + 1 were on the right
                case Op::Slt: op = Op::Sle; break;
                case Op::Sge: op = Op::Sgt; break;
                case Op::Ult: op = Op::Ule; break;
                case Op::Uge: op = Op::Ugt; break;
                default: continue;
            }
            auto ib = IRBuilder(f).at(b, k);
            return make(ib, j ? op : mirrored_compare(op), i->ty, {j ? arg(i, 0) : y, j ? y : arg(i, 1)});
        }
        return nullptr;
    }

    using Test = BitTest;
    bool as_test(const Inst* q, const Block* b, bool yes, Test& t) {
        if (q->op == Op::And && q->ops[1]->is_const(1) && taken_in(q, b)) return t = {arg(q, 0), 1, yes, yes}, true;
        if (!is_question(q) || !taken_in(q, b)) return false;
        Inst* v = arg(q, 0);
        if (!bit_test(q, v, yes, t)) return false;
        return v->op != Op::And || !v->ops[1]->is_const() || !taken_in(v, b) || bit_test_inside(arg(v, 0), u64(v->ops[1]->imm), yes, t);
    }
    // Two of them as one, where both have to be so. No for `never`: they can't
    bool merge(IRBuilder& ib, Test& p, const Test& q, bool& never) {
        if (p.v == q.v) {
            never |= ((p.to ^ q.to) & p.mask & q.mask) != 0;
            return p.mask |= q.mask, p.to |= q.to, true;
        }
        const bool same = p.v->ty == q.v->ty, low = !same && !((p.mask | q.mask) >> 32);
        const Test &w = p.v->ty == Ty::I64 ? p : q, &n = &w == &p ? q : p;
        if (same ? p.mask != q.mask : u32(w.mask) != n.mask) return false;
        const bool zero = !p.to && !q.to, ones = p.to == p.mask && q.to == q.mask && (same || low);
        if (!zero && !ones) return false;
        const Ty ty = same ? p.v->ty : low ? Ty::I32 : Ty::I64;
        auto fit = [&](Inst* v) { return v->ty == ty ? v : make(ib, low ? Op::Trunc : Op::ZExt, ty, {v}); };
        Inst *x = fit(p.v), *y = fit(q.v);
        p = {make(ib, zero ? Op::Or : Op::And, ty, {x, y}), w.mask, w.to, p.yes};
        return true;
    }
    Inst* ask(IRBuilder& ib, const Test& t) {
        const Ty ty = t.v->ty;
        const u64 all = full(ty), below = all & ~t.mask;
        auto is = [&](Inst* v, u64 to) { return make(ib, t.yes ? Op::Eq : Op::Ne, Ty::I32, {v, number(ib, ty, to)}); };
        if (t.mask == (all ^ all >> 1)) return make(ib, t.yes == !t.to ? Op::Sge : Op::Slt, Ty::I32, {t.v, number(ib, ty, 0)});
        if (!below) return is(t.v, t.to);
        if (!t.to && !(below & (below + 1))) return make(ib, t.yes ? Op::Ule : Op::Ugt, Ty::I32, {t.v, number(ib, ty, below)});
        Inst* v = make(ib, Op::And, ty, {t.v, number(ib, ty, t.mask)});
        return t.to & (t.to - 1) || t.mask != t.to ? is(v, t.to) : make(ib, t.yes ? Op::Ne : Op::Eq, Ty::I32, {v, number(ib, ty, 0)});
    }
    // `a >= 16 || b >= 16` is `(a | b) >= 16`, `a < 0 && b < 0` is `(a & b) < 0`, `(x & 4) && !(x & 8)` is `(x & 12) == 4`
    Inst* merged_tests(Block* b, usize& k, Inst* i) {
        Test test[8];
        Inst* other[8];
        int n = 0, others = 0;
        if (i->ty != Ty::I32) return nullptr;
        auto ib = IRBuilder(f).at(b, k);
        if (i->op == Op::Xor) { // `(a < 0) != (b < 0)`
            Test &p = test[0], &q = test[1];
            if (!as_test(arg(i, 0), b, true, p) || !as_test(arg(i, 1), b, true, q) || p.v->ty != q.v->ty || p.mask != q.mask || p.mask & (p.mask - 1)) return nullptr;
            return ask(ib, {make(ib, Op::Xor, p.v->ty, {p.v, q.v}), p.mask, p.to ^ q.to ^ p.mask, true});
        }
        const bool both = i->op == Op::And;
        auto collect = [&](auto&& self, Inst* v, int depth) -> bool {
            if (v->op == i->op && v->ty == i->ty && (!depth || taken_in(v, b)) && depth < 7 && !v->ops[1]->is_const()) return self(self, arg(v, 0), depth + 1) && self(self, arg(v, 1), depth + 1);
            if (n + others == 8) return false;
            if (as_test(v, b, both, test[n]) && test[n].yes == both) ++n;
            else other[others++] = v;
            return true;
        };
        if (!collect(collect, i, 0) || n < 2) return nullptr;
        const int before = n;
        bool never = false;
        for (int was = 0; was != n;) { // pairs, then pairs of pairs
            was = n;
            for (int p = 0; p < n; ++p)
                for (int q = p + 1; q < n; ++q)
                    if (merge(ib, test[p], test[q], never)) {
                        test[q] = test[--n];
                        break;
                    }
        }
        if (n == before) return nullptr;
        if (never) return number(ib, Ty::I32, !both);
        Inst* v = nullptr;
        for (int j = 0; j < n; ++j) {
            Inst* q = ask(ib, test[j]);
            v = v ? make(ib, i->op, Ty::I32, {v, q}) : q;
        }
        for (int j = 0; j < others; ++j) v = make(ib, i->op, Ty::I32, {v, other[j]});
        return v;
    }
    // `x + (-x & 15)` is `(x + 15) & ~15`, `x + (x & 1)` is `(x + 1) & ~1`
    Inst* rounded_up(Block* b, usize& k, Inst* i) {
        for (const usize j : {1, 0}) {
            const Inst* m = arg(i, j);
            if (m->op != Op::And || !m->ops[1]->is_const() || !taken_in(m, b)) continue;
            const u64 low = u64(m->ops[1]->imm) & full(i->ty);
            Inst* x = arg(i, 1 - j);
            if (!low || low & (low + 1) || x->is_const()) continue;
            Sum s;
            add_up(x, 1, 0, b, s);
            add_up(arg(m, 0), low == 1 ? -1 : 1, 0, b, s);
            for (int t = 0; t < s.n && s.n < 8; ++t) // the lower bits of y & 31 are the ones of y
                if (const Inst* y = s.term[t].v; y->op == Op::And && y->ops[1]->is_const() && !(low & ~u64(y->ops[1]->imm))) {
                    const Sum::Term was = s.term[t];
                    s.term[t] = {}, add_term(arg(y, 0), u64(was.times), s, was.low);
                }
            if (s.n > 8 || s.number & low || std::any_of(s.term, s.term + s.n, [&](const Sum::Term& t) { return u64(t.times) & low; })) continue;
            auto ib = IRBuilder(f).at(b, k);
            return make(ib, Op::And, i->ty, {make(ib, Op::Add, i->ty, {x, number(ib, i->ty, low)}), number(ib, i->ty, ~low)});
        }
        return nullptr;
    }
    // Nobody reads the upper half of a choice
    Inst* lower_half(Block* b, usize& k, Inst* i) {
        Inst* u = const_cast<Inst*>(of(i).user);
        if (!only_here(i) || !u || u->dead || u->op != Op::Trunc || (!arg(i, 1)->is_const() && !arg(i, 2)->is_const())) return nullptr;
        auto ib = IRBuilder(f).at(b, k);
        auto low = [&](Inst* v) { return v->is_const() ? number(ib, Ty::I32, u64(v->imm)) : make(ib, Op::Trunc, Ty::I32, {v}); };
        Inst *p = low(arg(i, 1)), *q = low(arg(i, 2)), *v = make(ib, Op::Select, Ty::I32, {arg(i, 0), p, q});
        take_over(u, v);
        return v;
    }
    // From now on `v` stands for `o`, which the walk has passed
    void take_over(Inst* o, Inst* v) {
        const About was = of(o);
        About& now = of(v);
        now.uses += was.uses, now.seen += was.seen, now.read |= was.read, now.asked |= was.asked, now.user = was.user;
        for (usize j = 0; j < o->ops.size(); ++j) {
            const Inst* x = arg(o, j);
            About& a = of(x);
            --a.uses;
            if (kind_of(x) & follows) --a.seen;
        }
        rep.set(o, v), kill(o);
    }
    static bool plain_top(const Bits& own, const Inst* x) {
        const u8 c = own[width(x->ty) - 1];
        return c >= bit_0 || c == u8(width(x->ty) - 1);
    }

    // Values times numbers, and a number
    struct Sum {
        struct Term {
            Inst* v;
            i64 times;
            bool low; // its lower half
        } term[8];
        int n = 0, cost = 0; // n: 9 if there are more
        u64 number = 0;
    };
    static i64 short_times(u64 t, Ty ty) { return ty == Ty::I32 ? i64(i32(u32(t))) : i64(t); }
    static int times_cost(i64 times) {
        const u64 m = times < 0 ? -u64(times) : u64(times);
        return m == 1 ? 0 : !(m & (m - 1)) || m == 3 || m == 5 || m == 9 ? 1 : 2;
    }
    void add_up(Inst* v, u64 times, int depth, const Block* b, Sum& s) {
        const Ty ty = v->ty;
        if (v->is_const()) {
            s.number += times * u64(v->imm);
            return;
        }
        if (!depth || (depth < 8 && taken_in(v, b))) switch (v->op) {
                case Op::Add: case Op::Sub:
                    s.cost += 1 + arg(v, 0)->is_const() + (v->ops[1]->is_const() && wide_number(ty, u64(v->ops[1]->imm)));
                    add_up(arg(v, 0), times, depth + 1, b, s);
                    add_up(arg(v, 1), v->op == Op::Add ? times : -times, depth + 1, b, s);
                    return;
                case Op::Neg: case Op::Not:
                    ++s.cost;
                    if (v->op == Op::Not) s.number -= times;
                    add_up(arg(v, 0), -times, depth + 1, b, s);
                    return;
                case Op::Shl: case Op::Mul: {
                    if (!v->ops[1]->is_const()) break;
                    const u64 by = v->op == Op::Mul ? u64(v->ops[1]->imm) : u64{1} << (v->ops[1]->imm & (width(ty) - 1));
                    Inst* x = arg(v, 0);
                    s.cost += times_cost(short_times(by, ty));
                    if (x->op == Op::Add && x->ops[1]->is_const() && taken_in(x, b)) // (x + 5) * 4
                        ++s.cost, s.number += times * by * u64(x->ops[1]->imm), x = arg(x, 0);
                    return add_term(x, times * by, s);
                }
                case Op::Trunc: { // (int)(63 - x) - 1
                    const Inst* x = arg(v, 0);
                    const bool minus = x->op == Op::Sub, right = minus && arg(x, 0)->is_const();
                    if (ty != Ty::I32 || x->ty != Ty::I64 || !(minus || x->op == Op::Add) || !taken_in(x, b) || !arg(x, !right)->is_const()) break;
                    s.cost += 1 + right, s.number += (minus && !right ? -times : times) * u64(arg(x, !right)->imm);
                    return add_term(arg(x, right), right ? -times : times, s, true);
                }
                default: break;
            }
        add_term(v, times, s);
    }
    static void add_term(Inst* v, u64 times, Sum& s, bool low = false) {
        const Ty ty = low ? Ty::I32 : v->ty;
        if (s.n > 8) return; // even if one of them goes away again: the ninth was not kept
        if (!short_times(times, ty)) return; // `j * b` in the first round of a loop that is written out
        for (int j = 0; j < s.n; ++j)
            if (s.term[j].v == v) {
                s.term[j].times = short_times(u64(s.term[j].times) + times, ty);
                if (!s.term[j].times) std::copy(s.term + j + 1, s.term + s.n, s.term + j), --s.n;
                return;
            }
        if (s.n < 8) s.term[s.n] = {v, short_times(times, ty), low};
        ++s.n;
    }
    Inst* shorter_sum(Block* b, usize& k, Inst* i, u64 need) {
        Sum s;
        add_up(i, 1, 0, b, s);
        if (s.n > 8 || s.cost < 2) return nullptr;
        const int bits = 64 - std::countl_zero(need); // `32 - n` as the count of a shift is `-n`
        const bool minus_one = !(~s.number & low_ones(bits));
        if (bits < 64) {
            const i64 same = bits ? i64(s.number << (64 - bits)) >> (64 - bits) : 0;
            s.number = fits_i32(same) ? u64(same) : s.number & low_ones(bits);
        }
        int cost = 0, plus = 0;
        for (int j = 0; j < s.n; ++j) cost += times_cost(s.term[j].times) + 1, plus += s.term[j].times > 0;
        if (s.number) cost += 1 + wide_number(i->ty, s.number);
        if (s.n) cost += plus ? -1 : s.number && !minus_one ? 0 : -(s.number != 0);
        if (cost >= s.cost) return nullptr;
        auto ib = IRBuilder(f).at(b, k);
        if (!s.n) return number(ib, i->ty, s.number);
        auto times = [&](const Sum::Term& t, i64 by) {
            const u64 m = by < 0 ? -u64(by) : u64(by);
            Inst* v = t.low ? make(ib, Op::Trunc, Ty::I32, {t.v}) : t.v;
            if (m == 1) return v;
            return !(m & (m - 1)) ? make(ib, Op::Shl, i->ty, {v, number(ib, i->ty, u64(std::countr_zero(m)))})
                                  : make(ib, Op::Mul, i->ty, {v, number(ib, i->ty, m)});
        };
        // the first is one that is added, and if possible not multiplied: that can be an index
        int first = 0;
        for (int j = 0; j < s.n; ++j)
            if (const i64 t = s.term[j].times, was = s.term[first].times; plus && ((t > 0) > (was > 0) || (t == 1 && was != 1))) first = j;
        Inst* v = times(s.term[first], s.term[first].times);
        for (int j = 0; j < s.n; ++j)
            if (j != first) v = make(ib, !plus || s.term[j].times > 0 ? Op::Add : Op::Sub, i->ty, {v, times(s.term[j], s.term[j].times)});
        if (plus) return s.number ? make(ib, Op::Add, i->ty, {v, number(ib, i->ty, s.number)}) : v;
        if (!s.number || minus_one) return make(ib, s.number ? Op::Not : Op::Neg, i->ty, {v});
        return make(ib, Op::Sub, i->ty, {number(ib, i->ty, s.number), v});
    }

    // And, or, xor, not, and sums without a carry, of up to three values
    struct Logic {
        Inst* leaf[3];
        int n = 0, cost = 0;
    };
    static bool is_logic(const Inst* v) { return v->op == Op::And || v->op == Op::Or || v->op == Op::Xor || v->op == Op::Not; }
    static bool is_leaf(const Logic& l, const Inst* v) { return std::find(l.leaf, l.leaf + l.n, v) != l.leaf + l.n; }
    // What v is where the values are all ones or all zeros, as k says
    u64 value_at(Inst* v, const Logic& l, int k) {
        if (v->is_const()) return u64(v->imm);
        for (int j = 0; j < l.n; ++j)
            if (l.leaf[j] == v) return k >> j & 1 ? ~u64{0} : 0;
        const u64 x = value_at(arg(v, 0), l, k);
        if (v->op == Op::Not) return ~x;
        const u64 y = value_at(arg(v, 1), l, k);
        return v->op == Op::And ? x & y : v->op == Op::Or ? x | y : v->op == Op::Xor ? x ^ y : v->op == Op::Add ? x + y : x - y;
    }
    bool gather(Inst* v, const Block* b, int depth, int most, bool under_and, Logic& l) {
        if (v->is_const() || is_leaf(l, v)) return true;
        const bool sum = v->op == Op::Add || v->op == Op::Sub;
        if ((is_logic(v) || sum) && depth < most && (!depth || taken_in(v, b))) {
            const Logic before = l;
            bool ok = true;
            l.cost += !(v->op == Op::Not && under_and);
            for (usize j = 0; j < v->ops.size() && ok; ++j) ok = gather(arg(v, j), b, depth + 1, most, v->op == Op::And, l);
            if (sum)
                for (int k = 0; k < 1 << l.n && ok; ++k) {
                    const u64 x = value_at(arg(v, 0), l, k), y = value_at(arg(v, 1), l, k);
                    ok = !((v->op == Op::Add ? x & y : ~x & y) & full(v->ty));
                }
            if (ok) return true;
            if (!sum || !depth) return false;
            l = before;
        }
        if (l.n == 3) return false;
        l.leaf[l.n++] = v;
        return true;
    }
    static int steps_of(u8 function) {
        int n = 0;
        for (u64 s = logic_steps[function]; s; s >>= 9) ++n;
        return n || function == 0 || function == 255 || function == 0xaa || function == 0xcc || function == 0xf0 ? n : 99;
    }
    Inst* shorter_logic(Block* b, usize& k, Inst* i, u64 need) {
        if (!and_not || !need) return nullptr;
        for (const int most : {6, 3, 2}) {
            Logic l;
            if (!gather(i, b, 0, most, false, l)) continue;
            if (l.cost < 2) return nullptr;
            u64 at[8];
            for (int j = 0; j < 8; ++j) at[j] = value_at(i, l, j & ((1 << l.n) - 1));
            // the bits where it is the same function
            struct {
                u8 function;
                u64 bits;
            } part[2];
            int parts = 0;
            for (u64 rest = need; rest; ++parts) {
                if (parts == 2) return nullptr;
                const int bit = std::countr_zero(rest);
                u8 function = 0;
                u64 same = rest;
                for (int j = 0; j < 8; ++j) {
                    const bool one = at[j] >> bit & 1;
                    function |= u8(one << j), same &= one ? at[j] : ~at[j];
                }
                part[parts] = {function, same}, rest &= ~same;
            }
            Op last = Op::Copy;
            u64 mask = 0;
            u8 function = part[0].function;
            int cost = steps_of(function);
            if (parts == 2) {
                const u8 p = part[0].function, q = part[1].function;
                const int w = width(i->ty);
                if (!q || !p) last = Op::And, function = p | q, mask = q ? mask_for(part[0].bits, part[1].bits, w) : mask_for(part[1].bits, part[0].bits, w);
                else if (q == 255 || p == 255) last = Op::Or, function = p & q, mask = part[q == 255].bits;
                else if (u8(~p) == q) last = Op::Xor, mask = part[1].bits;
                else return nullptr;
                if (last == Op::Xor && steps_of(q) < steps_of(p)) function = q, mask = part[0].bits;
                cost = steps_of(function) + 1 + wide_number(i->ty, mask);
            }
            if (cost >= l.cost) return nullptr;
            auto ib = IRBuilder(f).at(b, k);
            if (!function || function == 255) {
                const u64 all = function ? full(i->ty) : 0;
                return number(ib, i->ty, last == Op::And ? all & mask : last == Op::Or ? all | mask : last == Op::Xor ? all ^ mask : all);
            }
            Inst* v[7] = {l.leaf[0], l.leaf[1], l.leaf[2]};
            int n = 3;
            Inst* r = v[function == 0xaa ? 0 : function == 0xcc ? 1 : 2];
            for (u64 s = logic_steps[function]; s; s >>= 9) {
                Inst *x = v[s >> 3 & 7], *y = v[s & 7];
                switch (s >> 6 & 7) {
                    case 0: r = make(ib, Op::And, i->ty, {x, y}); break;
                    case 1: r = make(ib, Op::Or, i->ty, {x, y}); break;
                    case 2: r = make(ib, Op::Xor, i->ty, {x, y}); break;
                    case 3: r = make(ib, Op::And, i->ty, {y, make(ib, Op::Not, i->ty, {x})}); break;
                    case 4: r = make(ib, Op::And, i->ty, {x, make(ib, Op::Not, i->ty, {y})}); break;
                    default: r = make(ib, Op::Not, i->ty, {x}); break;
                }
                v[n++] = r;
            }
            return parts == 2 ? make(ib, last, i->ty, {r, number(ib, i->ty, mask)}) : r;
        }
        return nullptr;
    }
};

}

bool combine_operations(const Module& m, Function& f) {
    return Combiner(f, target_is_x64 ? (isa_of(m.isa, f) & Bmi) != 0 : target_has_neon).run();
}

}
