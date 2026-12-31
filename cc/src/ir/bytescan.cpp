// MIT License, see LICENSE

// Loops that walk over bytes until one is special, or that count the special ones: find a byte, the length of a string, is it
// all ASCII, skip to the next quote. A vector loop goes ahead and looks at 32 bytes at a time for the first round that does
// more than go on; then the loop itself continues with that round. So at its end it does whatever it did before, and when the
// vector loop stops too early, that costs time but changes nothing.
//
// What a round does with its byte is found out by trying all 256: ByteScan::follow walks through the body with each of them.
// Loops are tested at their end here, so a round of `for (; *p; p++) if (*p == ',') n++;` begins when *p has been read. It
// counts that byte, reads the next one and stops if that is 0. So a round may look at two bytes: the one that it is the first
// to read, and the one before it. Both are tried on their own, and the vector loop looks for the first byte that is special
// as one of them.
// The vector loop reads where 32 divides the address. Such a block lies in one page, so the bytes in it that the loop itself
// would not read are there, too.

#include "ir/cfg.h"
#include "ir/facts.h"
#include "ir/loop_driver.h"
#include "ir/passes.h"
#include "ir/util.h"
#include "ir/x86_vops.h"

namespace Ftl::IR {
namespace {

struct ByteSet {
    u64 w[4] = {};
    [[nodiscard]] bool has(u32 v) const { return w[v >> 6] >> (v & 63) & 1; }
    void add(u32 v) { w[v >> 6] |= u64{1} << (v & 63); }
    [[nodiscard]] u32 size() const {
        u32 n = 0;
        for (u64 x : w) n += u32(std::popcount(x));
        return n;
    }
    [[nodiscard]] bool none() const { return !size(); }
    [[nodiscard]] bool all() const { return size() == 256; }
    template <class Op2>
    [[nodiscard]] ByteSet with(const ByteSet& o, Op2 op) const {
        ByteSet r;
        for (int k = 0; k < 4; ++k) r.w[k] = op(w[k], o.w[k]);
        return r;
    }
    ByteSet operator~() const { return with(*this, [](u64 a, u64) { return ~a; }); }
    ByteSet operator&(const ByteSet& o) const { return with(o, [](u64 a, u64 b) { return a & b; }); }
    ByteSet operator|(const ByteSet& o) const { return with(o, [](u64 a, u64 b) { return a | b; }); }
    bool operator==(const ByteSet&) const = default;
};

// The steps that tell for 32 bytes at once which ones are in a set: ranges of bytes, or two tables of 16
struct ByteTest {
    struct Span {
        u8 lo, hi;
        u8 bit; // is set in the byte first, so that one range does for both cases of a letter
        [[nodiscard]] int steps() const {
            return (bit != 0) + (lo == hi ? 1 : lo == 0x80 && hi == 0xFF ? 0 : lo == 0x80 || hi == 0x7F ? 1 : 2);
        }
    };
    Vec<Span> spans;
    bool flip = false; // finds the bytes that are not in the set
    bool tables = false;
    u8 low[32], high[32];
    int steps = 0;

    static Vec<Span> spans_of(const ByteSet& s) {
        Vec<Span> r;
        for (u32 v = 0; v < 256; ++v) {
            if (!s.has(v)) continue;
            u32 lo = v;
            while (v < 255 && s.has(v + 1)) ++v;
            r.push_back({u8(lo), u8(v), 0});
        }
        for (usize a = 0; a < r.size(); ++a)
            for (usize b = a + 1; b < r.size(); ++b) {
                u32 bit = u32(r[a].lo ^ r[b].lo);
                if (r[a].bit || r[b].bit || (bit & (bit - 1)) || (r[a].hi ^ r[b].hi) != int(bit) || (r[a].lo & bit)
                    || (r[a].lo ^ r[a].hi) >= int(bit))
                    continue;
                r[a] = {r[b].lo, r[b].hi, u8(bit)};
                r.erase(r.begin() + b);
                break;
            }
        return r;
    }
    static int steps_of(const Vec<Span>& v) {
        int n = v.empty() ? 0 : int(v.size()) - 1;
        for (const Span& s : v) n += s.steps();
        return n;
    }
    bool by_tables(const ByteSet& s) {
        u16 rows[8];
        int n = 0;
        std::memset(low, 0, sizeof low), std::memset(high, 0, sizeof high);
        for (u32 h = 0; h < 16; ++h) {
            u16 row = u16(s.w[h >> 2] >> ((h & 3) * 16));
            if (!row) continue;
            int k = 0;
            while (k < n && rows[k] != row) ++k;
            if (k == 8) return false;
            if (k == n) rows[n++] = row;
            high[h] = high[h + 16] = u8(1 << k);
        }
        for (u32 l = 0; l < 16; ++l)
            for (int k = 0; k < n; ++k)
                if (rows[k] >> l & 1) low[l] |= u8(1 << k), low[l + 16] = low[l];
        return true;
    }
    ByteTest(const ByteSet& s, bool shuffles) {
        Vec<Span> in = spans_of(s), out = spans_of(~s);
        flip = steps_of(out) < steps_of(in);
        spans = move(flip ? out : in);
        steps = steps_of(spans);
        if (steps > 7 && shuffles && by_tables(s)) tables = true, flip = true, steps = 7;
    }
};

class ByteScan {
   public:
    ByteScan(const Module& m, Function& f, bool wide, bool popcnt)
        : m_(m), f_(f), vt_(wide ? Ty::V256 : Ty::V128), width_(wide ? 32 : 16), popcnt_(popcnt) {}

    bool run() {
        if (f_.is_runtime || f_.c_runtime) return false; // its own loops are for short strings
        if (!any_inst(f_, [](const Inst* i) { return i->op == Op::Load && i->mem == Ty::I8; })) return false;
        compute_rpo(f_), compute_dominators(f_);
        Vec<Block*> heads;
        for (Block* h : f_.blocks)
            if (any_of(h->preds, [&](const Block* p) { return p->rpo >= h->rpo && p->rpo - h->rpo < max_reach; })) heads.push_back(h);
        bool changed = false;
        for (Block* h : heads) {
            if (changed) compute_rpo(f_), compute_dominators(f_);
            loop_entries(h, latches_, outside_);
            if (latches_.empty() || outside_.size() != 1) continue;
            h_ = h;
            if (in_.size() < f_.blocks.size()) in_.resize(f_.blocks.size(), 0);
            loop_body(h, latches_, body_, in_);
            bool fits = body_.size() <= max_blocks;
            if (fits) std::ranges::sort(body_, {}, &Block::rpo);
            for (usize k = 0; k < body_.size() && fits; ++k) in_[body_[k]->id] = u8(k + 1);
            if (fits && match()) {
                if (Facts::on) [[unlikely]] Facts::vectorized(f_, h, "bytes");
                transform();
                changed = true;
            }
            for (Block* b : body_) in_[b->id] = 0;
        }
        return changed;
    }

   private:
    static constexpr i32 max_reach = 24;
    static constexpr usize max_blocks = 12, max_insts = 80, max_keys = 3, max_tallies = 3, max_unsure = 8, max_ways = 32;
    static constexpr int max_steps = 14;
    static constexpr i64 least_rounds = 8;

    const Module& m_;
    Function& f_;
    IRBuilder ib_{f_};
    Ty vt_;
    i64 width_;
    bool popcnt_;

    Block* h_ = nullptr;
    Vec<Block*> latches_, outside_, body_;
    Vec<u8> in_; // by block: 1 + its place in the body
    usize pre_ = 0; // which operand of a phi is what it is before the loop
    [[nodiscard]] bool inside(const Block* b) const { return usize(b->id) < in_.size() && in_[b->id]; }

    // Phis of the header that change by the same amount in every round
    struct Counter {
        Inst* phi;
        i64 step;
    };
    // The loop only goes on while `cmp` is `want`. How many rounds that will be is known before the loop
    struct Limit {
        Inst* cmp;
        bool want;
    };
    // A value from before the loop that the byte is compared with. The byte was extended with zeros or its sign, or both are
    // the same because it is not above 127
    struct Key {
        const Inst* value;
        bool plain = true, sign = true;
    };
    // What an instruction gives for one byte: a number, or a number more than a value that is not known
    struct Known {
        const Inst* base = nullptr;
        i64 off = 0;
        bool operator==(const Known&) const = default;
    };
    // The two bytes that a round may look at: the one that it is the first to read, and the one before it
    enum Side : u8 { Byte = 1, Before = 2, Both = 3 };
    // A phi that only some bytes change: `each` is added to it, or it becomes `to`. hits[0]: which ones when the byte is no key,
    // hits[1 + k]: when it is key k
    struct Tally {
        Inst* phi;
        Side side = Byte;
        i64 each = 0;
        Optional<Known> to = {};
        ByteSet hits[1 + max_keys] = {};
        [[nodiscard]] bool used() const { return each || to; }
    };
    // A condition on both bytes, and with which ones each of them leaves it open whether the loop goes on. The vector loop stops
    // at one of the two
    struct Shared {
        const Inst* cond;
        bool want;
        ByteSet open[2][1 + max_keys] = {};
        Side side = Byte;
    };
    // The address of the byte before the first one, as the program works it out: in the loop or in front of it
    struct Beside {
        Inst* address;
        bool in_loop;
    };
    Vec<Pair<const Inst*, ConstantTable>> tables_; // what isalpha() and the like look up
    [[nodiscard]] const ConstantTable* table(const Inst* load) const {
        for (auto& [i, t] : tables_)
            if (i == load) return &t;
        return nullptr;
    }
    Vec<Counter> counters_;
    Vec<Inst*> others_, carried_; // the other phis of the header, and those that hold the byte before
    Vec<Limit> limits_;
    Vec<Inst*> widened_;
    Vec<Key> keys_;
    Vec<Tally> tallies_;
    Vec<Shared> shared_;
    Vec<Beside> beside_;
    ByteSet stops_[1 + max_keys];
    Inst* address_ = nullptr;
    bool back_ = false; // the byte before matters

    void find_counters() {
        counters_.clear(), others_.clear();
        for (Inst* p : h_->phis()) {
            Optional<i64> step;
            bool same = p->ty == Ty::I32 || p->ty == Ty::I64;
            for (usize k = 0; k < p->ops.size() && same; ++k) {
                if (!inside(h_->preds[k])) continue;
                auto [base, off] = base_offset(p->ops[k], false);
                off = const_imm(p->ty, off);
                same = base == p && (!step || *step == off);
                step = off;
            }
            if (same) counters_.push_back({p, *step});
            else others_.push_back(p);
        }
    }

    // `x` is in round n what it is in the first one, and n times `step`
    bool linear(Inst* x, i64& step, int depth = 0) {
        step = 0;
        if (x->is_const() || !inside(x->block)) return true;
        if (depth > 6 || (x->ty != Ty::I32 && x->ty != Ty::I64)) return false;
        if (x->op == Op::Phi) {
            for (const Counter& c : counters_)
                if (c.phi == x) return step = c.step, true;
            return false;
        }
        i64 a = 0, b = 0;
        if (x->op == Op::Add || x->op == Op::Sub) {
            if (!linear(x->ops[0], a, depth + 1) || !linear(x->ops[1], b, depth + 1)) return false;
            return step = x->op == Op::Add ? a + b : a - b, true;
        }
        if (x->op == Op::Trunc) return linear(x->ops[0], step, depth + 1);
        if (x->op == Op::SExt || x->op == Op::ZExt) {
            if (!linear(x->ops[0], step, depth + 1) || step > 1 || step < -1) return false;
            if (step && !contains(widened_, x)) widened_.push_back(x);
            return true;
        }
        if (!is_pure(x->op) || x->ops.empty()) return false;
        for (Inst* o : x->ops)
            if (!linear(o, a, depth + 1) || a) return false;
        return true;
    }
    // What `x`, which linear() has seen, is when the loop begins
    Inst* at_start(IRBuilder& pb, Inst* x) {
        if (x->is_const()) return pb.entry_const(x->ty, x->imm);
        if (!inside(x->block)) return x;
        if (x->op == Op::Phi) return x->ops[pre_];
        Inst* c = clone_inst(f_, x);
        c->drop_ub_flags();
        for (Inst* o : x->ops) c->ops.push_back(at_start(pb, o));
        return pb.put(c);
    }

    // The moving side of a check, the other one, and how they compare as long as the loop goes on
    struct Sides {
        Inst *x, *y;
        Op op;
        i64 step;
    };
    bool sides(const Limit& l, Sides& s) {
        i64 a = 0, b = 0;
        if (!is_int_compare(l.cmp->op) || !linear(l.cmp->ops[0], a) || !linear(l.cmp->ops[1], b) || (a && b)) return false;
        s = {l.cmp->ops[0], l.cmp->ops[1], l.want ? l.cmp->op : inverted_compare(l.cmp->op), a};
        if (b) s = {s.y, s.x, mirrored_compare(s.op), b};
        bool up = s.op == Op::Slt || s.op == Op::Sle || s.op == Op::Ult || s.op == Op::Ule;
        return s.op == Op::Ne ? s.step == 1 || s.step == -1 : s.op != Op::Eq && s.step == (up ? 1 : -1);
    }
    bool limit(Inst* c, bool want) {
        if (any_of(limits_, [&](const Limit& l) { return l.cmp == c && l.want == want; })) return true;
        Sides s;
        usize wide = widened_.size();
        if (!inside(c->block) || !sides({c, want}, s)) return widened_.resize(wide), false;
        limits_.push_back({c, want});
        return true;
    }

    // An address taken apart: values that are added, each so many times, and a number
    struct Parts {
        struct Part {
            const Inst* x;
            Op as; // SExt, ZExt or Add for no change
            i64 times;
        };
        Vec<Part> parts;
        i64 more = 0;
        void add(const Inst* x, Op as, i64 times) {
            for (Part& p : parts)
                if (p.x == x && p.as == as) return void(p.times = i64(u64(p.times) + u64(times)));
            parts.push_back({x, as, times});
        }
    };
    // With `start`, as it is when the loop begins. With `loose`, as if no 32-bit sum in it ever wrapped
    void take_apart(const Inst* x, i64 times, bool start, bool loose, Parts& r, Op as = Op::Add, int depth = 0) const {
        if (start && x->op == Op::Phi && x->block == h_) x = x->ops[pre_];
        if (x->is_const()) return void(r.more = i64(u64(r.more) + u64(times) * u64(x->imm)));
        if (depth < 8 && (x->op == Op::Add || x->op == Op::Sub) && (as != Op::Add || x->ty == Ty::I64)) {
            take_apart(x->ops[0], times, start, loose, r, as, depth + 1);
            return take_apart(x->ops[1], x->op == Op::Add ? times : -times, start, loose, r, as, depth + 1);
        }
        if (loose && depth < 8 && as == Op::Add && (x->op == Op::SExt || x->op == Op::ZExt))
            return take_apart(x->ops[0], times, start, loose, r, x->op, depth + 1);
        r.add(x, as, times);
    }
    // By how much `a` is above `b`, if that is always the same
    [[nodiscard]] Optional<i64> distance(const Inst* a, const Inst* b, bool start = false, bool loose = false) const {
        if (a == b) return 0;
        Parts d;
        take_apart(a, 1, start, loose, d), take_apart(b, -1, start, loose, d);
        if (any_of(d.parts, [](const Parts::Part& p) { return p.times != 0; })) return {};
        return d.more;
    }
    // Is `a` the address of the byte before the one at `address_`? What only holds when no counter wraps is tested before the loop
    bool is_beside(Inst* a, bool in_loop) {
        for (bool loose : {false, true}) {
            if (distance(address_, a, !in_loop, loose) != 1) continue;
            i64 step = 0;
            if (in_loop && (!linear(a, step) || step != 1)) return false;
            if (loose) beside_.push_back({a, in_loop});
            return true;
        }
        return false;
    }
    // Has nothing been written since `load` when the loop begins?
    [[nodiscard]] bool still_there(const Inst* load) const {
        Vec<const Block*> todo{outside_[0]}, seen;
        while (!todo.empty()) {
            const Block* b = todo.back();
            todo.pop_back();
            if (contains(seen, b)) continue;
            if (seen.push_back(b), seen.size() > 8) return false;
            usize k = b->insts.size();
            for (; k && b->insts[k - 1] != load; --k)
                if (Op op = b->insts[k - 1]->op; !is_pure(op) && op != Op::Load && op != Op::Phi && !is_terminator(op)) return false;
            if (!k) todo.insert(todo.end(), b->preds.begin(), b->preds.end());
        }
        return true;
    }
    // Does this phi hold the byte that the round before was the first to read?
    bool carries(const Inst* p) {
        const Inst* first = p->ops[pre_];
        if (first->op != Op::Load || first->mem != Ty::I8) return false;
        for (usize k = 0; k < p->ops.size(); ++k) {
            const Inst* i = p->ops[k];
            if (k != pre_ && (i->op != Op::Load || i->mem != Ty::I8 || i->mem_signed != first->mem_signed || distance(i->ops[0], address_) != 0))
                return false;
        }
        return still_there(first) && is_beside(first->ops[0], false);
    }

    Vec<i32> slot_;
    Vec<u8> needs_; // by slot: which of the two bytes decide about it
    [[nodiscard]] u8 needs(const Inst* x) const { return x->is_const() || !inside(x->block) ? 0 : needs_[slot_[x->id]]; }
    // Finds out where the two bytes are and what depends on them. Every round that goes on has to read a new one
    bool find_bytes() {
        carried_.clear(), tallies_.clear(), beside_.clear();
        for (const Counter& c : counters_) needs_[slot_[c.phi->id]] = 0;
        for (Inst* p : others_) {
            bool before = carries(p);
            needs_[slot_[p->id]] = before ? Before : 0;
            if (before) carried_.push_back(p);
            else tallies_.push_back({p});
        }
        if (tallies_.size() > max_tallies) return false;
        bool read = false;
        u8 decided = 0, ways = 0; // what the loop has looked at so far, and on what it depends which way a round takes
        for (const Block* b : body_) {
            for (const Inst* i : b->insts) {
                if (i->op == Op::Phi && b == h_) continue;
                u8& n = needs_[slot_[i->id]] = 0;
                if (const ConstantTable* t = i->op == Op::Load ? table(i) : nullptr) {
                    n = needs(t->index);
                    continue;
                }
                if (i->op == Op::Load) {
                    if (i->mem != Ty::I8) continue;
                    bool always = dominates_all(b, latches_);
                    if (distance(i->ops[0], address_) == 0) n = Byte, read |= always;
                    else if (always && (!decided || !carried_.empty()) && is_beside(i->ops[0], true)) n = Before;
                    continue;
                }
                for (const Inst* o : i->ops) n |= needs(o);
                if (i->op == Op::Phi) n |= ways;
            }
            if (b->succs.size() < 2) continue;
            const u8 by = needs(b->terminator()->ops[0]);
            decided |= by;
            if (std::ranges::count_if(b->succs, [&](const Block* x) { return inside(x); }) > 1) ways |= by;
        }
        for (Tally& t : tallies_) {
            u8 by = latches_.size() > 1 ? ways : 0;
            for (usize k = 0; k < t.phi->ops.size(); ++k)
                if (k != pre_) by |= needs(t.phi->ops[k]);
            if (by == Both || (t.phi->ty != Ty::I32 && t.phi->ty != Ty::I64)) return false;
            t.side = by == Before ? Before : Byte;
        }
        return read;
    }

    // The round that follow() walks through: the byte on `side_` is `byte_`, and it is the keys that are set in `same_`
    Vec<Known> known_;
    Vec<u32> ways_; // by place: to which successors of the block the round may go
    Side side_ = Byte;
    u32 byte_ = 0, same_ = 0;
    [[nodiscard]] Known at(const Inst* x) const {
        if (x->is_const()) return {nullptr, x->imm};
        return inside(x->block) ? known_[slot_[x->id]] : Known{x, 0};
    }
    [[nodiscard]] bool goes(const Block* from, const Block* to) const {
        for (usize k = 0; k < from->succs.size(); ++k)
            if (from->succs[k] == to && ways_[in_[from->id] - 1] >> k & 1) return true;
        return false;
    }
    // What a phi gets, when that is the same on all ways that the round may take
    [[nodiscard]] Optional<Known> joined(const Inst* phi, const Block* b) const {
        Optional<Known> r;
        for (usize k = 0; k < b->preds.size(); ++k) {
            if (!inside(b->preds[k]) || !goes(b->preds[k], b)) continue;
            Known x = at(phi->ops[k]);
            if (r && !(*r == x)) return {};
            r = x;
        }
        return r;
    }
    // Is the byte the key?
    Optional<bool> equals_key(const Inst* i, Known a, Known b) {
        if (!a.base) swap(a, b);
        if (!a.base || b.base || a.off || a.base->ty != Ty::I32 || inside(a.base->block)) return {};
        usize k = 0;
        while (k < keys_.size() && keys_[k].value != a.base) ++k;
        if (k == max_keys) return {};
        if (k == keys_.size()) keys_.push_back({a.base});
        keys_[k].plain &= b.off == i64(byte_), keys_[k].sign &= b.off == i64(i8(byte_));
        return (same_ >> k & 1) == (i->op == Op::Eq);
    }
    Known value(const Inst* i) {
        const Known no{i, 0};
        auto number = [&](i64 x) { return Known{nullptr, const_imm(i->ty, x)}; };
        if (i->ty != Ty::I32 && i->ty != Ty::I64) return no;
        if (const ConstantTable* t = i->op == Op::Load ? table(i) : nullptr) {
            i64 r = 0;
            Known x = at(t->index);
            return !x.base && t->read(x.off, r) ? number(r) : no;
        }
        if (i->op == Op::Load || (i->op == Op::Phi && i->block == h_)) {
            if (needs(i) != side_) return no;
            return number((i->op == Op::Load ? i : i->ops[pre_])->mem_signed ? i64(i8(byte_)) : i64(byte_));
        }
        if (i->op == Op::Phi) return joined(i, i->block).value_or(no);
        if (i->op == Op::Select) {
            Known c = at(i->ops[0]), x = at(i->ops[1]), y = at(i->ops[2]);
            return !c.base ? c.off ? x : y : x == y ? x : no;
        }
        if (!is_int_alu(i->op) && i->op != Op::Mul) return no;
        Known a = at(i->ops[0]);
        if (i->ops.size() == 1) return a.base ? no : number(fold_int_unary(i->op, a.off));
        Known b = at(i->ops[1]);
        if (!a.base && !b.base) {
            i64 r = 0;
            return fold_int_binary(i->op, a.off, b.off, i->ops[0]->ty == Ty::I64, r) ? number(r) : no;
        }
        if (i->op == Op::Eq || i->op == Op::Ne) {
            Optional<bool> r = equals_key(i, a, b);
            return r ? number(*r) : no;
        }
        if (i->op == Op::Sub && !b.base) return {a.base, const_imm(i->ty, a.off - b.off)};
        if (a.base && b.base) return no;
        const Known& n = a.base ? b : a;
        const Known& x = a.base ? a : b;
        if (i->op == Op::Add) return {x.base, const_imm(i->ty, a.off + b.off)};
        if (i->op == Op::And && !n.off) return number(0);
        if (i->op == Op::Or && !n.off) return x;
        bool yes_no = n.off == 1 && is_boolean(i->ops[a.base ? 0 : 1]);
        if (yes_no && i->op == Op::And) return x;
        if (yes_no && i->op == Op::Or) return number(1);
        return no;
    }

    // Is `c` sure to be `want` for this byte, or as long as the limits hold? What it says is up to the whole condition that it is
    // a part of
    bool holds(Inst* c, bool want, const Inst* whole) {
        if (Known x = at(c); !x.base) return (x.off != 0) == want;
        if (inside(c->block) && c->ops.size() == 2) {
            Inst *a = c->ops[0], *b = c->ops[1];
            auto part = [&](Inst* x, bool y) { return holds(x, y, whole == c ? x : whole); };
            if ((c->op == Op::And || c->op == Op::Or) && is_boolean(a) && is_boolean(b)) {
                if ((c->op == Op::And) == want) return part(a, want) && part(b, want);
                if (!at(a).base || !at(b).base) return holds(!at(a).base ? b : a, want, whole);
            }
            if ((c->op == Op::Eq || c->op == Op::Ne) && b->is_const(0) && is_boolean(a)) return part(a, (c->op == Op::Ne) == want);
        }
        const u8 by = needs(whole);
        if (by == (side_ ^ Both)) return true; // the walk with the other byte finds out
        return limit(c, want) || (by == Both && shared(whole, want));
    }
    bool shared_done_ = false;
    bool shared(const Inst* c, bool want) {
        usize k = 0;
        while (k < shared_.size() && (shared_[k].cond != c || shared_[k].want != want)) ++k;
        if (shared_done_) return k < shared_.size() && shared_[k].side != side_;
        if (k == max_unsure) return false;
        if (k == shared_.size()) shared_.push_back({c, want});
        shared_[k].open[side_ == Before][std::bit_width(same_)].add(byte_);
        return true;
    }

    // Unsure: it depends on more than the byte, such as the one after it
    enum class Round : u8 { Unsure, Stops, GoesOn };
    Round follow(Side side, u32 v, u32 same) {
        side_ = side, byte_ = v, same_ = same;
        ways_.assign(body_.size(), 0);
        bool on = false;
        for (usize n = 0; n < body_.size(); ++n) {
            const Block* b = body_[n];
            if (n && !any_of(b->preds, [&](const Block* p) { return inside(p) && goes(p, b); })) continue;
            for (const Inst* i : b->insts) {
                if (is_terminator(i->op)) break;
                known_[slot_[i->id]] = value(i);
            }
            const Inst* t = b->terminator();
            u32 in = 0, all = u32((u64{1} << b->succs.size()) - 1);
            for (usize k = 0; k < b->succs.size(); ++k) in |= u32(inside(b->succs[k])) << k;
            if (t->op != Op::Br) {
                if (Known c = at(t->ops[0]); !c.base) {
                    in &= 1u << (t->op == Op::Switch ? switch_succ(f_, t, c.off) : c.off ? 0 : 1);
                    if (!in) return Round::Stops;
                } else if (in != all && (t->op == Op::Switch ? needs(t->ops[0]) != (side ^ Both) : !holds(t->ops[0], in & 1, t->ops[0]))) {
                    return Round::Unsure;
                }
            }
            if (!in) return Round::Stops;
            ways_[n] = in;
            on |= goes(b, h_);
        }
        return on ? Round::GoesOn : Round::Stops;
    }
    // What this byte does to the tallies that it decides about
    bool tally() {
        for (Tally& t : tallies_) {
            if (t.side != side_) continue;
            Optional<Known> n = joined(t.phi, h_);
            if (!n) return false;
            if (*n == Known{t.phi, 0}) continue;
            i64 step = 0;
            if (n->base == t.phi) {
                if (t.to || (t.each && t.each != n->off) || !popcnt_) return false;
                t.each = n->off;
            } else {
                if (t.each || (t.to ? !(*t.to == *n) : n->base && !linear(const_cast<Inst*>(n->base), step))) return false;
                t.to = n;
            }
            t.hits[std::bit_width(same_)].add(byte_);
        }
        return true;
    }

    // `for (..) if (!isdigit(*p)) return 0; return 1;` leaves the loop in two ways, so it is meant to get to the end. But
    // `while (isdigit(*p)) p++;` is over after a few digits, and the loop itself is the fastest for them
    bool checks_ = false;
    [[nodiscard]] bool ends_differ() const {
        const Block *end = nullptr, *by = nullptr;
        for (const Block* b : body_)
            for (const Block* s : b->succs) {
                if (inside(s)) continue;
                const Block* from = b;
                for (int steps = 0; steps < 8 && s->insts.size() == 1 && s->succs.size() == 1; ++steps) from = s, s = s->succs[0];
                if (!end) end = s, by = from;
                if (s != end) return true;
                for (const Inst* p : s->phis()) {
                    const Inst *x = p->ops[pred_index(s, by)], *y = p->ops[pred_index(s, from)];
                    if (x != y && (x->is_const() || y->is_const()) && !same_value(x, y)) return true;
                }
            }
        return false;
    }

    bool match() {
        usize n = 0;
        Vec<Inst*> addresses;
        tables_.clear();
        for (const Block* b : body_) {
            if ((n += b->insts.size()) > max_insts || b->succs.size() > max_ways) return false;
            if (b != h_ && any_of(b->preds, [&](const Block* p) { return p->rpo >= b->rpo; })) return false; // a loop in it
            for (const Inst* i : b->insts) {
                if (i->op == Op::Load) {
                    if (ConstantTable t; t.of(m_, f_, i)) tables_.push_back({i, t});
                    else if (i->mem == Ty::I8 && !any_of(addresses, [&](const Inst* a) { return distance(a, i->ops[0]) == 0; }))
                        addresses.push_back(i->ops[0]);
                } else if (!is_pure(i->op) && i->op != Op::Phi && i->op != Op::Br && i->op != Op::CondBr && i->op != Op::Switch) {
                    return false;
                }
            }
        }
        if (addresses.empty() || addresses.size() > 4) return false;
        checks_ = ends_differ();
        find_counters();
        if (others_.size() > max_tallies + 2) return false;
        pre_ = pred_index(h_, outside_[0]);
        if (slot_.size() < usize(f_.next_id)) slot_.resize(usize(f_.next_id));
        i32 at = 0;
        for (const Block* b : body_)
            for (const Inst* i : b->insts) slot_[i->id] = at++;
        known_.assign(usize(at), {}), needs_.assign(usize(at), 0);
        return any_of(addresses, [&](Inst* a) { return address_ = a, explore(); });
    }
    bool explore() {
        i64 step = 0;
        limits_.clear(), widened_.clear(), keys_.clear(), shared_.clear();
        shared_done_ = false;
        if (address_->ty != Ty::I64 || !linear(address_, step) || step != 1 || !find_bytes()) return false;
        ByteSet stops[2][1 + max_keys];
        usize keys[2] = {};
        const bool two = std::ranges::count(needs_, u8(Before)) != 0;
        for (Side side : {Byte, Before}) {
            if (side == Before && !two) break;
            ByteSet* stop = stops[side == Before];
            usize unsure = 0;
            for (usize s = 0; s <= keys_.size(); ++s)
                for (u32 v = 0; v < 256; ++v) {
                    Round r = follow(side, v, s ? 1u << (s - 1) : 0);
                    if (r == Round::GoesOn && !tally()) return false;
                    if (r != Round::GoesOn) stop[s].add(v);
                    if (!s && r == Round::Unsure && ++unsure > max_unsure) return false;
                    // Too many of them stop, unless only 0 goes on
                    if (!s && keys_.empty() && stop[0].size() > 128 && v < 255 && (stop[0].has(0) || stop[0].size() != v) && !checks_) return false;
                }
            keys[side == Before] = keys_.size();
        }
        return settle(stops, keys) && worth() && equal_keys();
    }
    // Puts together what the walks with the two bytes have found out
    bool settle(ByteSet (&stops)[2][1 + max_keys], const usize (&keys)[2]) {
        // A key that a walk has not met is a byte like others
        auto fill = [&](ByteSet* sets, Side side) {
            for (usize s = keys[side == Before] + 1; s <= keys_.size(); ++s) sets[s] = sets[0];
        };
        fill(stops[0], Byte), fill(stops[1], Before);
        for (Tally& t : tallies_) fill(t.hits, t.side);
        for (Shared& c : shared_) {
            usize n[2] = {};
            for (Side side : {Byte, Before}) {
                fill(c.open[side == Before], side);
                for (usize s = 0; s <= keys_.size(); ++s) n[side == Before] += min<usize>(c.open[side == Before][s].size(), s ? 1 : 256);
            }
            const bool before = n[1] < n[0];
            if (n[before] > max_unsure) return false;
            c.side = before ? Before : Byte;
            for (usize s = 0; s <= keys_.size(); ++s) stops[before][s] = stops[before][s] | c.open[before][s];
        }
        for (usize s = 0; s <= max_keys; ++s) stops_[s] = s <= keys_.size() ? stops[0][s] | stops[1][s] : ByteSet{};
        shared_done_ = true;
        back_ = any_of(tallies_, [](const Tally& t) { return t.side == Before && t.used(); });
        for (usize s = 0; s <= keys_.size(); ++s) back_ |= !stops[1][s].none();
        return true;
    }
    // Several keys may be the same byte. The vector loop stops when one of them says so, and tallies must not depend on it
    bool equal_keys() {
        for (u32 same = 3; same < 1u << keys_.size(); ++same) {
            if (std::has_single_bit(same)) continue;
            ByteSet stops = stops_[0];
            for (usize k = 0; k < keys_.size(); ++k)
                if (same >> k & 1) stops = stops | stops_[1 + k];
            for (Side side : {Byte, Before})
                for (u32 v = 0; v < 256; ++v) {
                    if (stops.has(v)) continue;
                    if (follow(side, v, same) != Round::GoesOn) return false;
                    for (const Tally& t : tallies_) {
                        const Known hit = t.to ? *t.to : Known{t.phi, t.each}, miss{t.phi, 0};
                        if (t.side == side && joined(t.phi, h_) != (t.hits[0].has(v) ? hit : miss)) return false;
                    }
                }
        }
        return true;
    }

    bool worth() {
        bool counts = false, any_stop = false;
        for (usize s = 0; s <= keys_.size(); ++s) any_stop |= !stops_[s].none();
        for (const Tally& t : tallies_) counts |= t.used();
        if (!any_stop && !counts) return false;
        if (!any_stop && limits_.empty()) return false;
        for (const Key& k : keys_)
            if (!k.plain && !k.sign) return false;
        if (ByteSet on = ~stops_[0]; on.size() < 128 && !(on.size() == 1 && on.has(0)) && !checks_) return false;
        // Only one key may decide about more than a stop
        if (keys_.size() > 1) {
            for (usize s = 1; s <= keys_.size(); ++s) {
                if (!(stops_[0] & ~stops_[s]).none()) return false;
                for (const Tally& t : tallies_)
                    if (!(t.hits[s] & ~stops_[s]).with(t.hits[0] & ~stops_[s], [](u64 a, u64 b) { return a ^ b; }).none()) return false;
            }
        }
        int steps = 0;
        auto add = [&](const ByteSet& s) { steps += s.none() || s.all() ? 0 : ByteTest(s, width_ == 32).steps; };
        add(stops_[0]);
        for (const Tally& t : tallies_) add(t.hits[0]);
        for (usize s = 1; s <= keys_.size(); ++s) {
            if (!(stops_[s] == stops_[0])) add(stops_[s]);
            for (const Tally& t : tallies_)
                if (!(t.hits[s] == t.hits[0])) add(t.hits[s]);
        }
        return steps <= max_steps;
    }

    // A vector whose sign bits, turned around when `flip` is set, say which of the bytes are meant. Without `v` it is all of
    // them (flip) or none
    struct Mask {
        Inst* v = nullptr;
        bool flip = false;
    };
    Block *g_ = nullptr, *v_ = nullptr;
    Inst* x_ = nullptr;
    Vec<Pair<i64, Inst*>> splats_;
    Vec<Inst*> key_splats_, key_eq_;
    Inst* splat(i64 byte) {
        for (auto& [b, s] : splats_)
            if (b == byte) return s;
        Inst* s = ib_.before_terminator(g_).make(Op::Splat, vt_, {ib_.entry_const(Ty::I32, i64(u32(byte & 0xFF) * 0x01010101u))});
        s->mem = Ty::I32;
        splats_.push_back({byte, s});
        return s;
    }
    Inst* lanes(Op op, Inst* a, Inst* b) {
        Inst* i = ib_.before_terminator(v_).make(op, vt_, {a, b});
        i->mem = Ty::I8;
        return i;
    }
    Inst* vop(i64 enc, Inst* a, Inst* b) {
        Inst* i = ib_.before_terminator(v_).make(Op::VOp, vt_, {a, b});
        i->imm = enc | (width_ == 32 ? vop_l256 | vop_d256 | vop_x256 | vop_y256 : 0);
        return i;
    }
    Mask both(Mask a, Mask b) {
        if (!a.v) return a.flip ? b : a;
        if (!b.v) return b.flip ? a : b;
        if (a.flip && b.flip) return {lanes(Op::Or, a.v, b.v), true};
        if (!a.flip && !b.flip) return {lanes(Op::And, a.v, b.v), false};
        return {a.flip ? vop(0xDF, a.v, b.v) : vop(0xDF, b.v, a.v), false};
    }
    static Mask turned(Mask a) { return {a.v, !a.flip}; }
    Mask either(Mask a, Mask b) { return turned(both(turned(a), turned(b))); }
    Mask member(const ByteSet& s) {
        if (s.none() || s.all()) return {nullptr, s.all()};
        ByteTest t(s, width_ == 32);
        if (t.tables) {
            auto table = [&](const u8* bytes) { return local_vconst(f_, g_, bytes, 32, vt_, Ty::I8); };
            constexpr i64 pshufb = 1 << vop_map_shift;
            Inst* nibble = splat(0x0F);
            Inst* high = ib_.before_terminator(v_).make(Op::Shr, vt_, {x_, ib_.entry_const(Ty::I32, 4)});
            high->mem = Ty::I16;
            Inst* l = vop(pshufb, table(t.low), lanes(Op::And, x_, nibble));
            Inst* h = vop(pshufb, table(t.high), lanes(Op::And, high, nibble));
            return {lanes(Op::Eq, lanes(Op::And, l, h), splat(0)), true};
        }
        Inst* r = nullptr;
        for (const ByteTest::Span& a : t.spans) {
            Inst* x = a.bit ? lanes(Op::Or, x_, splat(a.bit)) : x_;
            Inst* m = a.lo == a.hi              ? lanes(Op::Eq, x, splat(a.lo))
                : a.lo == 0x80 && a.hi == 0xFF ? x
                : a.hi == 0x7F                 ? lanes(Op::Sgt, x, splat((a.lo - 1) & 0xFF))
                : a.lo == 0x80                 ? lanes(Op::Sgt, splat(a.hi + 1), x)
                    : lanes(Op::Sgt, lanes(Op::Add, x, splat(0x7F - a.hi & 0xFF)), splat(0x7E - (a.hi - a.lo) & 0xFF));
            r = r ? lanes(Op::Or, r, m) : m;
        }
        return {r, t.flip};
    }
    // The bytes of sets[0], and for a byte that is key k those of sets[1 + k] instead. Bytes that are in `free` in the same
    // way may be told wrong
    Mask chosen(const ByteSet* sets, const ByteSet* free) {
        const ByteSet& a = sets[0];
        Mask r = member(a);
        for (usize k = 0; k < keys_.size(); ++k) {
            ByteSet b = sets[1 + k] | free[1 + k];
            if ((a | free[1 + k]) == b) continue;
            Mask eq{key_eq_[k], false};
            if (!(a & ~b).none()) r = both(r, turned(eq));
            r = either(r, both(eq, member(b)));
        }
        return r;
    }
    Inst* bits(IRBuilder& vb, Mask m, Inst* valid) {
        Inst* every = ib_.entry_const(Ty::I32, width_ == 32 ? -1 : 0xFFFF);
        if (!m.v) return vb.make(Op::And, Ty::I32, {valid, m.flip ? every : ib_.entry_const(Ty::I32, 0)});
        Inst* b = vb.make(Op::VToInt, Ty::I32, {m.v});
        b->imm = i64(VToIntKind::MoveMaskB);
        if (m.flip) b = vb.make(Op::Xor, Ty::I32, {b, every});
        return vb.make(Op::And, Ty::I32, {b, valid});
    }

    // For how many rounds the limits hold, or fewer. That is below 2^32 when one of them has 32 bits
    bool few_rounds_ = false;
    Inst* sure_rounds(IRBuilder& pb) {
        few_rounds_ = !widened_.empty();
        Inst* n = nullptr;
        auto at_most = [&](Inst* r) { n = n ? pb.select(pb.cmp(Op::Ult, r, n), r, n) : r; };
        for (const Limit& l : limits_) {
            Sides s;
            sides(l, s);
            Inst *x = at_start(pb, s.x), *y = at_start(pb, s.y);
            Inst* r = pb.make(Op::Sub, x->ty, s.step > 0 ? InitList<Inst*>{y, x} : InitList<Inst*>{x, y});
            if (s.op != Op::Ne) r = pb.select(pb.cmp(s.op, x, y), r, pb.entry_const(x->ty, 0));
            few_rounds_ |= x->ty == Ty::I32;
            at_most(x->ty == Ty::I32 ? pb.make(Op::ZExt, Ty::I64, {r}) : r);
        }
        for (Inst* w : widened_) { // as long as the narrow counter does not wrap
            i64 step = 0;
            linear(w->ops[0], step);
            Inst* x = at_start(pb, w);
            bool sign = w->op == Op::SExt;
            at_most(step > 0 ? pb.make(Op::Sub, Ty::I64, {pb.entry_const(Ty::I64, sign ? INT32_MAX : i64{UINT32_MAX}), x})
                        : sign ? pb.make(Op::Add, Ty::I64, {x, pb.entry_const(Ty::I64, i64{1} << 31)}) : x);
        }
        return n;
    }

    // What one block of bytes says: at which ones the vector loop stops, and which rounds change each tally. A round has the
    // place of the byte that it is the first to read
    struct Seen {
        Block* at;
        Inst *block, *stops;
        Vec<Inst*> hits, before;
    };
    // `at` ends in a jump and reads the bytes at `block`, of which those count that are set in `valid`. `before` is what each
    // tally has so far
    Seen look(Block* at, Inst* block, Inst* valid, const Vec<Inst*>& before) {
        v_ = at;
        IRBuilder b = ib_.before_terminator(at);
        auto read = [&](Inst* from) {
            x_ = b.load(vt_, vt_, from);
            key_eq_.clear();
            for (Inst* k : key_splats_) key_eq_.push_back(lanes(Op::Eq, x_, k));
        };
        auto next = [&](Inst* m) { // the rounds after these; the last one is seen in the next block, too
            m = b.make(Op::Shl, Ty::I32, {m, ib_.entry_const(Ty::I32, 1)});
            return width_ == 32 ? m : b.make(Op::And, Ty::I32, {m, ib_.entry_const(Ty::I32, 0xFFFF)});
        };
        const ByteSet nothing[1 + max_keys];
        const bool first = at == g_;
        bool any_stop = false;
        for (usize s = 0; s <= keys_.size(); ++s) any_stop |= !stops_[s].none();
        read(block);
        Seen r{at, block, any_stop ? bits(b, chosen(stops_, nothing), valid) : nullptr, Vec<Inst*>(tallies_.size(), nullptr), before};
        for (Side side : {Byte, Before})
            for (usize k = 0; k < tallies_.size(); ++k) {
                const Tally& t = tallies_[k];
                if (!t.used() || t.side != side) continue;
                if (side == Before && !first && x_->ops[0] == block) read(b.offset(block, -1));
                Inst* own = side == Byte && first && back_ ? next(valid) : valid;
                r.hits[k] = bits(b, chosen(t.hits, stops_), own);
                if (side == Before && first) r.hits[k] = next(r.hits[k]);
            }
        return r;
    }
    // Does the tally become something that is different in each round?
    bool moves(const Tally& t) {
        i64 step = 0;
        return t.to && t.to->base && linear(const_cast<Inst*>(t.to->base), step) && step;
    }
    // While the vector loop runs, a tally is a sum, or whether there was a hit, or at which byte the last one was
    Inst* begin(const Tally& t) { return t.to ? ib_.entry_const(moves(t) ? Ty::I64 : Ty::I32, 0) : t.phi->ops[pre_]; }
    Inst* with_hits(IRBuilder& b, const Tally& t, Inst* hits, Inst* before, Inst* block) {
        const Ty ty = t.phi->ty, bits = hits->ty;
        auto none = [&](Inst* x) { return x->is_const(0); };
        if (moves(t)) {
            Inst* top = b.make(Op::Xor, bits, {b.make(Op::Clz, bits, {hits}), b.entry_const(bits, bits == Ty::I64 ? 63 : 31)});
            if (bits == Ty::I32) top = b.make(Op::ZExt, Ty::I64, {top});
            return b.select(b.cmp(Op::Ne, hits, b.entry_const(bits, 0)), b.make(Op::Add, Ty::I64, {block, top}), before);
        }
        if (t.to) {
            if (none(before)) return hits;
            return b.make(Op::Or, bits, {hits, before->ty == bits ? before : b.make(Op::ZExt, bits, {before})});
        }
        Inst* n = b.make(Op::Popcnt, bits, {hits});
        if (bits != ty) n = b.make(ty == Ty::I64 ? Op::ZExt : Op::Trunc, ty, {n});
        if (t.each != 1) n = b.make(Op::Mul, ty, {n, b.entry_const(ty, t.each)});
        return none(before) ? n : b.make(Op::Add, ty, {before, n});
    }

    void transform() {
        Block* pre_block = dedicated_preheader(f_, h_, outside_[0]);
        pre_ = pred_index(h_, pre_block);
        // Before the loop `h_`: the first block of bytes in `g`, the other ones in `v`, and what comes after each in `gn`, `vn`
        Block *g = f_.new_block(), *gn = f_.new_block(), *v = f_.new_block(), *vn = f_.new_block(), *stop = f_.new_block();
        g_ = g, splats_.clear(), key_splats_.clear();
        auto c64 = [&](i64 k) { return ib_.entry_const(Ty::I64, k); };
        auto c32 = [&](i64 k) { return ib_.entry_const(Ty::I32, k); };

        IRBuilder pb = ib_.before_terminator(pre_block);
        Inst* a0 = at_start(pb, address_);
        Inst* rounds = sure_rounds(pb);
        Inst* go = rounds ? pb.cmp(Op::Uge, rounds, c64(least_rounds)) : nullptr;
        auto need = [&](Inst* c) { go = go ? pb.make(Op::And, Ty::I32, {go, c}) : c; };
        for (const Beside& b : beside_)
            need(pb.cmp(Op::Eq, b.in_loop ? at_start(pb, b.address) : b.address, pb.offset(a0, -1)));
        for (usize k = 0; k < keys_.size(); ++k) {
            const ByteSet& there = stops_[1 + k];
            bool exact = !(stops_[0] & ~there).none();
            for (const Tally& t : tallies_) exact |= !((t.hits[0] | there) == (t.hits[1 + k] | there));
            if (!exact) continue; // when the key is no byte, the vector loop only stops too early
            Inst* key = const_cast<Inst*>(keys_[k].value);
            need(pb.cmp(Op::Eq, pb.make(keys_[k].plain ? Op::ZExt8 : Op::SExt8, Ty::I32, {key}), key));
        }
        pre_block->take_last();
        if (go) IRBuilder(f_, pre_block).end(go, g, h_);
        else IRBuilder(f_, pre_block).end(nullptr, g);
        g->preds = {pre_block};

        IRBuilder(f_, g).end(nullptr, gn), IRBuilder(f_, v).end(nullptr, vn);
        IRBuilder gb = ib_.before_terminator(g);
        Inst* end = nullptr;
        if (rounds) {
            end = gb.make(Op::Add, Ty::I64, {a0, rounds});
            if (!few_rounds_) end = gb.select(gb.cmp(Op::Ult, end, a0), c64(-1), end);
        }
        for (const Key& k : keys_) {
            Inst* low = gb.make(Op::And, Ty::I32, {const_cast<Inst*>(k.value), c32(0xFF)});
            Inst* s = gb.make(Op::Splat, vt_, {gb.make(Op::Mul, Ty::I32, {low, c32(0x01010101)})});
            s->mem = Ty::I32;
            key_splats_.push_back(s);
        }
        Vec<Inst*> sums;
        for (const Tally& t : tallies_) sums.push_back(t.used() ? begin(t) : nullptr);
        Inst* matters = back_ ? gb.offset(a0, -1) : a0; // the first byte that does
        Inst* skipped = gb.make(Op::And, Ty::I32, {gb.make(Op::Trunc, Ty::I32, {matters}), c32(width_ - 1)});
        Seen first = look(g, gb.make(Op::And, Ty::I64, {matters, c64(-width_)}), gb.make(Op::Shl, Ty::I32, {c32(-1), skipped}), sums);

        IRBuilder top = ib_.at_index(v, 0);
        Inst* block = top.make(Op::Phi, Ty::I64);
        for (Inst*& x : sums)
            if (x) x = top.make(Op::Phi, x->ty);
        Seen again = look(v, block, c32(-1), sums);

        stop->preds.clear();
        Vec<const Seen*> from; // which of the two each edge to `stop` comes from
        auto finish = [&](const Seen& s, Block* next) {
            s.at->take_last();
            IRBuilder b(f_, s.at);
            if (s.stops) {
                b.end(b.cmp(Op::Ne, s.stops, c32(0)), stop, next);
                stop->preds.push_back(s.at), from.push_back(&s);
            } else {
                b.end(nullptr, next);
            }
            next->preds = {s.at};
            IRBuilder nb(f_, next);
            Inst* after = nb.make(Op::Add, Ty::I64, {s.block, c64(width_)});
            for (usize k = 0; k < sums.size(); ++k)
                if (sums[k]) add_operand(sums[k], with_hits(nb, tallies_[k], s.hits[k], s.before[k], s.block));
            add_operand(block, after);
            if (end) {
                nb.end(nb.cmp(Op::Ult, after, end), v, stop);
                stop->preds.push_back(next), from.push_back(&s);
            } else {
                nb.end(nullptr, v);
            }
        };
        finish(first, gn), finish(again, vn);
        v->preds = {gn, vn};

        IRBuilder sb(f_, stop);
        auto join = [&](Ty ty, auto part) -> Inst* {
            Inst* p = sb.make(Op::Phi, ty);
            for (const Seen* s : from) add_operand(p, part(*s));
            return p;
        };
        Inst* last = join(Ty::I64, [](const Seen& s) { return s.block; });
        Inst* stops = first.stops ? join(Ty::I32, [](const Seen& s) { return s.stops; }) : nullptr;
        Vec<Inst*> hits(tallies_.size(), nullptr), before(tallies_.size(), nullptr);
        for (usize k = 0; k < tallies_.size(); ++k) {
            if (!sums[k]) continue;
            hits[k] = join(Ty::I32, [&](const Seen& s) { return s.hits[k]; });
            before[k] = join(sums[k]->ty, [&](const Seen& s) { return s.before[k]; });
        }
        // The byte that the loop itself goes on with: the first one that its next round reads
        Inst* pos = c64(width_);
        if (stops) {
            Inst* bit = width_ == 32 || !end ? stops : sb.make(Op::Or, Ty::I32, {stops, c32(1 << 16)});
            Inst* n = sb.make(Op::Ctz, Ty::I32, {bit});
            n->imm = 1; // 32 when none is set
            pos = sb.make(Op::ZExt, Ty::I64, {n});
        }
        Inst* there = sb.make(Op::Add, Ty::I64, {last, pos});
        if (end) there = sb.select(sb.cmp(Op::Ult, there, end), there, end);
        if (back_) there = sb.select(sb.cmp(Op::Ult, there, a0), a0, there);
        // What begins as `start` and moves by `step` is in the round that is the first to read the byte at `at`
        auto moved = [&](Inst* start, i64 step, Inst* at) -> Inst* {
            if (!step) return start;
            if (step == 1 && start->ty == Ty::I64) {
                auto [base, off] = base_offset(a0);
                if (base == start) return sb.offset(at, -off);
                for (int s = 0; s < 2; ++s)
                    if (a0->op == Op::Add && a0->ops[s] == start) return sb.make(Op::Sub, Ty::I64, {at, a0->ops[1 - s]});
            }
            Inst* n = sb.make(Op::Sub, Ty::I64, {at, a0});
            if (start->ty != Ty::I64) n = sb.make(Op::Trunc, Ty::I32, {n});
            if (step == -1) return sb.make(Op::Sub, start->ty, {start, n});
            if (step != 1) n = sb.make(Op::Mul, start->ty, {n, sb.entry_const(start->ty, step)});
            return sb.make(Op::Add, start->ty, {start, n});
        };
        Inst* below = nullptr; // the rounds in this block that are done
        auto total = [&](usize k) -> Inst* {
            const Tally& t = tallies_[k];
            if (!below) {
                Inst* bytes = sb.make(Op::Sub, Ty::I64, {there, last});
                below = sb.make(Op::Sub, Ty::I64, {sb.make(Op::Shl, Ty::I64, {c64(1), bytes}), c64(1)});
            }
            Inst* sum = with_hits(sb, t, sb.make(Op::And, Ty::I64, {sb.make(Op::ZExt, Ty::I64, {hits[k]}), below}), before[k], last);
            if (!t.to) return sum;
            Inst* to = t.to->base ? at_start(sb, const_cast<Inst*>(t.to->base)) : nullptr;
            i64 step = 0;
            if (to) linear(const_cast<Inst*>(t.to->base), step), to = moved(to, step, sum);
            Inst* off = sb.entry_const(t.phi->ty, t.to->off);
            to = !to ? off : t.to->off ? sb.make(Op::Add, t.phi->ty, {to, off}) : to;
            return sb.select(sb.cmp(Op::Ne, sum, sb.entry_const(sum->ty, 0)), to, t.phi->ops[pre_]);
        };
        Vec<Inst*> now;
        for (Inst* p : h_->phis()) {
            Inst* r = p->ops[pre_];
            for (const Counter& c : counters_)
                if (c.phi == p) r = moved(r, c.step, there);
            for (usize k = 0; k < tallies_.size(); ++k)
                if (tallies_[k].phi == p && sums[k]) r = total(k);
            if (contains(carried_, p)) r = sb.load(p->ty, Ty::I8, sb.offset(there, -1), r->mem_signed);
            now.push_back(r);
        }
        sb.end(nullptr, h_);
        usize k = 0;
        if (go) {
            h_->preds.push_back(stop);
            for (Inst* p : h_->phis()) add_operand(p, now[k++]);
        } else {
            h_->preds.replace(pre_block, stop);
            for (Inst* p : h_->phis()) set_operand(p, pre_, now[k++]);
        }
        h_->few_rounds = true;
        split_loop_count(f_, g, v, stop, h_, width_);
    }
};

}

bool scan_bytes(const Module& m, Function& f, bool avx2, bool popcnt) {
    if constexpr (!target_has_x86_vector_ops) return false;
    return ByteScan(m, f, avx2, popcnt).run();
}

}
