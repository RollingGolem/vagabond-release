// MIT License, see LICENSE
// Numbers in a loop that change by the same amount in each round: an index, a pointer, the addresses that are made from them.
// The loop has one block, or two of which each leads to the other.

#pragma once
#include "ir/builder.h"
#include "ir/cfg.h"
#include "ir/util.h"

namespace Ftl::IR {
namespace {

class Counters {
   protected:
    struct Counter {
        Inst *phi, *next;
        [[nodiscard]] i64 step() const { return next->ops[1]->imm; }
    };
    Function& f_;
    IRBuilder ib_{f_};
    Block *h_ = nullptr, *l_ = nullptr, *pre_ = nullptr;
    usize pre_idx_ = 0;
    Vec<Counter> counters_;
    // What the loop tests at its end
    const Counter* tested_ = nullptr;
    Op goes_on_ = Op::Ne;
    bool next_tested_ = false; // the number for the next round, not the one of this round
    bool extended_ = false;    // an int, as a number of 64 bits
    Inst *start_ = nullptr, *bound_ = nullptr; // of the number that it tests
    i64 step_ = 0;

    Vec<Inst*> narrow_; // where a 32-bit number is part of an address
    Vec<Pair<const Inst*, Inst*>> first_;

    explicit Counters(Function& f) : f_(f) {}

    [[nodiscard]] bool inside(const Block* b) const { return b == h_ || b == l_; }
    [[nodiscard]] bool inside(const Inst* i) const { return !i->is_const() && inside(i->block); }
    [[nodiscard]] const Counter* counter(const Inst* x) const {
        for (const Counter& c : counters_)
            if (x == c.phi || x == c.next) return &c;
        return nullptr;
    }
    // Whether there is nothing else that a round leaves for the next one
    bool find_counters() {
        counters_.clear();
        bool all = true;
        for (Inst* p : h_->phis()) {
            Inst* n = p->ops[1 - pre_idx_];
            if ((p->ty == Ty::I64 || p->ty == Ty::I32) && n->op == Op::Add && n->ops[0] == p && n->ops[1]->is_const() && inside(n))
                counters_.push_back({p, n});
            else all = false;
        }
        return all;
    }
    bool find_test(const Inst* c) {
        if (!is_int_compare(c->op) || c->op == Op::Eq || !inside(c) || inside(c->ops[1])) return false;
        goes_on_ = c->op, bound_ = c->ops[1];
        const Inst* x = c->ops[0];
        const bool sign = c->op >= Op::Slt && c->op <= Op::Sge;
        // An int may be compared with a longer number: `for (int i = 0; i < size; i++)`
        extended_ = false;
        if (const Inst* e = x->op == Op::Add && x->ops[1]->is_const() ? x->ops[0] : x; e->op == Op::SExt && (sign || c->op == Op::Ne)) {
            const bool later = e != x;
            const i64 by = later ? x->ops[1]->imm : 0;
            extended_ = !bound_->is_const() || bound_->imm != i32(bound_->imm);
            x = e->ops[0];
            for (const Counter& n : counters_)
                if (later && x == n.phi && by == n.step()) x = n.next;
            if (later && x == e->ops[0]) return false;
        }
        tested_ = counter(x);
        if (!tested_ || (step_ = tested_->step()) == 0) return false;
        next_tested_ = x == tested_->next;
        start_ = tested_->phi->ops[pre_idx_];
        const bool below = c->op == Op::Slt || c->op == Op::Sle || c->op == Op::Ult || c->op == Op::Ule;
        return c->op == Op::Ne || below == (step_ > 0);
    }
    [[nodiscard]] bool last_too() const {
        return goes_on_ == Op::Sle || goes_on_ == Op::Sge || goes_on_ == Op::Ule || goes_on_ == Op::Uge;
    }
    [[nodiscard]] bool sign_tested() const { return goes_on_ >= Op::Slt && goes_on_ <= Op::Sge; }

    // How much a number changes in a round
    bool moves(const Inst* x, i64& by, int depth = 0) {
        by = 0;
        if (!inside(x)) return true;
        if (const Counter* c = counter(x)) return by = c->step(), true;
        i64 more = 0;
        if (depth > 6) return false;
        switch (x->op) {
            case Op::Add: return moves(x->ops[0], by, depth + 1) && moves(x->ops[1], more, depth + 1) && (by += more, true);
            case Op::Sub: return moves(x->ops[0], by, depth + 1) && moves(x->ops[1], more, depth + 1) && (by -= more, true);
            case Op::Shl:
            case Op::Mul:
                more = x->ops[1]->is_const() ? x->ops[1]->imm : -1;
                if (more < 0 || more > (x->op == Op::Shl ? 12 : 4096) || !moves(x->ops[0], by, depth + 1)) return false;
                return by *= x->op == Op::Shl ? i64{1} << more : more, true;
            case Op::SExt:
            case Op::ZExt:
                if (!moves(x->ops[0], by, depth + 1)) return false;
                if (by && !contains(narrow_, x)) narrow_.push_back(const_cast<Inst*>(x));
                return true;
            default: return false;
        }
    }
    // What x is in the first round
    Inst* at_first(IRBuilder& b, Inst* x) {
        if (x->is_const()) return ib_.entry_const(x->ty, x->imm);
        if (!inside(x)) return x;
        for (auto& [k, v] : first_)
            if (k == x) return v;
        Inst* n = nullptr;
        if (const Counter* c = counter(x)) {
            n = c->phi->ops[pre_idx_];
            if (x == c->next) n = calc(b, Op::Add, n, c->step());
        } else {
            OpList ops;
            for (Inst* o : x->ops) ops.push_back(at_first(b, o));
            n = f_.new_inst(x->op, x->ty);
            n->ops = ops, n->imm = x->imm;
            b.put(n);
        }
        first_.push_back({x, n});
        return n;
    }

    Inst* c64(i64 x) { return ib_.entry_const(Ty::I64, x); }
    Inst* c32(i64 x) { return ib_.entry_const(Ty::I32, x); }
    Inst* calc(IRBuilder& b, Op op, Inst* x, i64 y) {
        if (x->is_const() && op == Op::Add) return ib_.entry_const(x->ty, i64(u64(x->imm) + u64(y)));
        return y ? b.make(op, x->ty, {x, ib_.entry_const(x->ty, y)}) : x;
    }
    Inst* times(IRBuilder& b, Inst* k, i64 by, Ty ty) { // k is of 64 bits
        if (ty == Ty::I32) k = b.make(Op::Trunc, Ty::I32, {k}), by = i32(by);
        Inst* p = by == 1 || by == -1 ? k : std::has_single_bit(u64(by < 0 ? -by : by))
            ? b.make(Op::Shl, ty, {k, ib_.entry_const(ty, std::countr_zero(u64(by)))})
            : b.make(Op::Mul, ty, {k, ib_.entry_const(ty, by)});
        return by < 0 && (by == -1 || p->op == Op::Shl) ? b.make(Op::Neg, ty, {p}) : p;
    }
    Inst* after(IRBuilder& b, Inst* x, Inst* k, i64 by) { return b.make(Op::Add, x->ty, {x, times(b, k, by, x->ty)}); }
};

}
}
