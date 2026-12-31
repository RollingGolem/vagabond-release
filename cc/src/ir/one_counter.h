// MIT License, see LICENSE
// The vectorizers know loops with one counter that goes up by one, and elements at `base + (counter << shift)`. The same loop can be
// written in many other ways: `for (; p < end; p++)`, `while (n--) *d++ = *s++;`, from the last element to the first, with an int or a
// number without a sign. All that they count with changes by the same amount in each round, so one counter is enough: it goes from 0 to
// the number of rounds, and what the others would be follows from it.

#pragma once
#include "ir/counters.h"

namespace Ftl::IR {
namespace {

class OneCounter : Counters {
   public:
    explicit OneCounter(Function& f) : Counters(f) {}

    bool rewrite(Block* b) {
        CountedLoop c;
        if (!self_loop(b, c)) return false;
        const Inst* t = b->terminator();
        bool memory = false;
        for (const Inst* i : b->insts) {
            const bool access = i->op == Op::Load || i->op == Op::Store;
            if (!access && i->op != Op::Phi && i != t && !is_pure(i->op)) return false;
            memory |= access;
        }
        if (!memory) return false;
        h_ = l_ = b, pre_ = c.pre, pre_idx_ = c.pre_idx;
        find_counters();
        if (!find_test(t->ops[0])) return false;
        const u64 size = step_ < 0 ? -u64(step_) : u64(step_);
        const bool wide = start_->ty == Ty::I64, exact = tested_->next->nsw;
        if (!std::has_single_bit(size) || (extended_ && !exact) || (!wide && size > 1 && (!exact || goes_on_ == Op::Ne))) return false;
        from_ = next_tested_ ? start_ : start_->op == Op::Add && start_->ops[1]->is_const(step_) ? start_->ops[0] : nullptr;
        entered_ = from_ && !extended_ && known_at_entry(goes_on_, from_, bound_);
        elements_.clear();
        for (Inst* i : b->insts)
            if (i->op == Op::Load || i->op == Op::Store) {
                i64 by = 0;
                narrow_.clear();
                if (!inside(i->ops[0]) || !moves(i->ops[0], by)) continue;
                if (!std::ranges::all_of(narrow_, [&](const Inst* w) { return never_wraps(w); })) return false;
                elements_.push_back({.at = i, .by = by});
            }
        // The vectorizers have seen this one already
        if (counters_.size() == 1 && wide && step_ == 1 && next_tested_ && (goes_on_ == Op::Slt || goes_on_ == Op::Ult)
            && std::ranges::all_of(elements_, [&](const Element& e) { return has_base(e.at->ops[0]); }))
            return false;
        make(b, b->terminator());
        return true;
    }

    void undo() {
        h_->set_insts(insts_);
        pre_->set_insts(before_);
        for (const Old& o : old_) set_operand(o.inst, o.k, o.was);
    }

   private:
    struct Old {
        Inst* inst;
        usize k;
        Inst* was;
    };
    Vec<Old> old_;
    Vec<Inst*> insts_, before_; // the instructions as they were, in the loop and in the block before it
    struct Element {
        const Inst* at; // a load or store whose address is one of these numbers
        i64 by;
        Inst* first = nullptr;
    };
    Vec<Element> elements_;
    Inst* from_ = nullptr; // the number before the first one that is tested, if it is at hand
    bool entered_ = false; // the test is true for that one, too

    void replace(Inst* i, usize k, Inst* x) {
        old_.push_back({i, k, i->ops[k]});
        set_operand(i, k, x);
    }

    [[nodiscard]] bool has_base(const Inst* x) const {
        return (x->op == Op::Add || x->op == Op::Sub)
            && std::ranges::any_of(x->ops, [&](const Inst* o) { return !o->is_const() && !inside(o); });
    }
    // Is `a op b` true whenever the loop begins?
    [[nodiscard]] bool known_at_entry(Op op, const Inst* a, const Inst* b) const {
        if (a->is_const() && b->is_const()) return eval_compare(op, a->imm, b->imm, a->ty == Ty::I64);
        return entry_decides(pre_, true, [&](const Inst* c, bool taken) {
            if (!is_int_compare(c->op)) return -1;
            Op is = taken ? c->op : inverted_compare(c->op);
            if (same_value(c->ops[0], b) && same_value(c->ops[1], a)) is = mirrored_compare(is);
            else if (!same_value(c->ops[0], a) || !same_value(c->ops[1], b)) return -1;
            const bool strict = is == Op::Slt || is == Op::Sgt || is == Op::Ult || is == Op::Ugt;
            return is == op || (op == Op::Ne && strict) || (op == Op::Sle && is == Op::Slt) || (op == Op::Sge && is == Op::Sgt)
                || (op == Op::Ule && is == Op::Ult) || (op == Op::Uge && is == Op::Ugt) ? 1 : -1;
        });
    }
    // Overflow of a number with a sign is not allowed, so it does not happen
    [[nodiscard]] bool no_overflow(const Inst* x) const {
        if (!inside(x)) return true;
        if (const Counter* c = counter(x)) return c->next->nsw;
        return x->nsw && std::ranges::all_of(x->ops, [&](const Inst* o) { return no_overflow(o); });
    }
    // Does this number, which becomes one of 64 bits, stay within 32 bits?
    [[nodiscard]] bool never_wraps(const Inst* w) const {
        const Inst* x = w->ops[0];
        const bool sign = w->op == Op::SExt;
        if (sign && no_overflow(x)) return true;
        // The one that is tested stays between where it starts and the bound
        if ((x != tested_->phi && (x != tested_->next || !next_tested_)) || (step_ != 1 && step_ != -1) || extended_ || last_too())
            return false;
        if (goes_on_ != Op::Ne) return entered_ && sign == sign_tested();
        if (sign) return false;
        // without a sign: from 0 up to the bound, or from the start down to 0
        return step_ > 0 ? start_->is_const(0) && (x == tested_->phi || entered_) : bound_->is_const(0) && entered_;
    }

    // One round, and one more each time that the test is true
    Inst* rounds(IRBuilder& b) {
        const u64 size = step_ < 0 ? -u64(step_) : u64(step_);
        Inst *s = from_ && !extended_ ? from_ : start_, *e = bound_;
        if (e->is_const()) e = ib_.entry_const(extended_ ? Ty::I64 : s->ty, e->imm);
        if (extended_) s = s->is_const() ? c64(s->imm) : b.make(Op::SExt, Ty::I64, {s});
        if (!next_tested_ && s != from_) s = calc(b, Op::Add, s, -step_);
        auto minus = [&](Inst* x, Inst* y) {
            if (x->is_const() && y->is_const()) return ib_.entry_const(x->ty, i64(u64(x->imm) - u64(y->imm)));
            return y->is_const(0) ? x : b.make(Op::Sub, x->ty, {x, y});
        };
        auto longer = [&](Inst* x) { return x->is_const() ? c64(i64(u32(x->imm))) : b.make(Op::ZExt, Ty::I64, {x}); };
        Inst* n = step_ > 0 ? minus(e, s) : minus(s, e);
        if (n->ty == Ty::I32) // 0 would be 2^32 rounds
            n = goes_on_ == Op::Ne && !entered_ ? calc(b, Op::Add, longer(calc(b, Op::Add, n, -1)), 1) : longer(n);
        if (size > 1) {
            if (!last_too() && goes_on_ != Op::Ne) n = calc(b, Op::Add, n, i64(size - 1));
            n = n->is_const() ? c64(i64(u64(n->imm) / size)) : b.make(Op::Shr, Ty::I64, {n, c64(std::countr_zero(size))});
        }
        if (last_too()) n = calc(b, Op::Add, n, 1);
        if (goes_on_ == Op::Ne || entered_) return n;
        Inst* second = calc(b, Op::Add, s, step_);
        if (second->is_const() && e->is_const()) return eval_compare(goes_on_, second->imm, e->imm, e->ty == Ty::I64) ? n : c64(1);
        return b.select(b.cmp(goes_on_, second, e), n, c64(1));
    }

    void make(Block* b, Inst* t) {
        insts_ = b->insts, before_ = pre_->insts;
        old_.clear(), first_.clear();
        auto pb = ib_.before_terminator(pre_);
        Inst* all = rounds(pb);

        // What the counters are after the loop
        Vec<Pair<const Inst*, Inst*>> last;
        for (Block* x : f_.blocks)
            if (x != b)
                for (Inst* u : x->insts)
                    for (usize k = 0; k < u->ops.size(); ++k)
                        if (const Counter* c = counter(u->ops[k])) {
                            const Inst* o = u->ops[k];
                            Inst* v = nullptr;
                            for (auto& [from, to] : last)
                                if (from == o) v = to;
                            if (!v) {
                                if (o == tested_->next && next_tested_ && !extended_ && goes_on_ == Op::Ne)
                                    v = bound_->is_const() ? ib_.entry_const(o->ty, bound_->imm) : bound_;
                                else v = after(pb, c->phi->ops[pre_idx_], o == c->phi ? calc(pb, Op::Add, all, -1) : all, c->step());
                                last.push_back({o, v});
                            }
                            replace(u, k, v);
                        }

        for (Element& e : elements_) e.first = at_first(pb, e.at->ops[0]);
        auto element = [&](const Inst* i) -> const Element* {
            for (const Element& e : elements_)
                if (e.at == i) return &e;
            return nullptr;
        };
        // What stays: what is stored or used after the loop, and what that needs
        Vec<u8> stays(usize(f_.next_id), 0);
        Vec<const Inst*> work;
        auto need = [&](const Inst* x) {
            if (inside(x) && !counter(x) && !exchange(stays[usize(x->id)], 1)) work.push_back(x);
        };
        for (const Inst* i : insts_)
            if (i->op == Op::Store) need(i);
        for (const Block* x : f_.blocks)
            if (x != b)
                for (const Inst* u : x->insts)
                    for (const Inst* o : u->ops) need(o);
        while (!work.empty()) {
            const Inst* i = take_back(work);
            for (usize k = element(i) ? 1 : 0; k < i->ops.size(); ++k) need(i->ops[k]);
        }

        Vec<Inst*> phis, top, rest;
        auto tb = ib_.collect(b, top), rb = ib_.collect(b, rest);
        Inst* iv = ib_.collect(b, phis).make(Op::Phi, Ty::I64);
        auto linear = [&](IRBuilder& to, Inst* from, i64 by) { // from + iv * by
            const u64 size = by < 0 ? -u64(by) : u64(by);
            if (!size) return from;
            Inst* x = from->ty == Ty::I32 ? to.make(Op::Trunc, Ty::I32, {iv}) : iv;
            const bool shift = std::has_single_bit(size);
            if (size > 1) x = shift ? to.make(Op::Shl, x->ty, {x, ib_.entry_const(x->ty, std::countr_zero(size))}) : to.make(Op::Mul, x->ty, {x, ib_.entry_const(x->ty, by)});
            if (by > 0 && from->is_const(0)) return x;
            return to.make(by < 0 && shift ? Op::Sub : Op::Add, x->ty, {from, x});
        };
        Vec<Pair<const Inst*, Inst*>> values, addresses;
        auto value = [&](const Inst* o) { // of a counter in this round
            for (auto& [from, to] : values)
                if (from == o) return to;
            const Counter* c = counter(o);
            Inst* s = c->phi->ops[pre_idx_];
            if (s->is_const()) s = ib_.entry_const(s->ty, s->imm + (o == c->next ? c->step() : 0));
            else if (o == c->next) s = at_first(pb, c->next);
            return values.emplace_back(o, linear(tb, s, c->step())).second;
        };
        for (Inst* i : insts_) {
            if (i == t || !stays[usize(i->id)]) continue;
            for (usize k = 0; k < i->ops.size(); ++k) {
                if (i->op == Op::Phi && k == pre_idx_) continue;
                if (const Element* e = k ? nullptr : element(i)) {
                    Inst* a = nullptr;
                    for (auto& [from, to] : addresses)
                        if (from == i->ops[0]) a = to;
                    if (!a) addresses.push_back({i->ops[0], a = linear(rb, e->first, e->by)});
                    replace(i, 0, a);
                } else if (counter(i->ops[k])) replace(i, k, value(i->ops[k]));
            }
            (i->op == Op::Phi ? phis : rest).push_back(i);
        }
        Inst* next = rb.make(Op::Add, Ty::I64, {iv, c64(1)});
        set_operands(iv, pre_idx_ == 0 ? OpList{c64(0), next} : OpList{next, c64(0)});
        replace(t, 0, rb.cmp(Op::Slt, next, all));
        phis.insert(phis.end(), top.begin(), top.end());
        phis.insert(phis.end(), rest.begin(), rest.end());
        phis.push_back(t);
        b->set_insts(phis);
    }
};

}
}
