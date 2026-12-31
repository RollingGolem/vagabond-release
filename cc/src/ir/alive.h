// What is known of a pointer for as long as no object can have been freed since, for a walk down the dominator tree.
#pragma once
#include "ir/checks.h"

namespace Ftl::IR {

template <class T> struct WhileAlive {
    struct Fact {
        const Inst* of;
        i32 before;
        T is;
    };
    struct Mark {
        usize facts;
        i32 barrier;
    };
    Function& f;
    Vec<Fact> facts;
    InstMap<i32> last;
    i32 barrier = 0;
    bool frees = false;
    BlockMap<u8> frees_in, freed_above;  // above: 1 no, 2 yes, see freed_before
    Vec<Block*> work;
    Vec<u32> seen;
    u32 stamp = 0;

    explicit WhileAlive(Function& fn) : f(fn), last(fn, -1), frees_in(fn), freed_above(fn), seen(fn.blocks.size(), 0) {
        for (Block* b : f.blocks)
            if (any_of(b->insts, [](const Inst* i) { return may_free(i); })) frees_in[b] = 1, frees = true;
    }

    const T* find(const Inst* v) const {
        i32 k = last[v];
        return k >= barrier ? &facts[k].is : nullptr;
    }
    void learn(const Inst* v, T is) {
        facts.push_back({v, last[v], is});
        last[v] = i32(facts.size()) - 1;
    }
    // Something may be freed at i, which is in b.
    void at(const Block* b, const Inst* i) {
        if (frees_in[b] && may_free(i)) barrier = i32(facts.size());
    }

    // Can an object be freed on a way from the end of the block that dominates b to the start of b?
    bool freed_before(const Block* b) {
        if (!frees || b == f.blocks[0] || (b->preds.size() == 1 && b->preds[0] == b->idom)) return false;
        u8& known = freed_above[b];
        if (known) return known == 2;
        known = 1, ++stamp;
        work.assign(b->preds.begin(), b->preds.end());
        while (!work.empty()) {
            Block* x = take_back(work);
            if (x == b->idom || seen[x->id] == stamp) continue;
            seen[x->id] = stamp;
            if (frees_in[x]) return known = 2, true;
            for (Block* p : x->preds) work.push_back(p);
        }
        return false;
    }
    Mark enter(const Block* b) {
        Mark was{facts.size(), barrier};
        if (freed_before(b)) barrier = i32(facts.size());
        return was;
    }
    void leave(Mark was) {
        while (facts.size() > was.facts) last[facts.back().of] = facts.back().before, facts.pop_back();
        barrier = was.barrier;
    }

    template <class F> void run(F&& block) {
        struct Visit {
            Block* b;
            usize kid;
            Mark was;
        };
        Vec<Visit> stack;
        auto down = [&](Block* b) {
            stack.push_back({b, 0, enter(b)});
            block(b);
        };
        down(f.blocks[0]);
        while (!stack.empty()) {
            Visit& v = stack.back();
            if (Block* c = v.b->next_dom_child(v.kid)) down(c);
            else leave(v.was), stack.pop_back();
        }
    }
};

}
