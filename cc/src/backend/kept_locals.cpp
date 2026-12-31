// Where a function may give its frame back and make it again: not between two accesses of a local variable in memory.
#include "backend/liveness.h"

namespace Ftl::Backend {
namespace {

// Is the result a pointer to where an operand points?
bool leads_on(Op op) {
    return op == Op::Add || op == Op::Sub || op == Op::Phi || op == Op::Select || op == Op::Copy || op == Op::And || op == Op::Or;
}

enum class Role : u8 { None, Address, GoesAway };

Role role_of(const Inst* i, usize k) {
    switch (i->op) {
        case Op::Load:
        case Op::MemCopy:
        case Op::Avail: return Role::Address;
        case Op::Store: return k ? Role::GoesAway : Role::Address;
        case Op::Check: return k < 2 ? Role::Address : Role::None;
        case Op::VMem: return k ? Role::GoesAway : Role::Address;
        case Op::Syscall: return k == 1 && is_atomic_access(asm_kind(i)) ? Role::Address : Role::GoesAway;
        case Op::Call: return i->callee && k < i->callee->no_capture.size() && i->callee->no_capture[k] ? Role::Address : Role::GoesAway;
        case Op::CondBr:
        case Op::Switch:
        case Op::Ret: return Role::None;
        default: return leads_on(i->op) || is_int_compare(i->op) ? Role::None : Role::GoesAway;
    }
}

// Can the pointer be one that came back from where the address of a local variable went?
bool from_elsewhere(const Inst* a) {
    auto is_number = [](const Inst* x) {
        return x->is_const() || x->op == Op::Mul || x->op == Op::Shl || x->op == Op::SExt || x->op == Op::ZExt;
    };
    while (a->op == Op::Add) {
        if (is_number(a->ops[1])) a = a->ops[0];
        else if (is_number(a->ops[0])) a = a->ops[1];
        else return from_elsewhere(a->ops[0]) || from_elsewhere(a->ops[1]);
    }
    return a->op != Op::Arg && a->op != Op::Alloca && a->op != Op::GlobalAddr && a->op != Op::StrAddr && a->op != Op::Const;
}

}

// Marks the blocks that need the frame because a local variable has to keep its value in them, from one access to the next. When
// the address of the variable went to a place that is not followed, like another function, then any later call and any pointer
// that comes from elsewhere may lead to the variable.
void need_kept_locals(const Function& f, Vec<u8>& need) {
    constexpr i32 none = -1;
    usize nb = f.blocks.size();
    Vec<i32> same;    // the variables that one pointer can lead to are one group
    InstMap<i32> of(f, none);
    for (const Inst* i : f.blocks[0]->insts)
        if (i->op == Op::Alloca) of[i] = i32(same.size()), same.push_back(of[i]);
    if (same.empty()) return;
    auto group = [&](i32 g) {
        while (same[g] != g) g = same[g] = same[same[g]];
        return g;
    };
    for (bool grew = true; grew;) {
        grew = false;
        for (const Block* b : f.blocks)
            for (const Inst* i : b->insts) {
                if (!leads_on(i->op)) continue;
                for (const Inst* o : i->ops) {
                    if (!o || of[o] == none) continue;
                    i32 g = group(of[o]);
                    if (of[i] == none) of[i] = g, grew = true;
                    else if (i32 h = group(of[i]); h != g) same[g] = h, grew = true;
                }
            }
    }
    if (same.size() * nb > 1u << 22) same.assign(same.size(), 0);
    Vec<Vec<const Block*>> touched(same.size()), left(same.size());
    Vec<u8> wild(nb, 0);
    for (const Block* b : f.blocks)
        for (const Inst* i : b->insts) {
            if (i->dead) continue;
            if (i->op == Op::Call || i->op == Op::Syscall) wild[b->id] = 1;
            for (usize k = 0; k < i->ops.size(); ++k) {
                const Inst* o = i->ops[k];
                if (!o) continue;
                Role r = role_of(i, k);
                if (r == Role::None) continue;
                if (of[o] == none) {
                    if (r == Role::Address && i->op != Op::Call && !wild[b->id]) wild[b->id] = from_elsewhere(o);
                    continue;
                }
                i32 g = group(of[o]);
                if (touched[g].empty() || touched[g].back() != b) touched[g].push_back(b);
                if (r == Role::GoesAway && (left[g].empty() || left[g].back() != b)) left[g].push_back(b);
            }
        }
    Vec<u8> after, before;
    Vec<const Block*> work;
    auto spread = [&](Vec<u8>& seen, const Vec<const Block*>& from, auto next) {
        seen.assign(nb, 0);
        work = from;
        while (!work.empty())
            for (const Block* s : next(take_back(work)))
                if (!seen[s->id]) seen[s->id] = 1, work.push_back(s);
    };
    auto succs = [](const Block* b) -> const auto& { return b->succs; };
    auto preds = [](const Block* b) -> const auto& { return b->preds; };
    for (usize g = 0; g < same.size(); ++g) {
        Vec<const Block*>& t = touched[g];
        if (t.empty()) continue;
        if (!left[g].empty()) {
            spread(after, left[g], succs);
            for (const Block* b : f.blocks)
                if (after[b->id] && wild[b->id]) t.push_back(b);
        }
        for (const Block* b : t) need[b->id] = 1;
        spread(after, t, succs), spread(before, t, preds);
        for (usize k = 0; k < nb; ++k) need[k] |= after[k] & before[k];
    }
}

}
