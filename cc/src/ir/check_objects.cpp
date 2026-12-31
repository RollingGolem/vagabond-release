// Which variables a pointer can reach that the compiler loses track of. The checks of -fchecked find those in a table, as they
// find heap objects: see check.c.
#include "ir/builder.h"
#include "ir/cfg.h"
#include "ir/checks.h"
#include "ir/passes.h"
#include "ir/util.h"

namespace Ftl::IR {
namespace {

constexpr i64 max_frame_object = 256;

// Calls lost(object) for the variables whose address goes where the compiler does not follow it.
template <class Lost> void for_each_lost_object(const Function& f, Lost lost) {
    InstMap<const Inst*> of(f, nullptr);
    bool any = false;
    for (const Block* b : f.blocks)
        for (const Inst* i : b->insts)
            if (i->op == Op::Alloca || i->op == Op::GlobalAddr) of[i] = i, any = true;
    if (!any) return;
    for (bool grew = true; grew;) {
        grew = false;
        for (const Block* b : f.blocks)
            for (const Inst* i : b->insts) {
                if ((i->op != Op::Add && i->op != Op::Sub) || of[i]) continue;
                const Inst* x = of[i->ops[0]];
                if (!x && i->op == Op::Add) x = of[i->ops[1]];
                if (x) of[i] = x, grew = true;
            }
    }
    auto keeps_track = [&](const Inst* i, usize k) {
        switch (i->op) {
            case Op::Load:
            case Op::MemCopy: return true;
            case Op::Store: return k == 0;
            case Op::VMem: return k == 0 && (i->ops.size() == 1 || (i->ops.size() < 4 && !of[i->ops[1]] && !of[i->ops.back()]));
            case Op::Check: return k != 1 || names_object(check_var_size(i));
            case Op::Add: return !of[i->ops[1 - k]] || i->ops[0] == i->ops[1];
            case Op::Sub: return true;
            default: return is_int_compare(i->op);
        }
    };
    for (const Block* b : f.blocks)
        for (const Inst* i : b->insts)
            for (usize k = 0; k < i->ops.size(); ++k)
                if (const Inst* o = i->ops[k] ? of[i->ops[k]] : nullptr; o && !keeps_track(i, k)) lost(o);
}

// The C library's own locals: no pointer to them comes out, unless it calls back or checks them itself.
bool keeps_locals(const Function& f) {
    return f.c_runtime && !f.user_body && ((!f.calls_back && !f.checked_locals) || f.name.starts_with("__ftl_ck_"));
}

}

// A function enters its locals in the table when it starts, and takes them out when it returns. The large ones go to a stack of
// their own instead, which has a list of them.
bool move_large_objects(const Module& m, Function& f) {
    auto starts = [](const Inst* i) { return i->op == Op::Alloca || i->op == Op::Arg; };
    if (keeps_locals(f) || none_of(f.blocks[0]->insts, [](const Inst* i) { return i->op == Op::Alloca; })) return false;
    Vec<Inst*> large;
    for_each_lost_object(f, [&](const Inst* o) {
        if (o->op == Op::Alloca && (o->imm > max_frame_object || o->align() > 16) && !contains(large, o))
            large.push_back(const_cast<Inst*>(o));
    });
    if (large.empty()) return false;
    Function *make = find_function(m, "__ftl_ck_stack_object"), *drop = find_function(m, "__ftl_ck_stack_release");
    if (!make || !drop) return false;
    Block* e = f.blocks[0];
    e->edit_insts([&](Vec<Inst*>& v) { std::stable_partition(v.begin(), v.end(), starts); });
    usize at = 0;
    while (starts(e->insts[at])) ++at;
    Inst* first = nullptr;
    InstMap<Inst*> to(f, nullptr);
    for (Inst* a : large) {
        IRBuilder b = IRBuilder(f).at_index(e, at);
        Inst* n = b.constant(Ty::I64, a->imm);
        Inst* al = b.constant(Ty::I64, max<i64>(a->align(), 16));
        Inst* p = b.make(Op::Call, Ty::I64, {n, al});
        p->callee = make;
        at = e->index_of(p) + 1;
        to[a] = p;
        if (!first) first = p;
    }
    for (Inst* i : insts_of(f))
        map_operands(i, [&](Inst* o) { return to.has(o) && to[o] ? to[o] : o; });
    for (Block* b : f.blocks)
        if (!b->insts.empty() && b->insts.back()->op == Op::Ret) {
            Inst* c = IRBuilder(f).before(b->insts.back()).make(Op::Call, Ty::None, {first});
            c->callee = drop;
        }
    e->erase_if([&](const Inst* i) { return to.has(i) && to[i]; });
    return true;
}

void mark_lost_objects(const Module& m, Function& f) {
    bool locals = !keeps_locals(f);
    for_each_lost_object(f, [&](const Inst* o) {
        if (o->op == Op::Alloca) {
            const_cast<Inst*>(o)->lost |= locals;
        } else if (o->imm >= 0 && usize(o->imm) < m.globals.size()) {
            std::atomic_ref<bool>(const_cast<bool&>(m.globals[o->imm].lost)).store(true, std::memory_order_relaxed);
        }
    });
}

}
