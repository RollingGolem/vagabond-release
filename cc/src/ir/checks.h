// What the passes that remove and move the checks of -fchecked have in common.
#pragma once
#include "ir/cfg.h"
#include "ir/ir.h"

namespace Ftl::IR {

constexpr i64 check_table = i64{1} << 45;  // where the table starts that has a number for each 8 bytes (check.c)
// The size of the object whose address v is. -1: v is not the address of a variable or a string.
[[nodiscard]] inline i64 object_size(const Module* m, const Inst* v) {
    if (v->op == Op::Alloca) return v->imm;
    if (!m || v->imm < 0) return -1;
    if (v->op == Op::GlobalAddr) return usize(v->imm) < m->globals.size() && !m->globals[v->imm].open ? i64(m->globals[v->imm].size) : -1;
    if (v->op == Op::StrAddr) return usize(v->imm) < m->strings.size() ? i64(m->strings[v->imm].size()) + 1 : -1;
    return -1;
}

// The operand of a check that gives the size of the access can also give the size of the object, if that is known: then the
// highest bit is set, the 31 below it are the size of the object plus 1, and the other half is the size of the access.
[[nodiscard]] constexpr i64 size_and_object(i64 size, i64 object) {
    return i64(u64(1) << 63 | u64(min<i64>(object + 1, 0x7fffefff)) << 32 | u64(size));
}
[[nodiscard]] inline bool names_object(const Inst* n) { return n && n->is_const() && n->imm < 0 && u64(n->imm) >> 44 != 0xfffff; }

[[nodiscard]] inline bool is_object(const Inst* v) {
    return v->op == Op::Alloca || v->op == Op::GlobalAddr || v->op == Op::StrAddr;
}

// The operand of an address calculation that is the pointer, if that is certain. The other one is a distance. A sum of
// integers that is used as an address is not made from a pointer.
[[nodiscard]] inline Inst* pointer_operand(const Inst* v) {
    if (v->op == Op::Sub && v->ty == Ty::I64 && !v->int_addr) return v->ops[0];
    if (v->op != Op::Add || v->ty != Ty::I64 || v->int_addr) return nullptr;
    auto distance = [](const Inst* x) {
        return x->op == Op::Const || x->op == Op::Shl || x->op == Op::Mul || x->op == Op::SExt || x->op == Op::ZExt
            || x->op == Op::Neg;
    };
    bool d0 = distance(v->ops[0]), d1 = distance(v->ops[1]);
    return d0 == d1 ? nullptr : v->ops[d0];
}
template <class I>
[[nodiscard]] inline BaseOffset<I> pointer_offset(I* v) {
    i64 off = 0, o = 0;
    for (; v->op == Op::Add && v->ops[1]->is_const() && !v->int_addr && !__builtin_add_overflow(off, v->ops[1]->imm, &o);
         v = v->ops[0])
        off = o;
    return {v, off};
}

// May this instruction end the life of a heap object? After a setjmp, it may be long ago that the code before it ran
[[nodiscard]] inline bool may_free(const Inst* i) { return i->op == Op::Call && (!i->callee || i->callee->may_free || i->callee->comes_back); }

// A block that only reports a bug and stops the program: the failing side of a check that is a branch.
[[nodiscard]] inline bool stops_program(const Block* b) {
    return (b->cold || b->hint_cold) && b->succs.empty() && !b->insts.empty() && b->insts.back()->op == Op::Unreachable;
}
// Such a block that a check made, not the program itself. A load may move above the branch to it: what it reads has its own
// check, which moves too.
[[nodiscard]] inline bool reports_bug(const Block* b) {
    return checked && stops_program(b) && any_of(b->insts, [](const Inst* i) {
        return i->op == Op::Call && i->callee && i->callee->name == "__ftl_ubsan";
    });
}

}
