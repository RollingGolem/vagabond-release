// -fhunt: what the program compares its input with, and which of its blocks run, for the hunt in rt/runtime/hunt.c.
#include "ir/builder.h"
#include "ir/cfg.h"
#include "ir/passes.h"
#include "ir/util.h"

namespace Ftl::IR {

static bool library(const Function* f) { return f->c_runtime && !f->user_body; }  // compiled as it is, unlike the C++ library

static Vec<u8> list_words(const Module& m, const Vec<Function*>& users) {  // each with its length before it, then 0
    UnorderedSet<String> words;
    auto text = [&](i64 k) { if (k >= 0) if (const String& t = m.strings[usize(k)]; !t.empty() && t.size() <= 32) words.insert(t); };
    auto number = [&](i64 v, usize n) {  // as text, as a character, and as it lies in memory
        if (v > 9 || v < -1) words.insert(std::to_string(v));
        if (v > 32 && v < 127) words.insert(String(1, char(v)));
        if (v > 255 || v < -128) words.insert(String(reinterpret_cast<const char*>(&v), n == 8 && v == i32(v) ? 4 : n == 4 && v == i16(v) ? 2 : n));
    };
    Vec<u8> used(m.globals.size(), 0);
    Vec<i64> look;
    auto variable = [&](i64 k) { if (k >= 0 && !used[usize(k)]) used[usize(k)] = 1, look.push_back(k); };
    for (const Function* f : users) {
        for (const Inst* i : insts_of(*f)) {
            if (i->op == Op::StrAddr) text(i->imm);
            if (i->op == Op::GlobalAddr) variable(i->imm);
            if (is_compare(i->op)) for (const Inst* o : i->ops) if (o->is_const()) number(o->imm, usize(ty_size(o->ty)));
        }
        for (const SwitchCase& c : f->switch_cases) number(i64(c.lo), 4);
    }
    while (!look.empty()) for (const Global::Reloc& r : m.globals[usize(take_back(look))].relocs) text(r.string_index), variable(r.global_index);
    Vec<String> sorted(words.begin(), words.end());
    sort(sorted);
    Vec<u8> all;
    for (const String& w : sorted) all.push_back(u8(w.size())), all.insert(all.end(), w.begin(), w.end());
    all.push_back(0);
    return all;
}

static u64 count_blocks(const Vec<Function*>& users, i64 hits) {
    u64 n = 0;
    for (Function* f : users) {
        split_critical_edges(*f);  // so that each block is a way that nothing else tells of
        for (Block* b : f->blocks) {
            usize at = 0;
            for (usize k = 0; k < b->insts.size(); ++k) if (const Op op = b->insts[k]->op; op == Op::Phi || op == Op::Alloca || op == Op::Arg) at = k + 1;
            IRBuilder in = IRBuilder(*f).at_index(b, at);
            Inst* p = in.make(Op::GlobalAddr, ptr_ty);
            p->imm = hits, p = in.offset(p, i64(n++));
            in.store(Ty::I8, p, in.make(Op::Add, Ty::I32, {in.load(Ty::I32, Ty::I8, p), in.constant(Ty::I32, 1)}));
        }
        f->lowered_scan = 0;
    }
    return n;
}

// Whatever this function asks the system, the hunt answers.
static void ask_the_hunt(Function& f, Function* hunt) {
    for (const char* n : {"__ftl_sig_tramp", "__ftl_ck_tramp", "__ftl_ck_slow_call", "__ftl_ck_avail_call", "__ftl_vdso_call", "__ftl_clone", "__ftl_spawn_clone", "__ftl_fnptr_raw", "setjmp", "_setjmp", "sigsetjmp", "longjmp"})
        if (f.name == n && f.is_runtime) return;  // the back end writes these
    if (f.naked_asm) return;
    for (Block* b : f.blocks)
        for (usize k = 0; k < b->insts.size(); ++k) {
            Inst* i = b->insts[k];
            auto calls = [&](StringView n) { return i->op == Op::Call && i->callee && i->callee->name == n; };
            const bool clock = calls("__ftl_vdso_call"), spawn = calls("__ftl_spawn_clone"), ticks = is_asm(i, AsmOp::Rdtsc);
            if (!clock && !spawn && !ticks && !(i->op == Op::Syscall && asm_kind(i) == AsmOp::Syscall)) continue;
            auto number = [&](i64 v) { Inst* c = f.new_inst(Op::Const, Ty::I64); c->imm = v, b->insert_at(k++, c); return c; };
            Vec<Inst*> ops;
            if (ticks) ops = {number(1057)};
            else if (clock) ops = {number(228), i->ops[0], i->ops[1]};
            else if (spawn) ops = {number(56)};
            else ops.assign(i->ops.begin(), i->ops.end());
            while (ops.size() < 7) ops.push_back(number(0));
            i->op = Op::Call, i->callee = hunt, i->ops.assign(ops.begin(), ops.end()), f.lowered_scan = 0;
        }
}

void make_hunt(Module& m) {
    auto named = [&](const char* n) { Function* f = find_function(m, n); if (!f) fatal("internal: -fhunt: no {}", n); return f; };
    Function* start = named("__ftl_hunt_main");
    for (Inst* i : insts_of(*start)) if (i->op == Op::Call && i->callee && i->callee->name == "__ftl_hunt_program") i->callee = m.main, i->ops.assign(i->ops.begin(), i->ops.begin() + isize(m.main->params.size()));
    start->lowered_scan = 0;
    Vec<Function*> users;
    for (Function* f : m.funcs) if (!library(f) && !f->blocks.empty()) users.push_back(f);
    Vec<u8> words = list_words(m, users);
    auto global = [&](const char* name, u32 align) {
        Global g;
        g.name = name, g.align = align, m.globals.push_back(std::move(g));
        return i32(m.globals.size() - 1);
    };
    const i32 hits = global("blocks that ran", 4096), list = global("words of the program", 1);
    const u64 places = count_blocks(users, hits);
    m.globals[usize(hits)].size = u32(places + 4095 & ~u64{4095});
    Global& w = m.globals[usize(list)];
    w.size = u32(words.size()), w.data = std::move(words), w.zero = false, w.readonly = true;
    for (Global& g : m.globals) if (g.name == "__ftl_hunt_table") {
        const u64 what[3] = {0, places, 0};
        g.data.assign(reinterpret_cast<const u8*>(what), reinterpret_cast<const u8*>(what) + sizeof what), g.zero = false;
        g.relocs = {{0, -1, hits, 0}, {16, -1, list, 0}};
    }
    m.main = start;
    Function* hunt = named("__ftl_hunt_syscall");
    for (Function* f : m.funcs) if (!f->blocks.empty()) if (const String& n = f->name; !library(f) || !(n.starts_with("__ftl_hunt") || n.starts_with("__ftl_ck_"))) ask_the_hunt(*f, hunt);
    m.global_uses_ready = false;
}

}
