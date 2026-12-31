// Where in the program a bug is that a check in the C++ library finds: at the call that led there. A call from the program
// into the library has a place (Function::places). When the library's code becomes a part of the program, its checks and the
// calls in it get that place. Where a call stays a call, the place is passed at run time, in __ftl_ck_at.
#include "ir/builder.h"
#include "ir/checks.h"
#include "ir/passes.h"
#include "ir/util.h"

namespace Ftl::IR {

static bool gives_up(StringView name) { return hunt && (name == "abort" || name == "__ftl_assert_fail"); }
// These functions of the runtime check by themselves what the program gives to them.
bool tells_where(StringView name) {
    static const UnorderedSet<StringView> names = {"__ftl_put_fmt_cstr", "__ftl_put_fmt_str", "__ftl_fprint_s", "__ftl_printf", "printf",
        "vprintf", "fprintf", "vfprintf", "dprintf", "vdprintf", "sprintf", "vsprintf", "snprintf", "vsnprintf", "asprintf", "vasprintf",
        "wprintf", "vwprintf", "fwprintf", "vfwprintf", "swprintf", "vswprintf", "__ftl_sink_open", "__ftl_sink_close", "puts", "fputs",
        "fputs_unlocked", "fputws", "scanf", "vscanf", "fscanf", "vfscanf", "sscanf", "vsscanf", "wscanf", "vwscanf", "fwscanf",
        "vfwscanf", "swscanf", "vswscanf", "__ftl_scanf", "__ftl_scan_i32", "__ftl_scan_i64", "__ftl_scan_f64", "__ftl_scan_char",
        "__ftl_scan_word", "__ftl_hard_index"};
    return names.contains(name) || gives_up(name);
}

void settle_places(Module& m) {
    UnorderedMap<u32, u32> written;  // the string that names the same place, but for a write. 0: not in the program
    u32 read = 0;                    // not in the program
    auto string = [&](String s) { m.strings.push_back(std::move(s)), m.string_used.push_back(true); return u32(m.strings.size()); };
    Vec<Function*> tell;
    UnorderedMap<const Function*, Vec<Function*>> callers;
    for (Function* f : m.funcs) {
        f->tells = f->is_runtime ? f->name.starts_with("__ftl_ck_bad_") || f->name == "__ftl_ck_argument" || f->name == "__ftl_fnptr_raw" || gives_up(f->name) : false;
        for (Inst* i : insts_of(*f)) {
            if (i->op == Op::Check && check_site(i) & check_of_call) {
                const u32 at = check_site(i) & (check_of_call_writes - 1);
                const bool writes = (check_site(i) & check_of_call_writes) != 0;
                u32& s = writes ? written[at] : read;
                if (!s && (writes || !at)) s = string((writes ? "w" : "r") + (at ? m.strings[at - 1].substr(1) : String()));
                set_imm(i, check_imm(check_mode(i), check_size(i), check_need(i), at && !writes ? at : s)), f->tells |= !at;
            }
            if (i->op == Op::Call && i->callee && !f->place(i)) callers[i->callee].push_back(f);
        }
        if (f->tells) tell.push_back(f);
    }
    for (Function* f : m.externs) if ((f->tells = f->is_runtime || f->name.ends_with(".dispatch"))) tell.push_back(f);  // their code is in another piece of the program
    while (!tell.empty()) for (Function* f : callers[take_back(tell)]) if (!f->tells) f->tells = true, tell.push_back(f);
    Function *from = find_function(m, "__ftl_ck_from"), *back = find_function(m, "__ftl_ck_calls");
    if (!from || !back) return;
    for_each_function(m, m.funcs, [&](Function& f) {
        if (!f.places) return;
        Vec<Inst*> made;
        for (Block* b : f.blocks) for (usize k = 0; k < b->insts.size(); ++k) {
            Inst* c = b->insts[k];
            const u32 at = c->op == Op::Call && c->callee && (c->callee->tells || c->callee->by_address) && !c->musttail ? f.place(c) : 0;
            if (!at) continue;
            IRBuilder in = IRBuilder(f).at(b, k);
            Inst* s = in.make(Op::StrAddr, ptr_ty);
            s->imm = at - 1;
            Inst* before = in.make(Op::Call, ptr_ty, {s});
            before->callee = from, k = b->index_of(c);
            if (!from->blocks.empty()) made.push_back(before);  // else it is in another piece of the program
            if (b->insts[k + 1]->op == Op::Unreachable) continue;
            Inst* after = IRBuilder(f).at_index(b, k + 1).make(Op::Call, Ty::None, {before});
            after->callee = back, ++k;
            if (!back->blocks.empty()) made.push_back(after);
        }
        f.places = nullptr;
        if (!made.empty()) inline_call_sites(f, made);
        f.lowered_scan = 0, list_calls(f);
    });
}

}
