// What is different in a file that is compiled by itself, see exec.h: functions, classes with virtual functions and the types
// that are thrown have no numbers there, but addresses. That of a function is a variable that stands for it, and that of a
// class or a type is a record (front/sema_records.cpp, rt/runtime/pieces.c)

#include "check/exec.h"

namespace Ftl::Check {

using X = Exec;
using A = Args;

const Func* Exec::own_func(const Val& p) {
    const usize own = prog.fn_vars.size();
    if (!own && prog.library_addresses.empty()) return nullptr;
    if (const u64 k = (u64(p.i) - Program::fn_number_base) >> Program::fn_number_shift; prog.cxx && p.cint() && k < own + prog.library_addresses.size())
        return k < own ? prog.fn_vars[k].first : prog.library_addresses[k - own].first;
    return p.cptr() && !p.i && obj(p.obj).var ? func_behind(obj(p.obj).var) : nullptr;
}

const Func* Exec::func_behind(const Var* v) {
    if (by_var.empty())
        for (const auto* list : {&prog.fn_vars, &prog.library_addresses})
            for (auto [f, at] : *list) by_var.emplace(at, f);
    auto it = by_var.find(v);
    return it == by_var.end() ? nullptr : it->second;
}

// Whether f asks the class of an object that is deleted where the object begins, or for an operator delete of its own. When
// nobody knows the class, it is the one that the code names, and the answer is 0
bool Exec::asks_class(const Func* f) const {
    if (f->loc.line || prog.class_numbers.empty()) return false;
    const StringView n = interner().name(f->name);
    return n.ends_with("::__dcoff_void") || n.ends_with("::__ddel") || n.ends_with("::__mdel");
}

// Whether p is the address of a record. It fits into an int, and that is what objects and exceptions have
bool Exec::is_record(const Val& p) {
    if (p.k != VK::Ptr || !obj(p.obj).var) return false;
    if (records.empty())
        for (const Vec<Var*>* all : {&prog.class_numbers, &prog.exc_numbers}) records.insert(all->begin(), all->end());
    return records.contains(obj(p.obj).var);
}

// The classes of the objects in a global variable
void Exec::put_records(u32 id) {
    if (prog.class_words.empty()) return;
    if (class_words.empty())
        for (const Program::ClassWord& w : prog.class_words) class_words[w.object].push_back({w.offset, w.record});
    auto it = class_words.find(obj(id).var);
    if (it == class_words.end()) return;
    for (auto [at, record] : it->second) {
        const Val p = Val::ptr(global_obj(record));
        if (!obj(id).opaque && !obj(id).scalar) write(id, at, Types::int_type, p);
    }
}

static Val word(X& x, Val p, i64 at, const Type* t, const Expr* e) { return p.i += at, x.load(p, t, e); }
static bool same_place(const Val& a, const Val& b) { return a.cptr() && b.cptr() && a.obj == b.obj && a.i == b.i; }

// From where an object has its class to where it begins
static Val class_top(X& x, const Val& record, Val at, const Expr* e) {
    Val by = word(x, record, 16, Types::long_type, e);
    if (by.cint() && by.i < 0) by = word(x, at, 4, Types::int_type, e);
    if (at.k != VK::Ptr || !by.cint()) return Val::unk();
    return at.i -= by.i, at;
}

static const NativeEntry record_table[] = {
    {"__ftl_class_top", [](X& x, A& a) { return x.is_record(a[0]) ? class_top(x, a[0], a[1], a.e) : Val::unk(); }},
    {"__ftl_class_cast", [](X& x, A& a) {
        if (!x.is_record(a[0]) || !a[2].cptr() || !a[3].cint()) return Val::unk();
        for (Val w = word(x, a[0], 24, Types::ulong_type, a.e); w.cptr() && x.halt == Halt::No; w.i += 24) {
            const Val to = x.load(w, Types::ulong_type, a.e), by = word(x, w, 8, Types::long_type, a.e);
            const Val from = word(x, w, 16, Types::uint_type, a.e), how = word(x, w, 20, Types::uint_type, a.e);
            if (to.k != VK::Ptr) return Val::num(0);
            if (!same_place(to, a[2]) || !(from.i >> a[3].i & 1)) continue;
            Val p = how.i ? class_top(x, a[0], a[1], a.e) : a[1];
            if (how.i > 1) p = word(x, p, how.i - 2, Types::ulong_type, a.e);
            return p.k == VK::Ptr ? p.i += by.i, p : Val::unk();
        }
        return Val::unk();
    }},
    {"__ftl_exc_way", [](X& x, A& a) {
        if (!x.is_record(a[0]) || !a[1].cptr()) return Val::unk();
        for (Val w = a[0]; x.halt == Halt::No; w.i += 16) {
            const Val to = word(x, w, 40, Types::ulong_type, a.e);
            if (to.k != VK::Ptr) return Val::num(0);
            if (same_place(to, a[1])) return word(x, w, 48, Types::long_type, a.e);
        }
        return Val::unk();
    }},
};

// Whether the checker knows what a function of the library does without its code
bool knows(const Program& prog, const Func* f) { return Exec(prog, false).native(f).fn; }

NativeTable Exec::record_natives() { return {record_table, std::size(record_table)}; }

}
