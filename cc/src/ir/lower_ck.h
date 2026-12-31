// Included in the body of the class that lowers functions: the library calls of a program with -fchecked. What a call
// accesses is checked before it, as far as its arguments tell. The functions that find out more while they run check it
// themselves; see check_places.cpp for how they learn from where they are called.

    enum class CkPlan : u8 {
        Spans,   // the spans say it
        Length,  // strlen
        Copy,    // strcpy
        Append,  // strcat
        CopyN,   // strncpy
        AppendN, // strncat
        Texts,   // the arguments of mask are strings
        Starts,  // the arguments of mask point to something, of which the first byte is accessed at least
        Frees,
        Reallocs,
    };
    // ops[ptr] points to ops[count] elements of unit bytes, times ops[times] if that is not -1.
    struct CkSpan {
        i8 ptr = -1, count = -1, times = -1;
        u8 unit = 1;
        bool write = false;
    };
    struct CkLibrary {
        CkPlan plan;
        u8 unit = 1;
        u32 mask = 0;
        CkSpan spans[2] = {};
        bool most = false;  // the last argument limits how many characters it looks at
    };
    static const CkLibrary* ck_library(StringView name) {
        using P = CkPlan;
        constexpr bool w = true;
        static const UnorderedMap<StringView, CkLibrary> table = [] {
            UnorderedMap<StringView, CkLibrary> t = {
                {"memcpy", {P::Spans, 1, 0, {{0, 2, -1, 1, w}, {1, 2}}}},
                {"memmove", {P::Spans, 1, 0, {{0, 2, -1, 1, w}, {1, 2}}}},
                {"mempcpy", {P::Spans, 1, 0, {{0, 2, -1, 1, w}, {1, 2}}}},
                {"bcopy", {P::Spans, 1, 0, {{1, 2, -1, 1, w}, {0, 2}}}},
                {"memset", {P::Spans, 1, 0, {{0, 2, -1, 1, w}}}},
                {"bzero", {P::Spans, 1, 0, {{0, 1, -1, 1, w}}}},
                {"memcmp", {P::Spans, 1, 0, {{0, 2}, {1, 2}}}},
                {"bcmp", {P::Spans, 1, 0, {{0, 2}, {1, 2}}}},
                {"wmemcpy", {P::Spans, 1, 0, {{0, 2, -1, 4, w}, {1, 2, -1, 4}}}},
                {"wmemmove", {P::Spans, 1, 0, {{0, 2, -1, 4, w}, {1, 2, -1, 4}}}},
                {"wmempcpy", {P::Spans, 1, 0, {{0, 2, -1, 4, w}, {1, 2, -1, 4}}}},
                {"wmemset", {P::Spans, 1, 0, {{0, 2, -1, 4, w}}}},
                {"wmemcmp", {P::Spans, 1, 0, {{0, 2, -1, 4}, {1, 2, -1, 4}}}},
                {"fgets", {P::Spans, 1, 0, {{0, 1, -1, 1, w}}}},
                {"fgets_unlocked", {P::Spans, 1, 0, {{0, 1, -1, 1, w}}}},
                {"fgetws", {P::Spans, 1, 0, {{0, 1, -1, 4, w}}}},
                {"fread", {P::Spans, 1, 0, {{0, 1, 2, 1, w}}}},
                {"fread_unlocked", {P::Spans, 1, 0, {{0, 1, 2, 1, w}}}},
                {"fwrite", {P::Spans, 1, 0, {{0, 1, 2}}}},
                {"fwrite_unlocked", {P::Spans, 1, 0, {{0, 1, 2}}}},
                {"read", {P::Spans, 1, 0, {{1, 2, -1, 1, w}}}},
                {"pread", {P::Spans, 1, 0, {{1, 2, -1, 1, w}}}},
                {"recv", {P::Spans, 1, 0, {{1, 2, -1, 1, w}}}},
                {"recvfrom", {P::Spans, 1, 0, {{1, 2, -1, 1, w}}}},
                {"write", {P::Spans, 1, 0, {{1, 2}}}},
                {"pwrite", {P::Spans, 1, 0, {{1, 2}}}},
                {"send", {P::Spans, 1, 0, {{1, 2}}}},
                {"sendto", {P::Spans, 1, 0, {{1, 2}}}},
                {"qsort", {P::Spans, 1, 0, {{0, 1, 2, 1, w}}}},
                // What strings and algorithms of the C++ library are made of
                {"__ftl_str_set", {P::Spans, 1, 0, {{1, 2}}}},
                {"__ftl_str_append_raw", {P::Spans, 1, 0, {{1, 2}}}},
                {"__ftl_str_cat", {P::Spans, 1, 0, {{1, 2}, {3, 4}}}},
                {"__ftl_str_splice", {P::Spans, 1, 0, {{3, 4}}}},
                {"__ftl_str_eq_raw", {P::Spans, 1, 0, {{1, 2}}}},
                {"__ftl_str_find_raw", {P::Spans, 1, 0, {{1, 2}}}},
                {"__ftl_cmp_bytes", {P::Spans, 1, 0, {{0, 1}, {2, 3}}}},
                {"__ftl_memeq", {P::Spans, 1, 0, {{0, 2}, {1, 2}}}},
                {"__ftl_index_of", {P::Spans, 1, 0, {{0, 2}}}},
                {"__ftl_put_str", {P::Spans, 1, 0, {{0, 1}}}},
                {"__ftl_put_wide", {P::Spans, 1, 0, {{0, 1, -1, 4}}}},
                {"__ftl_fmt_str", {P::Spans, 1, 0, {{0, 1}}}},
                {"__ftl_fmt_esc", {P::Spans, 1, 0, {{0, 1}}}},
                {"__ftl_reverse", {P::Spans, 1, 0, {{0, 1, 2, 1, w}}}},
                {"__ftl_sort_i32", {P::Spans, 1, 0, {{0, 1, -1, 4, w}}}},
                {"__ftl_sort_u64", {P::Spans, 1, 0, {{0, 1, -1, 8, w}}}},
                {"__ftl_sort_u32", {P::Spans, 1, 0, {{0, 1, -1, 4, w}}}},
                {"__ftl_sort_i64", {P::Spans, 1, 0, {{0, 1, -1, 8, w}}}},
                {"__ftl_sort_f64", {P::Spans, 1, 0, {{0, 1, -1, 8, w}}}},
                {"__ftl_vec_insert_copy", {P::Spans, 1, 0, {{2, 3, 4}}}},
                {"memrchr", {P::Spans, 1, 0, {{0, 2}}}},
                {"strftime", {P::Spans, 1, 0, {{0, 1, -1, 1, w}}}},
                {"__ftl_str_set_cstr", {P::Texts, 1, 2}},
                {"__ftl_str_append_cstr", {P::Texts, 1, 2}},
                {"strlen", {P::Length, 1}},
                {"wcslen", {P::Length, 4}},
                {"strcpy", {P::Copy, 1}},
                {"stpcpy", {P::Copy, 1}},
                {"wcscpy", {P::Copy, 4}},
                {"wcpcpy", {P::Copy, 4}},
                {"strcat", {P::Append, 1}},
                {"wcscat", {P::Append, 4}},
                {"strncpy", {P::CopyN, 1}},
                {"stpncpy", {P::CopyN, 1}},
                {"wcsncpy", {P::CopyN, 4}},
                {"wcpncpy", {P::CopyN, 4}},
                {"strncat", {P::AppendN, 1}},
                {"wcsncat", {P::AppendN, 4}},
                {"free", {P::Frees}},
                {"realloc", {P::Reallocs}},
            };
            for (StringView n : {"strdup", "getenv", "perror", "remove", "unlink", "rmdir", "chdir", "opendir", "mkdir",
                                 "open", "open64", "creat", "access", "stat", "lstat", "putenv", "execv", "execvp", "execl",
                                 "execlp", "execle", "execve", "inet_addr", "unsetenv"})
                t.insert({n, {P::Texts, 1, 1}});
            for (StringView n : {"fopen", "fopen64", "popen", "rename", "link", "symlink", "setenv"}) t.insert({n, {P::Texts, 1, 3}});
            t.insert({"wcsdup", {P::Texts, 4, 1}});
            for (StringView n : {"strcmp", "strcasecmp", "strcoll", "strstr", "strcasestr", "strspn",
                                 "strcspn", "strpbrk"})
                t.insert({n, {P::Starts, 1, 3}});
            for (StringView n : {"wcscmp", "wcscoll", "wcsstr", "wcsspn", "wcscspn", "wcspbrk"})
                t.insert({n, {P::Starts, 4, 3}});
            for (StringView n : {"strchr", "strrchr", "strchrnul", "index", "rindex", "atoi", "atol",
                                 "atoll", "atof", "strtol", "strtoul", "strtoll", "strtoull", "strtod", "strtof", "strtold"})
                t.insert({n, {P::Starts, 1, 1}});
            for (StringView n : {"wcschr", "wcsrchr", "wcstol", "wcstoul", "wcstoll", "wcstoull", "wcstod"})
                t.insert({n, {P::Starts, 4, 1}});
            for (StringView n : {"strncmp", "strncasecmp"}) t.insert({n, {P::Starts, 1, 3, {}, true}});
            for (StringView n : {"memchr", "strnlen", "strndup"}) t.insert({n, {P::Starts, 1, 1, {}, true}});
            for (StringView n : {"wmemchr", "wcsnlen"}) t.insert({n, {P::Starts, 4, 1, {}, true}});
            t.insert({"wcsncmp", {P::Starts, 4, 3, {}, true}});
            return t;
        }();
        auto it = table.find(name);
        return it == table.end() ? nullptr : &it->second;
    }

    // These are instructions, and what their first argument points to is accessed. The C library uses them too, for its own variables.
    static bool ck_atomic(StringView name) {
        name = name.substr(0, name.find('<'));
        return name.starts_with("__atomic_") || name.starts_with("__sync_") || name == "__ftl_tobits"
            || any_of(InitList<StringView>{"cas", "load", "store", "xchg", "fetch", "swap", "byte", "wrap", "eq"}, [&](StringView n) { return name.starts_with("__ftl_a") && name.substr(7) == n; });
    }
    Inst* ck_call(CkFn k, Ty ty, InitList<Inst*> args) {
        Inst* c = emit(Op::Call, ty, args);
        c->callee = func_of(prog_.ck[usize(k)]);
        return c;
    }
    // Where the program is, for a report. The library's own functions have no such place.
    Inst* ck_site(SrcLoc loc, char kind = 'w') {
        if (src_->runtime) return iconst(0, ptr_ty);
        Inst* at = emit(Op::StrAddr, ptr_ty);
        names_addr_ = true;
        ub_sites_.push_back({at, ck_where(loc, kind)});
        return at;
    }
    Inst* ck_sum(Inst* a, Inst* b) { return b->is_const() && !b->imm ? a : emit(Op::Add, Ty::I64, {a, b}); }
    Inst* ck_bytes(Inst* n, u32 unit) { return unit == 1 ? n : emit(Op::Shl, Ty::I64, {n, iconst(std::countr_zero(unit), Ty::I64)}); }
    // A count that an argument gives. One that is negative as an int is none.
    Inst* ck_count(Inst* n) {
        if (n->ty == Ty::I64) return n;
        if (n->is_const()) return iconst(max<i64>(n->imm, 0), Ty::I64);
        return emit(Op::Select, Ty::I64, {emit(Op::Sgt, Ty::I32, {n, iconst(0, n->ty)}), emit(Op::SExt, Ty::I64, {n}), iconst(0, Ty::I64)});
    }
    // May n bytes at a be accessed?
    void ck_span(Inst* a, Inst* n, bool write, SrcLoc loc) {
        if (n->is_const() && u64(n->imm) <= check_max_size) {
            if (n->imm) ck_at(a, u64(n->imm), write, loc);
            return;
        }
        ck_place(emit(Op::Check, Ty::None, {a, ck_root(a), n}), 0, write, loc);
    }
    // The length of the string at s, which has to end inside of its object, or after most characters.
    Inst* ck_length(Inst* s, u32 unit, SrcLoc loc, Inst* most = nullptr) {
        if (most && !most->is_const()) {
            Inst* any = emit(Op::Ne, Ty::I32, {most, iconst(0, Ty::I64)});
            ck_span(s, emit(Op::Select, Ty::I64, {any, iconst(unit, Ty::I64), iconst(0, Ty::I64)}), false, loc);
        } else if (!most || most->imm) {
            ck_at(s, unit, false, loc);
        }
        Inst* n = most ? ck_call(unit == 1 ? CkFn::Strnlen : CkFn::Wcsnlen, Ty::I64, {s, most})
                       : ck_call(unit == 1 ? CkFn::Strlen : CkFn::Wcslen, Ty::I64, {s});
        Inst* all = ck_sum(n, iconst(1, Ty::I64));
        if (most) all = emit(Op::Select, Ty::I64, {emit(Op::Ult, Ty::I32, {n, most}), all, most});
        ck_span(s, ck_bytes(all, unit), false, loc);
        return n;
    }
    void ck_library_call(Inst* c, SrcLoc loc) {
        const CkLibrary* l = ck_library(c->callee->name);
        if (!l || (src_->runtime && (l->plan == CkPlan::Frees || l->plan == CkPlan::Reallocs))) return;  // which is its own business
        auto& ops = c->ops;
        switch (l->plan) {
            case CkPlan::Spans:
                for (const CkSpan& s : l->spans) {
                    if (s.ptr < 0 || usize(max(s.ptr, max(s.count, s.times))) >= ops.size()) continue;
                    Inst* n = ck_count(ops[s.count]);
                    if (s.times >= 0) {
                        Inst* m = ck_count(ops[s.times]);
                        n = m->is_const() && m->imm == 1 ? n : n->is_const() && n->imm == 1 ? m : emit(Op::Mul, Ty::I64, {n, m});
                    }
                    ck_span(ops[s.ptr], ck_bytes(n, s.unit), s.write, loc);
                }
                return;
            case CkPlan::Length: {
                if (ops.size() != 1) return;
                Inst* n = ck_length(ops[0], l->unit, loc);
                c->set_op(Op::Add);
                c->callee = nullptr;
                ops.clear(), ops.push_back(n), ops.push_back(iconst(0, Ty::I64));
                return;
            }
            case CkPlan::Copy: {
                if (ops.size() != 2) return;
                Inst* all = ck_bytes(ck_sum(ck_length(ops[1], l->unit, loc), iconst(1, Ty::I64)), l->unit);
                ck_span(ops[0], all, true, loc);
                if (c->callee->name[c->callee->name.size() - 4] == 'p') return;  // stpcpy
                c->callee = func_of(prog_.ck[usize(CkFn::Memmove)]);
                ops.push_back(all);
                return;
            }
            case CkPlan::Append: {
                if (ops.size() != 2) return;
                Inst *at = ck_length(ops[0], l->unit, loc), *n = ck_sum(ck_length(ops[1], l->unit, loc), iconst(1, Ty::I64));
                ck_span(ops[0], ck_bytes(ck_sum(at, n), l->unit), true, loc);
                c->callee = func_of(prog_.ck[usize(CkFn::Append)]);
                Inst *d = ops[0], *s = ops[1];
                ops.clear();
                for (Inst* o : {d, ck_bytes(at, l->unit), s, ck_bytes(n, l->unit)}) ops.push_back(o);
                return;
            }
            case CkPlan::CopyN:
                if (ops.size() != 3) return;
                ck_length(ops[1], l->unit, loc, ops[2]);
                ck_span(ops[0], ck_bytes(ops[2], l->unit), true, loc);
                return;
            case CkPlan::AppendN: {
                if (ops.size() != 3) return;
                Inst *at = ck_length(ops[0], l->unit, loc), *n = ck_length(ops[1], l->unit, loc, ops[2]);
                ck_span(ops[0], ck_bytes(ck_sum(ck_sum(at, n), iconst(1, Ty::I64)), l->unit), true, loc);
                return;
            }
            case CkPlan::Texts:
            case CkPlan::Starts:
                if (l->most && !(ops.back()->is_const() && ops.back()->imm)) return;
                for (usize k = 0; k < ops.size() && l->mask >> k; ++k) {
                    if (!(l->mask >> k & 1)) continue;
                    if (l->plan == CkPlan::Texts) ck_length(ops[k], l->unit, loc);
                    else ck_at(ops[k], l->unit, false, loc);
                }
                return;
            case CkPlan::Frees:
            case CkPlan::Reallocs:
                c->callee = func_of(prog_.ck[usize(l->plan == CkPlan::Frees ? CkFn::Free : CkFn::Realloc)]);
                ops.push_back(ck_site(loc));
        }
    }
