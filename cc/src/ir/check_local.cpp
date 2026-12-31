// The checks of -fchecked that need no loop to be decided: those of a known object, those that repeat an earlier check, and
// how the others find out whether the precise check is needed.
#include "ir/alive.h"
#include "ir/builder.h"
#include "ir/cfg.h"
#include "ir/checks.h"
#include "ir/passes.h"
#include "ir/util.h"

namespace Ftl::IR {

// Functions of the C library that loops call and that free nothing. In a piece of a program (support/separate.h) their code is
// not there to find that out.
static bool frees_nothing(StringView name) {
    static const UnorderedSet<StringView> names = {"memcmp", "memchr", "memrchr", "memmem", "memcpy", "memmove", "memset", "mempcpy",
        "bcmp", "bcopy", "bzero", "strlen", "strnlen", "strcmp", "strncmp", "strcasecmp", "strncasecmp", "strcoll", "strchr",
        "strrchr", "strchrnul", "strstr", "strcasestr", "strspn", "strcspn", "strpbrk", "strtok", "strtok_r", "strsep", "strcpy",
        "strncpy", "stpcpy", "stpncpy", "strcat", "strncat", "wcslen", "wcsnlen", "wcscmp", "wcsncmp", "wcschr", "wcsrchr",
        "wmemcmp", "wmemchr", "wmemcpy", "wmemmove", "wmemset", "wcscpy", "wcsncpy", "wcscat", "isalnum", "isalpha", "isblank",
        "iscntrl", "isdigit", "isgraph", "islower", "isprint", "ispunct", "isspace", "isupper", "isxdigit", "tolower", "toupper",
        "atoi", "atol", "atoll", "strtol", "strtoul", "strtoll", "strtoull", "abs", "labs", "llabs", "rand", "srand", "sin", "cos",
        "tan", "asin", "acos", "atan", "atan2", "sinh", "cosh", "tanh", "exp", "exp2", "expm1", "log", "log2", "log10", "log1p",
        "pow", "sqrt", "cbrt", "hypot", "floor", "ceil", "round", "trunc", "rint", "nearbyint", "lround", "llround", "lrint",
        "fmod", "remainder", "ldexp", "frexp", "modf", "fabs", "fmin", "fmax", "sinf", "cosf", "tanf", "atanf", "atan2f", "expf",
        "logf", "powf", "sqrtf", "hypotf", "floorf", "ceilf", "roundf", "truncf", "fmodf", "fabsf", "fminf", "fmaxf", "__ftl_sincos2",
        "__ftl_sincosf2", "__ftl_ck_length", "__ftl_ck_wide_length", "__ftl_ck_given", "__ftl_ck_argument", "__ftl_ck_from", "__ftl_ck_calls", "__ftl_ck_made",
        "__ftl_ck_append", "__ftl_ck_stack_object", "__ftl_ck_stack_release", "__ftl_ubsan"};
    return names.contains(name);
}

// Which functions may free a heap object of the program? Those of the C library free only what they made themselves, unless
// that is their purpose, they call back, or they move the elements of a container.
void find_frees(Module& m) {
    static constexpr StringView frees[] = {"free", "realloc", "reallocarray", "free_sized", "free_aligned_sized", "getline",
        "getdelim", "__ftl_free_later", "__ftl_ck_retire", "__ftl_ck_release", "__ftl_ck_free", "__ftl_ck_free_at", "__ftl_ck_delete", "__ftl_ck_realloc",
        "__ftl_ck_realloc_at"};
    UnorderedMap<const Function*, Vec<Function*>> callers, inside;  // inside: those of the C library, of each other
    Vec<Function*> work;
    Vec<const Function*> moves;
    for (Function* f : m.funcs) {
        if (f->is_runtime && f->name == "__ftl_free_later") moves.push_back(f);
        bool c_library = f->c_runtime && !f->user_body;
        f->may_free = c_library && contains(frees, StringView(f->name));
        f->comes_back = f->is_runtime && returns_twice(f->name);
        for (Function* g : f->fnptr_table)
            if (g) callers[g].push_back(f);
        for (const Inst* i : insts_of(*f)) {
            if (i->op != Op::Call) continue;
            if (!i->callee) f->may_free = true;
            else if (!c_library || !i->callee->c_runtime || i->callee->user_body || !i->callee->fnptr_table.empty())
                callers[i->callee].push_back(f);
            else inside[i->callee].push_back(f);
        }
        if (f->may_free) work.push_back(f);
    }
    while (!moves.empty()) for (Function* c : inside[take_back(moves)]) if (!c->may_free) c->may_free = true, work.push_back(c), moves.push_back(c);
    for (Function* f : m.externs) {
        f->may_free = !f->c_runtime || f->user_body || !frees_nothing(f->name);
        if (f->may_free) work.push_back(f);
    }
    while (!work.empty()) {
        const Function* f = take_back(work);
        auto it = callers.find(f);
        if (it == callers.end()) continue;
        for (Function* c : it->second)
            if (!c->may_free) c->may_free = true, work.push_back(c);
    }
    if constexpr (edit_stamps)
        for (const Function* f : m.funcs)
            if (f->c_runtime && !f->user_body && f->may_free && frees_nothing(f->name)) fatal("internal: '{}' does free memory", f->name);
    // Which functions of the C library call one of the program? And which check what they are given, by themselves or in a
    // function that they give it to? The locals that go to one of those have to be known, too.
    Vec<Function*> library;
    for (Function* f : m.funcs) {
        if (!f->c_runtime || f->user_body) continue;
        f->calls_back = !f->fnptr_table.empty() || any_inst(*f, [](const Inst* i) {
            return i->op == Op::Call && (!i->callee || !i->callee->c_runtime || i->callee->user_body);
        });
        f->checked_args = f->name == "__ftl_ck_given" || f->name == "__ftl_ck_argument";
        if (!f->calls_back) library.push_back(f);
    }
    for (bool grew = true; grew;) {
        grew = false;
        for (Function* f : library)
            if (!f->calls_back && any_inst(*f, [](const Inst* i) { return i->op == Op::Call && i->callee->calls_back; }))
                f->calls_back = grew = true;
    }
    for (bool grew = true; grew;) {
        grew = false;
        for (Function* f : m.funcs) {
            if (!f->c_runtime || f->user_body) continue;
            for (const Inst* i : insts_of(*f)) {
                if (i->op != Op::Call || !i->callee) continue;
                for (u32 left = i->callee->checked_args; left; left &= left - 1) {
                    usize k = usize(std::countr_zero(left));
                    if (k >= i->ops.size()) break;
                    Vec<const Inst*> from = {i->ops[k]};
                    for (usize at = 0; at < from.size(); ++at) {
                        const Inst* v = from[at];
                        if (v->op == Op::Alloca) f->checked_locals = true;
                        if (v->op == Op::Arg && v->imm < 16 && !(f->checked_args >> v->imm & 1)) f->checked_args |= u16(1u << v->imm), grew = true;
                        if (v->op == Op::Add || v->op == Op::Sub || v->op == Op::Phi || v->op == Op::Select)
                            for (const Inst* o : v->ops)
                                if (!contains(from, o)) from.push_back(o);
                    }
                }
            }
        }
    }
}

// Drops the checks of an object that is known at a distance that is known, if they pass. Before a local variable can go into
// registers, the checks that use its address have to go.
bool drop_proven_checks(const Module* m, Function& f) {
    usize dropped = 0;
    for (Block* b : f.blocks)
        dropped += b->erase_if([&](Inst* i) {
            if (i->op == Op::Call && i->callee && i->ty == Ty::None && i->callee->name == "__ftl_ck_given") {
                // The library's own check of an argument.
                auto [root, off] = base_offset(static_cast<const Inst*>(i->ops[0]), false);
                const Inst* n = i->ops[1];
                return n->is_const() && u64(n->imm) <= check_max_size && within(off, u32(n->imm), 0, object_size(m, root));
            }
            if (i->op != Op::Check) return false;
            if (const Inst* n = check_var_size(i)) {
                if (!n->is_const() || check_mode(i) != CheckMode::Full || u64(n->imm) > check_max_size) return false;
                if (!n->imm) return true;
                set_imm(i, check_imm(CheckMode::Full, u32(n->imm), 0, check_site(i)));
                set_operands(i, {i->ops[0], i->ops[1]});
            }
            auto [root, off] = base_offset(static_cast<const Inst*>(i->ops[0]), false);
            return within(off, check_size(i), 0, object_size(m, root));
        });
    return dropped != 0;
}

namespace {

// Bytes, counted from a value, that the checks so far have shown to be inside of one object that is alive.
struct Bytes {
    i64 lo, hi;
};
struct Covered {
    const Module& m;
    Function& f;
    WhileAlive<Bytes> alive;
    bool changed = false;

    Covered(const Module& module, Function& fn) : m(module), f(fn), alive(fn) {}

    static bool may_leave(const Inst* i) { return i->op == Op::Call || i->op == Op::Syscall; }

    // An access that a check stands for: what the report says about it.
    struct Part {
        i64 off;
        u32 size;
        String place;
    };
    // Adds what check i stands for, whose first byte is at off.
    void add_parts(Vec<Part>& parts, const Inst* i, i64 off) const {
        u32 site = check_site(i);
        if (!site) return;
        if (site < check_own_site) return parts.push_back({off, check_size(i), m.strings[site - 1]});
        const Vec<u8>& c = f.local_consts[site - check_own_site];
        StringView s(reinterpret_cast<const char*>(c.data()) + 1, c.size() - 2), file;
        for (usize end; !s.empty(); s.remove_prefix(end + 1)) {
            end = s.find('\n');
            if (s[0] == 'f') {
                file = s.substr(1, end - 1);
                continue;
            }
            usize a = s.find(','), b = s.find(',', a + 1);
            i64 at = 0;
            u32 n = 0;
            std::from_chars(s.data() + 1, s.data() + a, at), std::from_chars(s.data() + a + 1, s.data() + b, n);
            parts.push_back({off + at, n, String(1, s[0]).append(file).append(s.substr(b + 1, end - b - 1))});
        }
    }
    // The site of a check that stands for all of these. Its first byte is at lo.
    u32 site_of(const Vec<Part>& parts, i64 lo) const {
        String s = "m";
        StringView file;
        for (usize k = 0; k < parts.size(); ++k) {
            const Part& p = parts[k];
            if (any_of(Span(parts.data(), k), [&](const Part& q) { return q.off <= p.off && p.off + p.size <= q.off + q.size; })) continue;
            StringView place = StringView(p.place).substr(1);
            usize line = place.rfind(':', place.rfind(':') - 1) + 1;
            if (StringView in = place.substr(0, line); in != file) s += 'f', s += in, s += '\n', file = in;
            s += p.place[0], s += std::to_string(p.off - lo), s += ',', s += std::to_string(p.size), s += ',';
            s += place.substr(line), s += '\n';
        }
        s += '\0';
        return check_own_site + u32(-1 - pool_constant(m, f, reinterpret_cast<const u8*>(s.data()), u32(s.size())));
    }

    // Makes one check of those that follow each other for certain: the first covers the others.
    void join(Block* b, usize at) {
        Inst* i = b->insts[at];
        auto [from, off] = pointer_offset(i->ops[0]);
        i64 lo = off, hi = off + check_size(i);
        const Block* x = b;
        u8 aligned = i->align_log, pointer = aligned & (check_whole | check_solid);  // of the first byte of i, and of its pointer
        Vec<Part> parts;
        for (usize k = at + 1, n = 0; n < 400; ++k, ++n) {
            if (k == x->insts.size()) {
                // A check that is a branch does not end the walk: its other side stops the program.
                if (x->succs.size() != 2) break;
                const Block* on = stops_program(x->succs[0]) ? x->succs[1] : stops_program(x->succs[1]) ? x->succs[0] : nullptr;
                if (!on || on->preds.size() != 1) break;
                x = on, k = ~usize{0};
                continue;
            }
            const Inst* c = x->insts[k];
            if (may_leave(c)) break;
            if (c->op != Op::Check || check_var_size(c) || check_mode(c) != CheckMode::Full) continue;
            auto [from2, off2] = pointer_offset(static_cast<const Inst*>(c->ops[0]));
            if (from2 != from) continue;
            if ((c->align_log & 7) > (aligned & 7)) aligned = check_aligned_at(c->align_log, off - off2);
            if (c->ops[1] == i->ops[1] && c->align_log & check_whole) pointer |= c->align_log & (check_whole | check_solid);
            i64 lo2 = min(lo, off2), hi2 = max(hi, off2 + check_size(c));
            if (hi2 - lo2 > check_max_size || (lo2 == lo && hi2 == hi)) continue;
            if (parts.empty()) add_parts(parts, i, off);
            add_parts(parts, c, off2);
            lo = lo2, hi = hi2;
        }
        if (u8 all = check_aligned_at(aligned, lo - off) | pointer; all != i->align_log) i->align_log = all, touch(i);
        if (lo == off && hi == off + check_size(i)) return;
        if (lo != off) {
            IRBuilder here = IRBuilder(f).at_index(b, at);
            set_operand(i, 0, lo ? here.make(Op::Add, Ty::I64, {from, here.constant(Ty::I64, lo)}) : from);
        }
        set_imm(i, check_imm(CheckMode::Full, u32(hi - lo), 0, parts.empty() ? check_site(i) : site_of(parts, lo)));
    }

    void block(Block* b) {
        for (usize k = 0; k < b->insts.size(); ++k) {
            Inst* i = b->insts[k];
            alive.at(b, i);
            if (i->op != Op::Check || check_var_size(i) || check_mode(i) != CheckMode::Full) continue;
            auto [from, off] = pointer_offset(i->ops[0]);
            const Bytes* x = alive.find(from);
            if (x && off >= x->lo && off + check_size(i) <= x->hi) {
                b->erase_at(k--);
                changed = true;
                continue;
            }
            usize n = b->insts.size();
            join(b, k);
            k = b->insts[k] == i ? k : k + (b->insts.size() - n);
            while (b->insts[k] != i) ++k;
            auto [from2, off2] = pointer_offset(i->ops[0]);
            i64 lo = off2, hi = off2 + check_size(i);
            if (const Bytes* y = alive.find(from2)) lo = min(lo, y->lo), hi = max(hi, y->hi);
            alive.learn(from2, {lo, hi});
        }
    }

    void run() { alive.run([&](Block* b) { block(b); }); }
};

// Gives each check the cheapest test that tells when the precise check is not needed.
struct Settler {
    struct Loop {
        Block* h;
        Block* pre;
        i32 parent;
        bool frees;
    };
    struct Known {
        const Inst* root;
        const Block* at;
        u32 size;
        u8 shift;
        Inst* limit;
    };
    struct Need {
        const Block* at;
        Vec<Inst*> parts;
        i64 off;
        u32 least;
        Inst* number;
    };
    // Checks of what is at a constant distance from one value, with nothing in between that may free it. The first one finds out
    // how much the object has from that value on and keeps the number that says so (see Op::Check). The others compare with it.
    // They must not be further to the front than the first: what is there was not looked at.
    struct Shared {
        Inst* first;
        i64 from;
        f64 cost, uses = 0;
    };
    const Module& m;
    Function& f;
    Vec<Loop> loops;
    Vec<i32> loop_of;
    Vec<Shared> shared;
    InstMap<i32> shares;    // what a check belongs to
    InstMap<i32> based_on;  // what its pointer belongs to, if the distance from that is not constant
    Vec<Known> limits;
    Vec<Need> needs;
    Vec<const Inst*> active;
    bool new_blocks = false;

    Settler(const Module& mod, Function& fn) : m(mod), f(fn), shares(fn, -1), based_on(fn, -1) {}

    // The blocks that s is on a way around with, if one can get to them by other ways than through s: goto makes such loops.
    // Interpreters have them.
    void find_tangle(Block* s) {
        Vec<u8> from(f.blocks.size(), 0);
        Vec<Block*> work{s}, body;
        while (!work.empty())
            for (Block* x : take_back(work)->succs)
                if (!from[x->id]) from[x->id] = 1, work.push_back(x);
        work.push_back(s);
        from[s->id] |= 2;
        bool frees = false;
        Block* pre = s;
        while (!work.empty()) {
            Block* x = take_back(work);
            body.push_back(x), pre = common_dominator(pre, x);
            frees |= any_of(x->insts, [](const Inst* i) { return may_free(i); });
            for (Block* p : x->preds)
                if (from[p->id] == 1) from[p->id] = 3, work.push_back(p);
        }
        while (from[pre->id] == 3) pre = pre->idom;
        i32 me = i32(loops.size());
        loops.push_back({nullptr, pre, loop_of[s->id], frees});
        for (const Block* x : body) loop_of[x->id] = me;
    }

    void find_loops() {
        loop_of.assign(f.blocks.size(), -1);
        Vec<Block*> latches, outside, body;
        Vec<u8> mark(f.blocks.size(), 0);
        for (usize hi = 0, nb = f.blocks.size(), tangles = 0; hi < nb; ++hi) {
            Block* h = f.blocks[hi];
            if (tangles < 8 && (loop_of[h->id] < 0 || loops[loop_of[h->id]].h)
                && any_of(h->preds, [&](const Block* p) { return p->rpo >= h->rpo && !dominates(h, p); }))
                find_tangle(h), ++tangles;
            loop_entries(h, latches, outside);
            if (latches.empty()) continue;
            loop_body(h, latches, body, mark);
            bool frees = false;
            for (const Block* x : body) {
                mark[x->id] = 0;
                if (!frees) frees = any_of(x->insts, [](const Inst* i) { return may_free(i); });
            }
            i32 parent = loop_of[h->id], me = i32(loops.size());
            loops.push_back({h, outside.size() == 1 ? outside[0] : nullptr, parent, frees});
            for (const Block* x : body) loop_of[x->id] = me;
        }
    }
    bool inside(const Block* b, i32 l) const {
        for (i32 k = loop_of[b->id]; k >= 0; k = loops[k].parent)
            if (k == l) return true;
        return false;
    }

    // The logarithm of a power of 2 that v is a multiple of, up to 3
    static u32 multiple_of(const Inst* v, int depth = 4) {
        if (v->is_const()) return v->imm ? min(3u, u32(std::countr_zero(u64(v->imm)))) : 3;
        if (!depth) return 0;
        auto of = [&](usize k) { return multiple_of(v->ops[k], depth - 1); };
        switch (v->op) {
            case Op::Shl: return v->ops[1]->is_const() ? min(3u, of(0) + u32(v->ops[1]->imm & 63)) : 0;
            case Op::Mul: return min(3u, of(0) + of(1));
            case Op::Add:
            case Op::Sub: return min(of(0), of(1));
            case Op::And: return max(of(0), of(1));
            case Op::SExt:
            case Op::ZExt:
            case Op::Neg: return of(0);
            default: return 0;
        }
    }

    // The value that the pointer v was made from, through additions and around loops.
    Inst* root_of(Inst* v) {
        Inst* r = nearest_root(v);
        if (r->op != Op::Phi) return r;
        // One of many phis that lead to each other, as in an interpreter.
        SmallVec<Inst*, 16> seen;
        Inst* only = nullptr;
        seen.push_back(r);
        for (usize k = 0; k < seen.size(); ++k)
            for (Inst* o : seen[k]->ops) {
                while (Inst* p = pointer_operand(o)) o = p;
                if (o->op != Op::Phi) {
                    if (only && only != o) return r;
                    only = o;
                } else if (!contains(seen, o)) {
                    if (seen.size() == 64) return r;
                    seen.push_back(o);
                }
            }
        return only ? only : r;
    }
    Inst* nearest_root(Inst* v, int depth = 6) {
        for (;;) {
            if (Inst* p = pointer_operand(v)) {
                v = p;
                continue;
            }
            if (v->op != Op::Phi || !depth || contains(active, v)) return v;
            Inst* r = nullptr;
            active.push_back(v);
            for (Inst* o : v->ops) {
                Inst* x = nearest_root(o, depth - 1);
                if (x == v || x == r) continue;
                if (r) {
                    r = nullptr;
                    break;
                }
                r = x;
            }
            active.pop_back();
            if (!r) return v;
            v = r;
        }
    }

    // a = root + the sum of parts + off?
    static bool distance(Inst* a, const Inst* root, SmallVec<Inst*, 4>& parts, i64& off, int depth = 8) {
        if (a == root) return true;
        if (a->op != Op::Add || a->ty != Ty::I64 || !depth) return false;
        if (a->ops[1]->is_const()) {
            i64 sum = 0;
            if (__builtin_add_overflow(off, a->ops[1]->imm, &sum)) return false;
            off = sum;
            return distance(a->ops[0], root, parts, off, depth - 1);
        }
        for (int s = 0; s < 2; ++s) {
            i64 o = off;
            usize n = parts.size();
            if (distance(a->ops[s], root, parts, o, depth - 1)) {
                off = o;
                parts.push_back(a->ops[1 - s]);
                return true;
            }
            parts.resize(n);
        }
        return false;
    }

    // Where can the limit of root be found out, once for a whole loop? The check is in b.
    i32 outermost(const Inst* root, const Block* b) const {
        i32 best = -1;
        for (i32 l = loop_of[b->id]; l >= 0; l = loops[l].parent) {
            if (inside(root->block, l) || loops[l].frees) break;
            if (loops[l].pre && freq_of(f, b).freq > 2.5f * freq_of(f, loops[l].pre).freq) best = l;  // it takes longer than two checks
        }
        return best;
    }
    Block* above_loops(const Inst* root, const Block* b) {
        i32 best = outermost(root, b);
        return best < 0 ? nullptr : above(best);
    }
    // The block before a loop, which leads only there.
    Block* above(i32 k) {
        Loop& l = loops[k];
        if (!l.h) return l.pre;
        Block* pre = dedicated_preheader(f, l.h, l.pre);
        if (pre != l.pre) {
            new_blocks = true;
            if (usize(pre->id) >= loop_of.size()) loop_of.resize(usize(pre->id) + 1, -1);
            loop_of[pre->id] = l.parent;
            l.pre = pre;
        }
        return pre;
    }

    // How many offsets from root an access of size bytes can have, in units of 1 << shift bytes.
    Inst* make_limit(Inst* root, u32 size, u8 shift, Block* at, IRBuilder& b, u8 aligned) {
        Inst* n = nullptr;
        for (const Known& k : limits)
            if (at && !n && k.root == root && k.at == at && !k.shift && k.size <= size) n = k.limit, size -= k.size;
        if (!n) {
            n = b.make(Op::Avail, Ty::I64, {root});
            n->align_log = aligned;
            set_imm(n, check_imm(CheckMode::Full, size));
        } else if (size) {  // a larger access has fewer
            Inst* less = b.constant(Ty::I64, size);
            n = b.make(Op::Select, Ty::I64, {b.make(Op::Ugt, Ty::I32, {n, less}), b.make(Op::Sub, Ty::I64, {n, less}), b.constant(Ty::I64, 0)});
        }
        if (!shift) return n;
        Inst* up = b.make(Op::Add, Ty::I64, {n, b.constant(Ty::I64, (i64{1} << shift) - 1)});
        return b.make(Op::Shr, Ty::I64, {up, b.constant(Ty::I64, shift)});
    }
    Inst* limit_of(Inst* root, u32 size, u8 shift, Block* at, IRBuilder& here, u8 aligned = 0) {
        if (!at) return make_limit(root, size, shift, nullptr, here, aligned);
        for (const Known& k : limits)
            if (k.root == root && k.at == at && k.size == size && k.shift == shift) return k.limit;
        IRBuilder b = IRBuilder(f).before_terminator(at);
        Inst* n = make_limit(root, size, shift, at, b, aligned);
        limits.push_back({root, at, size, shift, n});
        return n;
    }

    // The pointer changes as often as the access takes place. A loop in which the distance from it stays the same gets the
    // number that the table has to have for the pointer from outside. False: there is no such loop.
    bool settle_need(Inst* i, const SmallVec<Inst*, 4>& parts, i64 off, Inst* has) {
        i32 best = -1;
        for (i32 l = loop_of[i->block->id]; l >= 0; l = loops[l].parent) {
            if (any_of(parts, [&](const Inst* p) { return inside(p->block, l); })) break;
            if (loops[l].pre) best = l;
        }
        if (best < 0) return false;
        Block* at = above(best);
        const u32 least = check_size(i) + check_excess(i->align_log);
        Inst* number = nullptr;
        for (const Need& k : needs)
            if (k.at == at && k.off == off && k.least == least && std::ranges::equal(k.parts, parts)) number = k.number;
        if (!number) {
            IRBuilder b = IRBuilder(f).before_terminator(at);
            auto more = [&](Inst* x, i64 n) { return n ? b.make(Op::Add, Ty::I64, {x, b.constant(Ty::I64, n)}) : x; };
            Inst* x = nullptr;
            for (Inst* p : parts) x = x ? b.make(Op::Add, Ty::I64, {x, p}) : p;
            if (off >= 0 && off <= check_max_need && known_umax(x) <= check_max_need) {
                number = more(x, off + least);
            } else {
                // Further on than the numbers go, or in front of the pointer, which is a very large distance
                Inst* far = b.constant(Ty::I64, 0x10000);
                x = more(x, off);
                number = more(b.make(Op::Select, Ty::I64, {b.make(Op::Ult, Ty::I32, {x, far}), x, far}), least);
            }
            needs.push_back({at, Vec<Inst*>(parts.begin(), parts.end()), off, least, number});
        }
        set_operands(i, {i->ops[0], i->ops[1], number});
        if (has) add_operand(i, has);
        set_imm(i, check_imm(CheckMode::Need, check_size(i), 0, check_site(i)));
        return true;
    }

    // The size of the access is only known when the program runs: it is compared with what the object has from the pointer on.
    void settle_varied(Inst* i) {
        Inst *n = check_var_size(i), *root = root_of(i->ops[1]);
        SmallVec<Inst*, 4> parts;
        i64 off = 0, whole = object_size(&m, root);
        bool sum = distance(i->ops[0], root, parts, off);
        if (root != i->ops[1]) set_operand(i, 1, root);
        if (n->ty != Ty::I64) return;
        IRBuilder here = IRBuilder(f).before(i);
        if (!sum) parts = {here.make(Op::Sub, Ty::I64, {i->ops[0], root})}, off = 0;
        Inst *limit = nullptr, *end = n;
        if (parts.empty() && whole >= off && off >= 0) {
            limit = here.constant(Ty::I64, whole - off + 1);
        } else {
            if (parts.empty() && (whole >= 0 || off < 0)) return;
            if (!parts.empty() || off) {
                // The distance from the pointer plus the size, unless one of them is negative.
                Inst* d = nullptr;
                for (Inst* p : parts) d = d ? here.make(Op::Add, Ty::I64, {d, p}) : p;
                if (!d) d = here.constant(Ty::I64, off);
                else if (off) d = here.make(Op::Add, Ty::I64, {d, here.constant(Ty::I64, off)});
                end = here.make(Op::Add, Ty::I64, {d, n});
                if (known_umax(d) > u64(INT64_MAX) || known_umax(n) > u64(INT64_MAX)) {
                    Inst* any = here.make(Op::Or, Ty::I64, {d, n});
                    Inst* neg = here.make(Op::Slt, Ty::I32, {any, here.constant(Ty::I64, 0)});
                    end = here.make(Op::Select, Ty::I64, {neg, here.constant(Ty::I64, -1), end});
                }
            }
            if (whole >= 0) {
                limit = here.constant(Ty::I64, whole + 1);
            } else {
                Inst* left = limit_of(root, 1, 0, above_loops(root, i->block), here);
                limit = here.make(Op::Add, Ty::I64, {left, here.constant(Ty::I64, 1)});
            }
        }
        set_operands(i, {i->ops[0], root, end, limit, n});
        set_imm(i, check_imm(CheckMode::Range, 0, 0, check_site(i)));
    }

    void share_words() {
        compute_loop_depth(f), compute_block_freq(f);
        WhileAlive<i32> alive(f);
        alive.run([&](Block* b) {
            const f64 freq = freq_of(f, b).freq;
            for (Inst* i : b->insts) {
                alive.at(b, i);
                if (i->op != Op::Check || check_mode(i) != CheckMode::Full || check_var_size(i)) continue;
                Inst* root = root_of(i->ops[1]);
                auto [v, off] = pointer_offset(i->ops[0]);
                if (object_size(&m, root) >= 0 || off < 0 || off + check_size(i) > check_max_need) continue;
                const i32 *k = alive.find(v), *r = v == root ? nullptr : alive.find(root);
                if (k && off >= shared[*k].from) {
                    shares[i] = *k, shared[*k].uses += freq;
                    continue;
                }
                if (outermost(root, b) >= 0) continue;
                if (r) based_on[i] = *r, shared[*r].uses += freq;
                shares[i] = i32(shared.size());
                alive.learn(v, i32(shared.size()));
                shared.push_back({i, v == root ? 0 : off, freq});
            }
        });
        for (Shared& s : shared)
            if (s.uses < s.cost * 0.5) s.first = nullptr;
    }

    // What is known of the value that something is the sum of these and a constant from, see check_aligned
    static u8 aligned_before(u8 known, const SmallVec<Inst*, 4>& parts, i64 off) {
        for (const Inst* p : parts) known = check_less_aligned(known, multiple_of(p));
        return check_aligned_at(known, -off);
    }

    void settle(Inst* i) {
        u32 n = check_size(i);
        Inst* root = root_of(i->ops[1]);
        SmallVec<Inst*, 4> parts, between;
        i64 off = 0, apart = 0;
        bool sum = distance(i->ops[0], root, parts, off);
        i64 whole = object_size(&m, root);
        Block* above = whole < 0 ? above_loops(root, i->block) : nullptr;
        bool plain = sum && parts.empty();
        u8 known = sum ? aligned_before(i->align_log, parts, off) : 0;
        if (i->align_log & check_whole && distance(i->ops[1], root, between, apart)) {
            u8 other = aligned_before(check_aligned(8, 0, check_sure | i->align_log), between, apart);
            if ((other & 7) > (known & 7)) known = other;
        }
        if (!(known & check_sure) && known != 3) known = 0;
        i->align_log = known;
        if (root != i->ops[1]) set_operand(i, 1, root);
        // The value that others share with this check, at a constant distance from the address
        auto [v, a] = pointer_offset(i->ops[0]);
        Inst* word = shares[i] < 0 ? nullptr : shared[shares[i]].first;
        if (word && word != i) {
            set_operands(i, {i->ops[0], root, word});
            return set_imm(i, check_imm(CheckMode::Word, n, u32(a) + n, check_site(i)));
        }
        if (word) set_ty(i, Ty::I64);
        if (whole < 0 && !above && plain && off >= 0 && off + n <= check_max_need)
            return set_imm(i, check_imm(CheckMode::Head, n, u32(off) + n, check_site(i)));
        if (whole < 0 && !above) {
            if (plain) return;
            Inst* base = based_on[i] < 0 ? nullptr : shared[based_on[i]].first;
            if (base) i->align_log = base->align_log;
            if (!word && sum && settle_need(i, parts, off, base)) return;
            IRBuilder here = IRBuilder(f).before(i);
            if (!sum) parts = {here.make(Op::Sub, Ty::I64, {v, root})}, off = a;
            Inst* x = nullptr;
            for (Inst* p : parts) x = x ? here.make(Op::Add, Ty::I64, {x, p}) : p;
            if (a < 0 || a + n > check_max_need) a = 0;
            if (off != a) x = here.make(Op::Add, Ty::I64, {x, here.constant(Ty::I64, off - a)});
            set_operands(i, {i->ops[0], root, x});
            if (base) add_operand(i, base);
            return set_imm(i, check_imm(CheckMode::At, n, u32(a) + n, check_site(i)));
        }
        IRBuilder here = IRBuilder(f).before(i);
        u8 shift = 0;
        Inst* idx = nullptr;
        u32 need = n;
        if (sum && off >= 0 && off + n <= check_max_need / 2) need = u32(off) + n, off = 0;
        if (sum && parts.size() == 1 && parts[0]->op == Op::Shl && parts[0]->ops[1]->is_const() && parts[0]->ops[1]->imm > 0
            && parts[0]->ops[1]->imm < 12 && off % (i64{1} << parts[0]->ops[1]->imm) == 0) {
            shift = u8(parts[0]->ops[1]->imm);
            idx = parts[0]->ops[0];
            off >>= shift;
        } else if (sum) {
            for (Inst* p : parts) idx = idx ? here.make(Op::Add, Ty::I64, {idx, p}) : p;
        } else {
            idx = here.make(Op::Sub, Ty::I64, {i->ops[0], root});
            off = 0;
        }
        if (!idx) idx = here.constant(Ty::I64, off);
        else if (off) idx = here.make(Op::Add, Ty::I64, {idx, here.constant(Ty::I64, off)});
        Inst* limit = nullptr;
        if (whole >= 0) {
            i64 left = max<i64>(whole - need + 1, 0);
            limit = here.constant(Ty::I64, (left + (i64{1} << shift) - 1) >> shift);
        } else {
            limit = limit_of(root, need, shift, above, here, known);
        }
        set_operands(i, {i->ops[0], root, idx, limit});
        if (whole >= 0) add_operand(i, IRBuilder(f).before(i).constant(Ty::I64, size_and_object(n, whole)));
        set_imm(i, check_imm(CheckMode::Range, n, 0, check_site(i)));
    }

    void run() {
        find_loops();
        Vec<Inst*> todo;
        for (Block* b : f.blocks) {
            b->erase_if([](const Inst* i) { return is_given(i); });
            for (Inst* i : b->insts)
                if (i->op == Op::Check && check_mode(i) == CheckMode::Full) todo.push_back(i);
        }
        share_words();
        for (Inst* i : todo) check_var_size(i) ? settle_varied(i) : settle(i);
        if (new_blocks) compute_rpo(f), compute_dominators(f);
    }
};

}

bool has_memory_checks(const Function& f) {
    return any_inst(f, [](const Inst* i) { return i->op == Op::Check; });
}

// Drops the checks that an earlier one covers.
bool drop_repeated_checks(const Module& m, Function& f) {
    if (!has_memory_checks(f)) return false;
    compute_rpo(f);
    compute_dominators(f);
    Covered c(m, f);
    c.run();
    return c.changed;
}

void settle_checks(const Module& m, Function& f) {
    if (!has_memory_checks(f)) return;
    compute_rpo(f);
    compute_dominators(f);
    Settler(m, f).run();
}

}
