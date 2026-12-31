// Moves the checks of -fchecked out of loops.
//
// Before a loop, one test tells whether all of its checks that can be told beforehand will pass. If so, a copy of the loop
// without them runs, which the other passes can work on as if it had never been checked. If not, the loop runs with its
// checks: it finds the bug, or that there is none.
//
// To say what a check needs, addresses and indices are written as polynomials: the number of the turn that a loop is in, times
// what is added in each turn, and values that do not change. A check needs one or two of them to be 0 or more. Their least
// value over all turns is a polynomial of values from before the loop, and that is what is tested.
#include "ir/builder.h"
#include "ir/cfg.h"
#include "ir/checks.h"
#include "ir/passes.h"
#include "ir/util.h"

namespace Ftl::IR {

namespace {

// k times up to three atoms, in falling order. -1: no atom.
struct Mono {
    i64 k;
    i32 a[3];
    [[nodiscard]] bool same(const Mono& o) const { return a[0] == o.a[0] && a[1] == o.a[1] && a[2] == o.a[2]; }
    [[nodiscard]] bool has(i32 x) const { return a[0] == x || a[1] == x || a[2] == x; }
    [[nodiscard]] int degree() const { return (a[0] >= 0) + (a[1] >= 0) + (a[2] >= 0); }
};

struct Poly {
    SmallVec<Mono, 4> m;
    bool ok = true;
    // For the polynomial of a value: it is the value. Otherwise it may differ by a multiple of 2^32 or 2^64.
    bool exact = true;

    void put(Mono x) {
        if (!x.k || !ok) return;
        for (usize j = 0; j < m.size(); ++j) {
            if (!m[j].same(x)) continue;
            if (__builtin_add_overflow(m[j].k, x.k, &m[j].k)) ok = false;
            else if (!m[j].k) m[j] = m.back(), m.pop_back();
            return;
        }
        if (m.size() == 14) ok = false;
        else m.push_back(x);
    }
    void add(const Poly& o, i64 k = 1) {
        ok &= o.ok, exact &= o.exact;
        if (!ok) return;
        const Poly from = o;
        for (Mono x : from.m) {
            if (__builtin_mul_overflow(x.k, k, &x.k)) return void(ok = false);
            put(x);
        }
    }
    void add(i64 c) { put({c, {-1, -1, -1}}); }
    [[nodiscard]] bool is_number(i64* v = nullptr) const {
        if (!ok || m.size() > 1 || (m.size() == 1 && m[0].a[0] >= 0)) return false;
        if (v) *v = m.empty() ? 0 : m[0].k;
        return true;
    }
    [[nodiscard]] i64 constant() const {
        for (const Mono& t : m)
            if (t.a[0] < 0) return t.k;
        return 0;
    }
    [[nodiscard]] bool has(i32 x) const {
        return any_of(m, [x](const Mono& t) { return t.has(x); });
    }
    [[nodiscard]] bool divides(i64 by) const {
        return none_of(m, [by](const Mono& t) { return t.k % by != 0; });
    }
    void divide(i64 by) {
        for (Mono& t : m) t.k /= by;
    }
};

Poly number(i64 c) {
    Poly p;
    p.add(c);
    return p;
}
Poly just(i32 a) {
    Poly p;
    p.put({1, {a, -1, -1}});
    return p;
}
Poly minus(const Poly& p, const Poly& q) {
    Poly r = p;
    r.add(q, -1);
    return r;
}
Poly minus(const Poly& p) {
    Poly r;
    r.add(p, -1);
    return r;
}
bool same(const Poly& p, const Poly& q) {
    Poly d = minus(p, q);
    return d.ok && d.m.empty();
}
Poly times(const Poly& p, const Poly& q) {
    Poly r;
    r.ok = p.ok && q.ok, r.exact = p.exact && q.exact;
    for (const Mono& x : p.m)
        for (const Mono& y : q.m) {
            Mono z{0, {-1, -1, -1}};
            i32 all[6] = {x.a[0], x.a[1], x.a[2], y.a[0], y.a[1], y.a[2]};
            std::sort(all, all + 6, [](i32 a, i32 b) { return a > b; });
            if (all[3] >= 0 || __builtin_mul_overflow(x.k, y.k, &z.k)) {
                r.ok = false;
                return r;
            }
            for (int j = 0; j < 3; ++j) z.a[j] = all[j];
            r.put(z);
        }
    return r;
}
// p = rest + b * a
bool split(const Poly& p, i32 a, Poly& rest, Poly& b) {
    rest = {}, b = {};
    for (const Mono& t : p.m) {
        if (!t.has(a)) {
            rest.put(t);
            continue;
        }
        Mono u{t.k, {-1, -1, -1}};
        int n = 0;
        bool hit = false;
        for (i32 y : t.a)
            if (y == a && !hit) hit = true;
            else if (y >= 0) u.a[n++] = y;
        if (u.has(a)) return false;
        b.put(u);
    }
    return p.ok && rest.ok && b.ok;
}

struct Versioner {
    static constexpr usize max_region = 1200, max_growth = 4000, max_tests = 24, max_nest_tests = 200;
    static constexpr int max_work = 80000, max_plan = 1000;

    // What a polynomial is made of. A turn is the number of the current turn of a loop, from 0. A part is a number of turns
    // up to now in which something happened. Room is how many bytes an object has from a pointer on, Behind how many are
    // before the pointer. A quotient is rounded
    // down.
    enum Kind : u8 { Signed, Unsigned, Turn, Part, Room, Quotient, Behind };
    struct Atom {
        Kind kind;
        i32 loop;
        Inst* v;
        i64 lo, hi;
        Poly over;
        i64 by;
        bool pointer;
        // Its limits if the tests before the loop are passed.
        i64 tlo, thi;
    };
    // q >= 0 has to hold in the block `at`, or where the need is asked for. Or, with `small`, q has to be a number that fits
    // into 64 bits.
    struct Need {
        Poly q;
        const Block* at;
        bool small;
    };
    struct Form {
        Poly p;
        Vec<Need> needs;
    };
    // q >= 0, if the needs are met. From a check: it holds because the program would have stopped otherwise.
    struct Fact {
        Poly q;
        Vec<Need> needs;
        bool check;
    };
    // x < y, x <= y, x == y or x != y. wide: compared as unsigned numbers of 64 bits.
    struct Relation {
        Op op;
        bool wide;
        Poly x, y;
    };
    // What is tested before a loop: that each of `tests` is 0 or more, and that `small` can be computed in 64 bits.
    // What a test says about one atom is taken for granted from then on, see Bound.
    struct Conds {
        Vec<Poly> tests, small;
    };
    struct Bound {
        i32 atom;
        i64 lo, hi;
        usize test;
    };
    struct Loop {
        Block* h;
        Block* pre;
        i32 parent;
        i32 depth;
        bool frees;
        bool odd;
        bool versioned = false;
        Vec<Block*> body;
        i32 turn = -1;
        // The test that ends the loop. A turn passes it while left - by * turn >= 0. even: by divides left.
        u8 counted = 0;
        Block* test = nullptr;
        Block* stay = nullptr;
        bool only = false, even = false;
        Poly left;
        i64 by = 0;
        Vec<Need> needs;
    };
    struct Found {
        Inst* check;
        Block* block;
        u32 bad;
        bool gone = false;
    };

    const Module& m;
    Function& f;
    Vec<Loop> loops;
    Vec<i32> loop_of, header;
    Vec<Atom> atoms;
    UnorderedMap<u64, i32> atom_of;
    // For the loop that is looked at, `target`: the numbers of the loops around it are plain values.
    i32 target = -1;
    // The number of a form, or -1 while it is made.
    UnorderedMap<u64, i32> form_of;
    static constexpr i32 forgotten = -2;
    Vec<Form> forms;
    Vec<u64> form_keys;
    Vec<i32> facts_of;
    Vec<Vec<Fact>> facts;
    UnorderedMap<i32, Vec<Fact>> own_facts;
    // The limits of atoms before the tests that say more about them, the last one first to go. May tests be added?
    Vec<Bound> bounds;
    bool may_ask = false;
    // Is this the last round, and is another one useful?
    bool last = false, again = false;
    // A table that is indexed with small numbers from memory is seldom as large as their type allows. Tests for that are left
    // out, and done before the innermost loops in a round of their own (guess).
    bool guess = false, may_guess = true, left_out = false;
    Vec<Need> nobody;
    Vec<Need>* needs = &nobody;
    int work = max_work;

    UseLists uses;
    UnorderedMap<const Inst*, Inst*> slot_of;
    Vec<Inst*> slots;
    Vec<Found> checks;
    usize growth = 0, old_ids = 0;
    bool changed = false, versioned = false;

    Versioner(const Module& mod, Function& fn) : m(mod), f(fn) {}

    struct Collect {
        Versioner& v;
        Vec<Need> got;
        Vec<Need>* outer;
        explicit Collect(Versioner& x) : v(x), outer(exchange(x.needs, &got)) {}
        ~Collect() { v.needs = outer; }
        Collect(const Collect&) = delete;
        Collect& operator=(const Collect&) = delete;
    };
    void need(Poly q, const Block* at = nullptr, bool small = false) {
        i64 v = 0;
        if (small ? q.is_number() : q.is_number(&v) && v >= 0) return;
        needs->push_back({std::move(q), at, small});
    }
    void need_all(const Vec<Need>& v, const Block* at = nullptr) {
        for (const Need& n : v) needs->push_back({n.q, n.at ? n.at : at, n.small});
    }

    // ---- Loops

    void find_loops() {
        usize nb = f.blocks.size();
        loop_of.assign(nb, -1), header.assign(nb, -1);
        Vec<Block*> latches, outside, body;
        Vec<u8> mark(nb, 0);
        for (usize hi = 0; hi < nb; ++hi) {
            Block* h = f.blocks[hi];
            loop_entries(h, latches, outside);
            if (latches.empty()) continue;
            loop_body(h, latches, body, mark);
            bool frees = false, odd = outside.size() != 1;
            for (const Block* x : body) {
                mark[x->id] = 0;
                for (const Inst* i : x->insts) {
                    frees |= may_free(i);
                    odd |= i->op == Op::Alloca || i->musttail || (i->op == Op::Syscall && !is_atomic_access(asm_kind(i)));
                }
            }
            i32 parent = loop_of[h->id], me = i32(loops.size());
            Loop& l = loops.emplace_back();
            l.h = h, l.pre = outside.size() == 1 ? outside[0] : nullptr, l.parent = parent;
            l.depth = parent < 0 ? 1 : loops[parent].depth + 1;
            l.frees = frees, l.odd = odd;
            l.body = body;
            header[h->id] = me;
            for (const Block* x : body) loop_of[x->id] = me;
        }
    }
    i32 loop_at(const Block* b) const { return usize(b->id) < loop_of.size() ? loop_of[b->id] : -1; }
    bool within_loop(i32 k, i32 l) const {
        for (; k >= 0; k = loops[k].parent)
            if (k == l) return true;
        return false;
    }
    bool inside(const Block* b, i32 l) const { return within_loop(loop_at(b), l); }
    bool varies(i32 a, i32 l) const {
        const Atom& x = atoms[a];
        if (x.kind == Turn || x.kind == Part) return within_loop(x.loop, l);
        if (x.kind == Quotient) return varies(x.over, l);
        return inside(x.v->block, l);
    }
    bool varies(const Poly& p, i32 l) const {
        for (const Mono& t : p.m)
            for (i32 a : t.a)
                if (a >= 0 && varies(a, l)) return true;
        return false;
    }

    // ---- Values as polynomials

    i32 atom(Kind kind, Inst* v, i32 loop, i64 lo, i64 hi) {
        u64 key = u64(kind) << 60 | u64(u32(loop + 1)) << 32 | u64(u32(v ? v->id : 0));
        auto [it, fresh] = atom_of.try_emplace(key, i32(atoms.size()));
        if (fresh) atoms.push_back({kind, loop, v, lo, hi, {}, 0, false, lo, hi});
        return it->second;
    }
    i32 turn(i32 l) {
        if (loops[l].turn < 0) loops[l].turn = atom(Turn, nullptr, l, 0, INT64_MAX);
        return loops[l].turn;
    }
    i32 quotient(const Poly& over, i64 by) {
        for (usize k = 0; k < atoms.size(); ++k)
            if (atoms[k].kind == Quotient && atoms[k].by == by && same(atoms[k].over, over)) return i32(k);
        i64 lo = 0, hi = 0;
        range(over, lo, hi);
        lo = lo == INT64_MIN ? lo : lo / by - 1, hi = hi == INT64_MAX ? hi : hi / by + 1;
        atoms.push_back({Quotient, -1, nullptr, lo, hi, over, by, false, lo, hi});
        return i32(atoms.size()) - 1;
    }
    // Can p be divided before a loop?
    bool plain(const Poly& p) const {
        for (const Mono& t : p.m)
            for (i32 a : t.a)
                if (a >= 0 && atoms[a].kind != Signed && atoms[a].kind != Unsigned) return false;
        return true;
    }

    Poly value(Inst* v, bool uns) {
        if (v->is_const()) return number(uns && v->ty == Ty::I32 ? i64(u32(v->imm)) : v->imm);
        i64 lo = INT64_MIN, hi = INT64_MAX;
        u64 top = known_umax(v);
        uns &= v->ty == Ty::I32 && top > u64(INT32_MAX);
        if (v->ty == Ty::I32) {
            lo = uns || top <= u64(INT32_MAX) ? 0 : INT32_MIN;
            hi = uns ? i64(top) : min<i64>(i64(top), INT32_MAX);
        } else if (v->ty == Ty::I64 && top <= u64(INT64_MAX)) {
            lo = 0, hi = i64(top);
        }
        if (is_object(v)) lo = 0, hi = i64{1} << 47;
        if (!uns && lo < 0) {
            i64 r = v->op == Op::SExt8 ? 128 : v->op == Op::SExt16 ? 32768 : 0;
            if (v->op == Op::Load && v->mem_signed) r = v->mem == Ty::I8 ? 128 : v->mem == Ty::I16 ? 32768 : v->mem == Ty::I32 ? i64{1} << 31 : 0;
            if (r) lo = max(lo, -r), hi = min(hi, r - 1);
            if (v->op == Op::SRem && v->ops[1]->is_const() && v->ops[1]->imm != 0 && v->ops[1]->imm != INT64_MIN) {
                r = std::abs(v->ops[1]->imm) - 1;
                lo = max(lo, known_umax(v->ops[0]) <= u64(v->ty == Ty::I32 ? INT32_MAX : INT64_MAX) ? 0 : -r), hi = min(hi, r);
            }
        }
        return just(atom(uns ? Unsigned : Signed, v, -1, lo, hi));
    }

    // A polynomial that is v, or differs from it by a multiple of 2^32 or 2^64, by its type. uns: made of unsigned numbers.
    Poly mod(Inst* v, bool uns = false, int d = 24) {
        if (v->is_const() || (v->ty != Ty::I32 && v->ty != Ty::I64)) return value(v, uns);
        if (v->ty == Ty::I64) uns = false;
        u64 key = u64(u32(v->id)) << 1 | u64(uns);
        // A counter leads back to what it was asked for: its value in the next turn. That is told by the counter, then.
        bool again = false;
        if (auto it = form_of.find(key); it != form_of.end() && it->second != forgotten) {
            again = it->second < 0 && v->op != Op::Phi;
            if (it->second < 0 && !again) return value(v, uns);
            if (!again) {
                const Form& x = forms[it->second];
                need_all(x.needs);
                return x.p;
            }
        }
        if (d <= 0) return value(v, uns);
        if (!again) form_of[key] = -1;
        Form x;
        {
            Collect own(*this);
            x.p = compute(v, uns, d);
            if (x.p.ok) x.needs = std::move(own.got);
            else x.p = value(v, uns);
        }
        if (!x.p.exact) {
            i64 lo = 0, hi = 0;
            range(x.p, lo, hi);
            x.p.exact = v->ty == Ty::I64 ? lo >= -(i64{1} << 62) && hi <= i64{1} << 62
                : uns                    ? lo >= 0 && hi <= i64{UINT32_MAX}
                                         : lo >= INT32_MIN && hi <= INT32_MAX;
        }
        need_all(x.needs);
        if (again) return x.p;
        form_of[key] = i32(forms.size());
        forms.push_back(x), form_keys.push_back(key);
        return x.p;
    }
    Poly compute(Inst* v, bool uns, int d) {
        bool narrow = v->ty == Ty::I32;
        Poly p;
        switch (v->op) {
            case Op::Add:
            case Op::Sub:
            case Op::Mul: {
                p = mod(v->ops[0], uns, d - 1);
                Poly q = mod(v->ops[1], uns, d - 1);
                const Inst* made_from = narrow ? nullptr : pointer_operand(v);
                if (made_from) mark_pointer(made_from == v->ops[0] ? p : q);
                if (v->op == Op::Mul) p = times(p, q);
                else p.add(q, v->op == Op::Add ? 1 : -1);
                p.exact &= (v->nsw && !uns) || made_from;
                return p;
            }
            case Op::Neg:
                p.add(mod(v->ops[0], uns, d - 1), -1);
                p.exact &= !narrow;
                return p;
            case Op::Shl:
                if (!v->ops[1]->is_const() || u64(v->ops[1]->imm) >= (narrow ? 31u : 40u)) break;
                p.add(mod(v->ops[0], uns, d - 1), i64{1} << v->ops[1]->imm);
                p.exact &= v->nsw && !uns;
                return p;
            case Op::Or:
                // Adds the bits below a shift.
                if (!v->ops[1]->is_const() || v->ops[0]->op != Op::Shl || !v->ops[0]->ops[1]->is_const()
                    || u64(v->ops[0]->ops[1]->imm) >= (narrow ? 31u : 40u) || v->ops[1]->imm < 0
                    || v->ops[1]->imm >> v->ops[0]->ops[1]->imm)
                    break;
                p = mod(v->ops[0], uns, d - 1);
                p.add(v->ops[1]->imm);
                return p;
            case Op::Copy: return mod(v->ops[0], uns, d - 1);
            case Op::Trunc:
                if (!narrow || v->ops[0]->ty != Ty::I64) break;
                p = mod(v->ops[0], false, d - 1);
                p.exact = false;
                return p;
            case Op::SExt:
            case Op::ZExt:
                if (v->ops[0]->ty != Ty::I32) break;
                return view(v->ops[0], v->op == Op::ZExt, d - 1);
            case Op::Phi: return of_phi(v, uns, d);
            default: break;
        }
        return value(v, uns);
    }
    void mark_pointer(const Poly& p) {
        if (p.m.size() == 1 && p.m[0].k == 1 && p.m[0].degree() == 1) atoms[p.m[0].a[0]].pointer = true;
    }

    // v as a number: signed, or for 32 bits also unsigned.
    Poly view(Inst* v, bool uns, int d = 24) {
        if (v->ty != Ty::I32) {
            Poly p = mod(v, false, d);
            if (!p.exact) need(p, nullptr, true), p.exact = true;
            return p;
        }
        Collect own(*this);
        Poly p = mod(v, false, d);
        auto take = [&](const Vec<Need>& got) {
            for (const Need& n : got) own.outer->push_back(n);
            p.exact = true;
            return p;
        };
        i64 lo = 0, hi = 0;
        range(p, lo, hi);
        if (p.exact && (!uns || lo >= 0)) return take(own.got);
        if (uns) {
            Vec<Need> as_signed = std::move(own.got);
            own.got.clear();
            Poly q = mod(v, true, d);
            if (!q.exact && p.exact) {
                as_signed.push_back({p, nullptr, false});
                return take(as_signed);
            }
            p = q;
            if (p.exact) return take(own.got);
        }
        Poly low = p, high = number(uns ? i64{UINT32_MAX} : i64{INT32_MAX});
        low.add(uns ? 0 : -i64{INT32_MIN}), high.add(p, -1);
        low.exact = high.exact = true;
        need(low), need(high);
        return take(own.got);
    }

    // Is v, the value of phi in the next turn, phi plus something between lo and hi? exact: without leaving the range of its type.
    bool added(Inst* v, const Inst* phi, i64& lo, i64& hi, bool& exact, int d = 12) {
        if (v == phi) return lo = hi = 0, true;
        if (!d) return false;
        // Modulo 2^32 these change nothing.
        if (phi->ty == Ty::I32 && (((v->op == Op::SExt || v->op == Op::ZExt) && v->ops[0]->ty == Ty::I32) || (v->op == Op::Trunc && v->ty == Ty::I32))) {
            exact &= v->op == Op::SExt;
            return added(v->ops[0], phi, lo, hi, exact, d - 1);
        }
        if (v->ty != phi->ty && (phi->ty != Ty::I32 || v->ty != Ty::I64)) return false;
        if ((v->op == Op::Add || v->op == Op::Sub) && v->ops[1]->is_const()) {
            if (!added(v->ops[0], phi, lo, hi, exact, d - 1)) return false;
            i64 k = v->ops[1]->imm;
            exact &= v->nsw || (v->ty == Ty::I64 && pointer_operand(v));
            if (k <= -(i64{1} << 40) || k >= i64{1} << 40) return false;
            if (v->op == Op::Sub) k = -k;
            return !__builtin_add_overflow(lo, k, &lo) && !__builtin_add_overflow(hi, k, &hi);
        }
        bool sel = v->op == Op::Select;
        if (!sel && (v->op != Op::Phi || header[v->block->id] >= 0)) return false;
        for (usize k = sel; k < v->ops.size(); ++k) {
            i64 a = 0, b = 0;
            if (!added(v->ops[k], phi, a, b, exact, d - 1)) return false;
            lo = k == usize(sel) ? a : min(lo, a), hi = k == usize(sel) ? b : max(hi, b);
        }
        return true;
    }
    // A phi in the header of a loop: what it starts with, plus what each turn adds.
    Poly of_phi(Inst* phi, bool uns, int d) {
        Inst* one = nullptr;
        bool all_one = true;
        for (Inst* o : phi->ops)
            if (o != phi) all_one &= !one || one == o, one = o;
        if (one && all_one) return mod(one, uns, d - 1);
        const Block* h = phi->block;
        i32 l = usize(h->id) < header.size() ? header[h->id] : -1;
        if (l < 0 || !loops[l].pre || (l != target && within_loop(target, l))) return value(phi, uns);
        usize entry = pred_index(h, loops[l].pre);
        if (entry == SIZE_MAX) return value(phi, uns);
        bool sure = !(uns && phi->ty == Ty::I32), told = true, first = true;
        i64 lo = 0, hi = 0;
        for (usize k = 0; k < phi->ops.size() && told; ++k) {
            if (k == entry) continue;
            i64 a = 0, b = 0;
            told = added(phi->ops[k], phi, a, b, sure);
            lo = first ? a : min(lo, a), hi = first ? b : max(hi, b), first = false;
        }
        if (told && max(std::abs(lo), std::abs(hi)) <= i64{1} << 40) {
            Poly p = mod(phi->ops[entry], uns, d - 1);
            p.add(just(turn(l)), lo);
            if (hi != lo) p.add(just(atom(Part, phi, l, 0, INT64_MAX)), hi - lo);
            p.exact &= sure;
            return p;
        }
        Poly by, self = value(phi, uns);
        first = true, sure = true;
        for (usize k = 0; k < phi->ops.size(); ++k) {
            if (k == entry) continue;
            Collect own(*this);
            const usize before = form_keys.size();
            Poly x = mod(phi->ops[k], uns, d - 1);
            // These forms were made without knowing what the phi is.
            for (; form_keys.size() > before; form_keys.pop_back()) form_of[form_keys.back()] = forgotten;
            x.add(self, -1);
            if (!settled(x, h->preds[k]) || varies(x, l) || (!first && !same(x, by))) return value(phi, uns);
            by = x, first = false, sure &= x.exact;
            for (const Need& n : own.got) own.outer->push_back({n.q, n.at ? n.at : h->preds[k], n.small});
        }
        Poly p = mod(phi->ops[entry], uns, d - 1);
        p.add(times(by, just(turn(l))));
        p.exact &= sure;
        return p;
    }

    // ---- How often a loop turns

    // The comparison c, or its opposite, as one of <, <=, == and !=.
    bool relation(Inst* c, bool truth, Relation& r) {
        for (int k = 0; k < 6 && (c->op == Op::Eq || c->op == Op::Ne) && c->ops[1]->is_const(0) && is_compare(c->ops[0]->op); ++k)
            truth ^= c->op == Op::Eq, c = c->ops[0];
        if (!is_int_compare(c->op)) {
            if ((c->ty != Ty::I32 && c->ty != Ty::I64) || is_fcompare(c->op) || c->op == Op::Ovf) return false;
            r = {truth ? Op::Ne : Op::Eq, false, view(c, false), number(0)};
            return r.x.ok;
        }
        Inst *a = c->ops[0], *b = c->ops[1];
        if (a->ty != b->ty || (a->ty != Ty::I32 && a->ty != Ty::I64)) return false;
        Op op = truth ? c->op : inverted_compare(c->op);
        if (op == Op::Sgt || op == Op::Sge || op == Op::Ugt || op == Op::Uge) swap(a, b), op = mirrored_compare(op);
        bool uns = op == Op::Ult || op == Op::Ule;
        r.wide = uns && a->ty == Ty::I64;
        r.op = op == Op::Ult ? Op::Slt : op == Op::Ule ? Op::Sle : op;
        r.x = view(a, uns), r.y = view(b, uns);
        return r.x.ok && r.y.ok;
    }

    // Finds the test that ends loop l after a number of turns that is known when it starts.
    bool count_turns(i32 l) {
        if (loops[l].counted) return loops[l].by != 0;
        loops[l].counted = 1;
        if (!loops[l].pre) return false;
        i32 t = turn(l);
        const Vec<Block*> body = loops[l].body;
        usize exits = 0;
        for (Block* b : body)
            for (Block* s : b->succs) exits += !inside(s, l) && !stops_program(s);
        for (Block* b : body) {
            const Inst* end = b->terminator();
            if (!end || end->op != Op::CondBr || b->succs.size() != 2 || loop_at(b) != l) continue;
            bool in0 = inside(b->succs[0], l), in1 = inside(b->succs[1], l);
            if (in0 == in1 || stops_program(b->succs[in0])) continue;
            bool each = true;
            for (const Block* p : loops[l].h->preds) each &= p == loops[l].pre || dominates(b, p);
            if (each && count_by(l, t, end->ops[0], in0)) {
                loops[l].test = b, loops[l].stay = b->succs[in0 ? 0 : 1], loops[l].only = exits == 1;
                return true;
            }
        }
        return false;
    }
    bool count_by(i32 l, i32 t, Inst* c, bool truth) {
        const Block* pre = loops[l].pre;
        Collect own(*this);
        Relation r;
        if (!relation(c, truth, r) || r.op == Op::Eq) return false;
        if (r.wide) need(r.x), need(r.y);
        Vec<Need> asked = std::move(own.got);
        own.got.clear();
        // A turn passes while d0 - by * turn >= 0, or != 0.
        Poly d0, by_t;
        i64 by = 0;
        if (!split(minus(r.y, r.x), t, d0, by_t) || !by_t.is_number(&by) || !by || varies(d0, l)) return false;
        bool even = false;
        if (r.op == Op::Ne) {
            if (by > 0) d0 = minus(d0);
            by = std::abs(by);
            even = d0.divides(by);
            need(d0, pre);
            if (!even) {
                if (!plain(d0)) return false;
                Poly q;
                q.add(just(quotient(d0, by)), by), q.add(d0, -1);
                need(q, pre);
                even = true;
            }
            d0.add(-by);
        } else {
            if (by > 0) return false;
            by = -by;
            if (r.op == Op::Slt) d0.add(-1);
        }
        if (!d0.ok) return false;
        // What the test was read as has to hold in each turn that comes to it. The turn before passed the test.
        for (const Need& n : asked) {
            Poly rest, k;
            i64 c0 = 0;
            if (!n.q.has(t)) {
                if (!n.at && varies(n.q, l)) return false;
                needs->push_back({n.q, n.at ? n.at : pre, n.small});
                continue;
            }
            if (n.at || !split(n.q, t, rest, k) || !k.is_number(&c0) || varies(rest, l)) return false;
            need(rest, pre, n.small);
            if (c0 > 0 && !n.small) continue;
            Poly last = d0;
            last.add(by);
            rest.add(last, c0 % by == 0 ? c0 / by : c0);
            need(rest, pre, n.small);
        }
        loops[l].left = d0, loops[l].by = by, loops[l].even = even;
        loops[l].needs = std::move(own.got);
        return true;
    }

    // Replaces the turn of a loop that is over at `at` by its last one.
    bool settled(Poly& p, const Block* at) {
        for (int round = 0; round < 8; ++round) {
            i32 a = -1;
            for (const Mono& t : p.m)
                for (i32 y : t.a)
                    if (y >= 0 && (atoms[y].kind == Turn || atoms[y].kind == Part) && !inside(at, atoms[y].loop)) a = y;
            if (a < 0) return p.ok;
            if (atoms[a].kind == Part) return false;
            i32 l = atoms[a].loop;
            Poly rest, b;
            if (!count_turns(l) || !loops[l].only || !split(p, a, rest, b)) return false;
            const Loop& x = loops[l];
            need_all(x.needs);
            Poly left = x.left;
            left.add(x.by);
            need(left, x.pre);
            rest.exact = p.exact;
            if (x.by == 1) rest.add(times(b, left));
            else if (x.even && b.divides(x.by)) b.divide(x.by), rest.add(times(b, left));
            else if (plain(left)) rest.add(times(b, just(quotient(left, x.by))));
            else return false;
            p = rest;
        }
        return false;
    }

    // ---- What is known

    static void mul_range(i64& lo, i64& hi, i64 lo2, i64 hi2) {
        i64 c[4];
        bool both = lo >= 0 && lo2 >= 0;
        if (hi == INT64_MAX || hi2 == INT64_MAX || lo == INT64_MIN || lo2 == INT64_MIN) {
            i64 l = 0;
            lo = !both ? INT64_MIN : __builtin_mul_overflow(lo, lo2, &l) ? 0 : l, hi = INT64_MAX;
            return;
        }
        if (__builtin_mul_overflow(lo, lo2, &c[0]) || __builtin_mul_overflow(lo, hi2, &c[1])
            || __builtin_mul_overflow(hi, lo2, &c[2]) || __builtin_mul_overflow(hi, hi2, &c[3])) {
            lo = both ? 0 : INT64_MIN, hi = INT64_MAX;
            return;
        }
        lo = min(min(c[0], c[1]), min(c[2], c[3])), hi = max(max(c[0], c[1]), max(c[2], c[3]));
    }
    // INT64_MIN and INT64_MAX: no limit. tested: the tests before the loop say something as well.
    void range(const Poly& p, i64& lo, i64& hi, bool tested = false) const {
        lo = hi = 0;
        for (const Mono& t : p.m) {
            i64 l = 1, h = 1;
            for (i32 a : t.a)
                if (a >= 0) mul_range(l, h, tested ? atoms[a].tlo : atoms[a].lo, tested ? atoms[a].thi : atoms[a].hi);
            if (t.k == INT64_MIN) {
                lo = INT64_MIN, hi = INT64_MAX;
                return;
            }
            if (t.k < 0) {
                i64 x = l;
                l = h == INT64_MAX ? INT64_MIN : -h, h = x == INT64_MIN ? INT64_MAX : -x;
            }
            i64 k = std::abs(t.k);
            if (l != INT64_MIN && __builtin_mul_overflow(l, k, &l)) l = INT64_MIN;
            if (h != INT64_MAX && __builtin_mul_overflow(h, k, &h)) h = INT64_MAX;
            if (lo != INT64_MIN && (l == INT64_MIN || __builtin_add_overflow(lo, l, &lo))) lo = INT64_MIN;
            if (hi != INT64_MAX && (h == INT64_MAX || __builtin_add_overflow(hi, h, &hi))) hi = INT64_MAX;
        }
        if (!p.ok) lo = INT64_MIN, hi = INT64_MAX;
    }
    bool never_negative(const Poly& p, bool tested = false) const {
        i64 lo = 0, hi = 0;
        range(p, lo, hi, tested);
        return lo >= 0;
    }

    // What follows from a condition: polynomials that are 0 or more.
    void learn(Inst* c, bool truth, bool check, Vec<Fact>& out, int d = 3) {
        for (int k = 0; k < 6 && (c->op == Op::Eq || c->op == Op::Ne) && c->ops[1]->is_const(0) && is_boolean(c->ops[0]); ++k)
            truth ^= c->op == Op::Eq, c = c->ops[0];
        if (d && ((c->op == Op::And && truth && is_boolean(c->ops[0]) && is_boolean(c->ops[1])) || (c->op == Op::Or && !truth))) {
            learn(c->ops[0], truth, check, out, d - 1), learn(c->ops[1], truth, check, out, d - 1);
            return;
        }
        Collect own(*this);
        Relation r;
        if (!relation(c, truth, r)) return;
        if (r.wide) need(r.y);
        auto fact = [&](Poly q) {
            if (q.ok && !never_negative(q)) out.push_back({std::move(q), own.got, check});
        };
        if (r.wide) fact(r.x);
        Poly d0 = minus(r.y, r.x);
        if (r.op == Op::Slt) d0.add(-1);
        if (r.op == Op::Ne) {
            // Not 0, and never below it.
            Poly e = minus(d0);
            if (never_negative(d0)) d0.add(-1), fact(d0);
            else if (never_negative(e)) e.add(-1), fact(e);
            return;
        }
        fact(d0);
        if (r.op == Op::Eq) fact(minus(d0));
        // Read as an unsigned number, x is below one that is no negative signed number: then x is none either.
        bool uns = c->op == Op::Ult || c->op == Op::Ule || c->op == Op::Ugt || c->op == Op::Uge;
        if (!uns || r.wide || r.op == Op::Eq) return;
        i64 lo = 0, hi = 0;
        range(r.y, lo, hi);
        if (hi > INT32_MAX) return;
        Inst* x = (c->op == Op::Ult || c->op == Op::Ule) == truth ? c->ops[0] : c->ops[1];
        Poly s = view(x, false);
        if (same(s, r.x)) return;
        fact(s);
        d0 = minus(r.y, s);
        if (r.op == Op::Slt) d0.add(-1);
        fact(d0);
    }
    // What the branch into b says.
    const Vec<Fact>& facts_in(const Block* b) {
        static const Vec<Fact> none;
        if (usize(b->id) >= facts_of.size()) return none;
        if (facts_of[b->id] >= 0) return facts[facts_of[b->id]];
        if (facts_of[b->id] == -2) return none;
        facts_of[b->id] = -2;
        Vec<Fact> v;
        const Block* p = b->preds.size() == 1 ? b->preds[0] : nullptr;
        const Inst* t = p ? p->terminator() : nullptr;
        if (t && t->op == Op::CondBr && p->succs.size() == 2 && p->succs[0] != p->succs[1]) {
            bool first = p->succs[0] == b;
            learn(t->ops[0], first, stops_program(p->succs[first]), v);
            usize w = 0;
            for (usize k = 0; k < v.size(); ++k) {
                Collect own(*this);
                if (!settled(v[k].q, b)) continue;
                for (const Need& n : own.got) v[k].needs.push_back(n);
                if (w != k) v[w] = std::move(v[k]);
                ++w;
            }
            v.resize(w);
        }
        facts_of[b->id] = i32(facts.size());
        facts.push_back(std::move(v));
        return facts.back();
    }
    // What a value says about itself.
    const Vec<Fact>& facts_about(i32 a) {
        if (auto it = own_facts.find(a); it != own_facts.end()) return it->second;
        own_facts[a] = {};
        const Atom x = atoms[a];
        Vec<Fact> v;
        if (x.kind == Signed || x.kind == Unsigned) {
            Inst* i = x.v;
            bool never = x.lo >= 0, uns = x.kind == Unsigned;
            auto fact = [&](Poly q, Collect& own) {
                if (q.ok) v.push_back({std::move(q), own.got, false});
            };
            auto limit = [&](Inst* o, i64 less, i64 k, bool above_zero) {
                Collect own(*this);
                Poly q = view(o, uns || (never && i->ty == Ty::I32));
                q.add(-less);
                if (above_zero) need(q);
                q.add(just(a), -k);
                fact(q, own);
            };
            if (i->op == Op::URem && (never || uns)) limit(i->ops[1], 1, 1, false);
            else if (i->op == Op::SRem) limit(i->ops[1], 1, 1, true);
            else if (i->op == Op::And && (never || uns)) limit(i->ops[0], 0, 1, true), limit(i->ops[1], 0, 1, true);
            else if ((i->op == Op::Shr || i->op == Op::UDiv) && i->ops[1]->is_const() && i->ops[1]->imm > 0 && i->ops[1]->imm < 31 && (never || uns))
                limit(i->ops[0], 0, i->op == Op::Shr ? i64{1} << i->ops[1]->imm : i->ops[1]->imm, true);
            else if ((i->op == Op::Sar || i->op == Op::SDiv) && i->ops[1]->is_const() && i->ops[1]->imm > 0
                     && i->ops[1]->imm < (i->op == Op::Sar ? 31 : INT32_MAX)) {
                // Rounded down, or towards zero: then the product can be above by less than k.
                const i64 k = i->op == Op::Sar ? i64{1} << i->ops[1]->imm : i->ops[1]->imm;
                if (i->op == Op::SDiv) limit(i->ops[0], 0, k, true);
                Collect own(*this);
                Poly q = view(i->ops[0], false);
                q.add(just(a), -k);
                Poly low = minus(q);
                if (i->op == Op::SDiv) q.add(k - 1);
                low.add(k - 1);
                fact(q, own), fact(low, own);
            } else if (const Inst* c = i->op == Op::Select ? i->ops[0] : nullptr; c && is_int_compare(c->op) && !uns) {
                Op op = c->op;
                bool as_is = c->ops[0] == i->ops[1] && c->ops[1] == i->ops[2];
                bool turned = c->ops[0] == i->ops[2] && c->ops[1] == i->ops[1];
                if (turned) op = mirrored_compare(op);
                bool low = op == Op::Slt || op == Op::Sle, high = op == Op::Sgt || op == Op::Sge;
                if ((as_is || turned) && (low || high))
                    for (int k = 1; k < 3; ++k) {
                        Collect own(*this);
                        Poly q = minus(view(i->ops[k], false), just(a));
                        fact(low ? q : minus(q), own);
                    }
            }
        }
        return own_facts[a] = std::move(v);
    }
    // Calls fn for each fact that holds in `at`, the nearest first, until it returns true.
    template <class Fn>
    bool each_fact(const Block* at, Fn fn) {
        for (int n = 0; at && n < 48; ++n) {
            // fn may look at others, which can move the list of a block, but not what is in it.
            const Vec<Fact>& here = facts_in(at);
            const Fact* x = here.data();
            for (const Fact* end = x + here.size(); x != end; ++x)
                if (fn(*x)) return true;
            if (at->idom == at) break;
            at = at->idom;
        }
        return false;
    }
    bool known(const Poly& q, const Block* at, i32 l, Conds& out, int d, int deep = 1) {
        if (!q.ok || --work < 0) return false;
        if (never_negative(q, true)) return true;
        for (const Poly& t : out.tests)
            if (Poly r = minus(q, t); r.ok && never_negative(r, true)) return true;
        auto by = [&](const Fact& x) {
            for (const Mono& t : x.q.m) {
                if (t.a[0] < 0) continue;
                for (const Mono& u : q.m) {
                    if (!u.same(t) || (u.k < 0) != (t.k < 0) || u.k % t.k) continue;
                    Poly r = q;
                    r.add(x.q, -(u.k / t.k));
                    if (!r.ok || r.m.size() > q.m.size()) continue;
                    if (!never_negative(r, true) && (deep <= 0 || !known(r, at, l, out, d, deep - 1))) continue;
                    if (meet(x.needs, at, l, out, d - 1)) return true;
                }
            }
            return false;
        };
        if (each_fact(at, by)) return true;
        for (const Mono& u : q.m)
            if (u.degree() == 1)
                {
                    const Vec<Fact>& own = facts_about(u.a[0]);
                    const Fact* x = own.data();
                    for (const Fact* end = x + own.size(); x != end; ++x)
                        if (by(*x)) return true;
                }
        return false;
    }

    // ---- What has to hold before a loop

    bool meet(const Vec<Need>& all, const Block* at, i32 l, Conds& out, int d) {
        for (const Need& n : all) {
            const Block* where = n.at ? n.at : at;
            if (n.small ? !fits(n.q, where, l, out, d) : !holds(n.q, where, l, out, d)) return false;
        }
        return true;
    }
    void reset(Conds& c, usize tests, usize small) {
        c.tests.resize(tests), c.small.resize(small);
        forget_bounds(tests);
    }
    void forget_bounds(usize tests) {
        for (; !bounds.empty() && bounds.back().test >= tests; bounds.pop_back())
            atoms[bounds.back().atom].tlo = bounds.back().lo, atoms[bounds.back().atom].thi = bounds.back().hi;
    }
    // Adds q >= 0 to what is tested before the loop.
    bool ask(const Poly& q, Conds& out) {
        if (!may_ask) return false;
        i32 a = -1;
        i64 k = 0, c = q.constant();
        for (const Mono& t : q.m)
            if (t.a[0] >= 0) a = a < 0 && t.degree() == 1 ? t.a[0] : INT32_MAX, k = t.k;
        if (a >= 0 && a != INT32_MAX && c != INT64_MIN && k != INT64_MIN) {
            Atom& x = atoms[a];
            bounds.push_back({a, x.tlo, x.thi, out.tests.size()});
            // k * a + c >= 0
            i64 u = std::abs(k), w = k > 0 ? -c : c, down = w >= 0 ? w / u : -((-w + u - 1) / u), up = -((-w) >= 0 ? (-w) / u : -((w + u - 1) / u));
            if (k > 0) x.tlo = max(x.tlo, up);
            else x.thi = min(x.thi, down);
        }
        out.tests.push_back(q);
        return true;
    }

    // Is q >= 0 at `at` in every turn of loop l, if the conditions that this adds to out hold before the loop?
    bool holds(Poly q, const Block* at, i32 l, Conds& out, int d = 6) {
        if (!q.ok || d <= 0 || --work < 0) return false;
        {
            Vec<Need> extra;
            {
                Collect own(*this);
                if (!settled(q, at)) return false;
                extra = std::move(own.got);
            }
            if (!meet(extra, at, l, out, d - 1)) return false;
        }
        if (known(q, at, l, out, d)) return true;
        // The limit of 64 bits is out of reach for a number that can be computed at all.
        if (i64 c = q.constant(); c >= i64{1} << 62) {
            q.add(-c);
            return fits(q, at, l, out, d - 1);
        }
        if (inside(at, l))
            for (i32 k = loop_at(at);; k = loops[k].parent) {
                if (!least(q, k, at, l, out, d)) return false;
                if (k == l) break;
            }
        if (varies(q, l)) return false;
        if (known(q, loops[l].pre, l, out, d)) return true;
        i64 lo = 0, hi = 0;
        range(q, lo, hi, true);
        if (hi < 0) return false;
        for (const Mono& t : q.m)
            for (i32 a : t.a)
                if (a >= 0 && !can_make(a, l)) return false;
        // That lengths have to be negative is no test that would be passed.
        if (std::ranges::all_of(q.m, [](const Mono& t) { return t.k < 0; })) return false;
        return ask(q, out);
    }
    bool can_make(i32 a, i32 l) const {
        const Atom& x = atoms[a];
        if (x.kind == Turn || x.kind == Part) return false;
        if (x.kind == Quotient) {
            for (const Mono& t : x.over.m)
                for (i32 y : t.a)
                    if (y >= 0 && !can_make(y, l)) return false;
            return true;
        }
        if (x.v->ty != Ty::I64 && x.v->ty != Ty::I32) return false;
        // A loop that has two copies has two of this value, unless it went into a slot.
        for (i32 k = loop_at(x.v->block); k >= 0; k = loops[k].parent)
            if (loops[k].versioned && !within_loop(l, k) && !slot_of.contains(x.v)) return false;
        return !inside(x.v->block, l);
    }

    // 1: b is never negative at `at`, -1: never positive.
    int sign(const Poly& b, const Block* at, i32 l, Conds& out, int d) {
        i64 lo = 0, hi = 0;
        range(b, lo, hi, true);
        if (lo >= 0) return 1;
        if (hi <= 0) return -1;
        if (known(b, at, l, out, d - 1)) return 1;
        if (known(minus(b), at, l, out, d - 1)) return -1;
        // What is not known is tested. Lengths and distances are not negative in most programs, and a loop goes up more often
        // than down.
        if (!may_ask) return 0;
        bool up = false, down = false;
        for (const Mono& t : b.m)
            if (t.a[0] >= 0) (t.k > 0 ? up : down) = true;
        const bool turned = down && !up;
        const Poly s = turned ? minus(b) : b;
        usize tests = out.tests.size(), small = out.small.size();
        if (up != down && s.constant() >= 0) {
            bool all = true;
            for (const Mono& t : s.m)
                for (i32 a : t.a)
                    if (all && a >= 0 && atoms[a].tlo < 0) all = known(just(a), at, l, out, 2) || (!varies(a, l) && can_make(a, l) && ask(just(a), out));
            if (all) return turned ? -1 : 1;
            reset(out, tests, small);
        }
        if (holds(s, at, l, out, d - 1)) return turned ? -1 : 1;
        reset(out, tests, small);
        return 0;
    }

    // Replaces in q what varies in loop k by what makes q least.
    bool least(Poly& q, i32 k, const Block* at, i32 l, Conds& out, int d) {
        for (int round = 0; round < 12; ++round) {
            // A part ends at a turn, so turns come last.
            i32 a = -1;
            for (const Mono& t : q.m)
                for (i32 y : t.a)
                    if (y >= 0 && varies(y, k) && (a < 0 || (atoms[a].kind == Turn && atoms[y].kind != Turn))) a = y;
            if (a < 0) return q.ok;
            Poly rest, b, end;
            if (--work < 0) return false;
            if (!split(q, a, rest, b)) {
                // Of a * a, one can be replaced on its own, because no a is negative.
                if (atoms[a].tlo < 0) return false;
                Poly twice, once;
                for (const Mono& t : q.m) {
                    if ((t.a[0] == a) + (t.a[1] == a) + (t.a[2] == a) < 2) {
                        once.put(t);
                        continue;
                    }
                    Mono u{t.k, {-1, -1, -1}};
                    int n = 0, gone = 0;
                    for (i32 y : t.a)
                        if (y == a && gone < 2) ++gone;
                        else if (y >= 0) u.a[n++] = y;
                    if (u.has(a)) return false;
                    twice.put(u);
                }
                int s = sign(twice, at, l, out, d);
                i64 scale = 1;
                if (!s || !extreme(a, twice, s > 0, k, at, l, out, d, end, scale)) return false;
                q = times(end, just(a));
                q.add(once, scale);
                if (!q.ok) return false;
                continue;
            }
            int s = sign(b, at, l, out, d);
            i64 scale = 1;
            if (!s || !extreme(a, b, s > 0, k, at, l, out, d, end, scale)) return false;
            q = end;
            q.add(rest, scale);
            if (!q.ok) return false;
        }
        return false;
    }
    // The least value of b * a in loop k, times scale. up: b is not negative, so that is where a is least.
    bool extreme(i32 a, const Poly& b, bool up, i32 k, const Block* at, i32 l, Conds& out, int d, Poly& end, i64& scale) {
        const Atom x = atoms[a];
        if (x.kind == Quotient) return false;
        // own: from what a is computed from, which may change in the loop as well.
        auto by_fact = [&](const Fact& y, bool own = false) {
            Poly rest, c;
            i64 s = 0, n = 0;
            if (y.check || !y.q.has(a) || !split(y.q, a, rest, c) || !c.is_number(&s) || (s > 0) != up) return false;
            if (!own && varies(rest, k)) return false;
            // The value cannot be below lo in any case.
            if (up && rest.is_number(&n) && -n <= x.lo * s) return false;
            i64 by = 1;
            if (!b.divides(s) && rest.is_number(&n)) {
                i64 u = std::abs(s), q = n >= 0 ? n / u : -((-n + u - 1) / u);
                end = Poly{};
                end.add(b, up ? -q : q);
            } else if (!b.divides(s)) {
                if (s == INT64_MIN) return false;
                by = std::abs(s);
                end = times(b, rest);
                if (up) end = minus(end);
            } else {
                Poly e = b;
                e.divide(s);
                end = minus(times(e, rest));
            }
            usize tests = out.tests.size(), small = out.small.size();
            if (end.ok && meet(y.needs, at, l, out, d - 1)) return scale = by, true;
            reset(out, tests, small);
            return false;
        };
        if (each_fact(at, by_fact)) return true;
        if (x.kind == Turn || x.kind == Part) {
            end = Poly{};
            if (up) return true;
            if (x.kind == Part) {
                end.add(times(b, just(turn(x.loop))));
                return end.ok;
            }
            return last_turn(x.loop, b, at, l, out, d, end);
        }
        for (const Fact& y : Vec<Fact>(facts_about(a)))
            if (by_fact(y, true)) return true;
        // What only the type says is no limit that an array would have.
        i64 v = up ? x.lo : x.hi;
        if (v >= INT32_MAX || v <= -i64{INT32_MAX}) return false;
        if (v && may_ask && !may_guess && (x.kind == Signed || x.kind == Unsigned)
            && (x.v->op == Op::SExt8 || x.v->op == Op::SExt16 || (x.v->op == Op::Load && ty_size(x.v->mem) < 4))) {
            left_out = true;
            return false;
        }
        end = Poly{};
        end.add(b, v);
        return end.ok;
    }
    // b times the last turn of loop k that comes to `at`. b is not positive.
    bool last_turn(i32 k, const Poly& b, const Block* at, i32 l, Conds& out, int d, Poly& end) {
        if (!count_turns(k)) return false;
        const Loop& x = loops[k];
        bool after = x.stay->preds.size() == 1 && dominates(x.stay, at);
        Poly left = x.left;
        if (!after) left.add(x.by);
        const Block* pre = x.pre;
        const Vec<Need> asked = x.needs;
        i64 by = x.by, n = 0;
        bool even = x.even;
        if (!meet(asked, pre, l, out, d - 1)) return false;
        // The first turn is there in any case.
        if (!after && !holds(left, pre, l, out, d - 1)) return false;
        if (by == 1) {
            end = times(b, left);
        } else if (even && b.divides(by)) {
            Poly c = b;
            c.divide(by);
            end = times(c, left);
        } else if (left.is_number(&n)) {
            end = Poly{};
            end.add(b, n >= 0 ? n / by : 0);
        } else if (plain(left)) {
            end = times(b, just(quotient(left, by)));
        } else {
            end = b.divides(by) ? b : times(b, number(by));
            end.divide(by);
            end = times(end, left);
        }
        return end.ok;
    }

    // Can q be computed in 64 bits at `at`, in every turn of l?
    bool fits(const Poly& q, const Block* at, i32 l, Conds& out, int d) {
        if (!q.ok || d <= 0 || --work < 0) return false;
        f64 sum = 0;
        for (const Mono& t : q.m) {
            f64 p = std::fabs(f64(t.k));
            for (i32 a : t.a)
                if (a >= 0) p *= biggest(a);
            sum += p;
        }
        if (sum < 0x1p63) return true;
        Poly all;
        if (!magnitude(q, at, l, out, d, all)) return false;
        i64 n = 0;
        if (all.is_number(&n)) return n < i64{1} << 62;
        for (const Poly& p : out.small)
            if (same(p, all)) return true;
        if (!may_ask) return false;
        out.small.push_back(all);
        return true;
    }
    // A polynomial without what varies in l that is not below the magnitude of q, if its atoms stand for their magnitudes.
    bool magnitude(const Poly& q, const Block* at, i32 l, Conds& out, int d, Poly& all) {
        all = {};
        for (const Mono& t : q.m) {
            Poly p = number(t.k == INT64_MIN ? INT64_MAX : std::abs(t.k));
            for (i32 a : t.a) {
                if (a < 0) continue;
                Poly s;
                if (!magnitude(a, at, l, out, d, s)) return false;
                p = times(p, s);
            }
            all.add(p);
        }
        return all.ok;
    }
    bool magnitude(i32 a, const Block* at, i32 l, Conds& out, int d, Poly& s) {
        const Atom x = atoms[a];
        if (!varies(a, l)) {
            s = just(a);
            return can_make(a, l);
        }
        if (biggest(a) <= 0x1p32) {
            s = number(i64(biggest(a)));
            return true;
        }
        if (d <= 0 || (x.kind != Turn && x.kind != Part) || !count_turns(x.loop)) return false;
        const Vec<Need> asked = loops[x.loop].needs;
        Poly left = loops[x.loop].left;
        left.add(loops[x.loop].by);
        if (!meet(asked, loops[x.loop].pre, l, out, d - 1) || !magnitude(left, at, l, out, d - 1, s)) return false;
        s.add(1);
        return true;
    }
    f64 biggest(i32 a) const {
        const Atom& x = atoms[a];
        if (x.kind == Room || x.kind == Behind) return 0x1p62;
        if (x.pointer) return 0x1p47;
        if (x.lo == INT64_MIN || x.hi == INT64_MAX) return 0x1p63;
        return max(std::fabs(f64(x.lo)), std::fabs(f64(x.hi)));
    }

    // ---- The checks

    void find_checks() {
        for (const Loop& l : loops) {
            if (l.parent >= 0) continue;
            Vec<Block*> body = l.body;
            sort(body, [](const Block* x, const Block* y) { return x->id < y->id; });
            for (Block* b : body) {
                for (Inst* i : b->insts)
                    if (i->op == Op::Check && check_mode(i) == CheckMode::Full && !check_var_size(i) && !is_given(i)) checks.push_back({i, b, 0});
                const Inst* t = b->terminator();
                if (t && t->op == Op::CondBr && b->succs.size() == 2)
                    for (u32 k = 0; k < 2; ++k)
                        if (stops_program(b->succs[k]) && !stops_program(b->succs[1 - k])) checks.push_back({nullptr, b, k});
            }
        }
    }

    bool all_hold(const Vec<Need>& own, const Vec<Poly>& qs, const Block* at, i32 l, Conds& out) {
        usize tests = out.tests.size(), small = out.small.size();
        bool ok = meet(own, at, l, out, 6);
        for (const Poly& q : qs) ok = ok && holds(q, at, l, out);
        if (!ok) reset(out, tests, small);
        return ok;
    }
    // Is c never `truth` at `at`, if the conditions that this adds to out hold before loop l?
    bool avoid(Inst* c, bool truth, const Block* at, i32 l, Conds& out, int d = 5) {
        if (!d) return false;
        for (int k = 0; k < 6 && (c->op == Op::Eq || c->op == Op::Ne) && c->ops[1]->is_const(0) && is_boolean(c->ops[0]); ++k)
            truth ^= c->op == Op::Eq, c = c->ops[0];
        usize tests = out.tests.size(), small = out.small.size();
        if ((c->op == Op::And && truth) || (c->op == Op::Or && !truth)) {
            for (int k = 2; k-- > 0;) {
                if (is_boolean(c->ops[k]) && avoid(c->ops[k], truth, at, l, out, d - 1)) return true;
                reset(out, tests, small);
            }
            return false;
        }
        if ((c->op == Op::Or && truth) || (c->op == Op::And && !truth && is_boolean(c->ops[0]) && is_boolean(c->ops[1]))) {
            if (avoid(c->ops[0], truth, at, l, out, d - 1) && avoid(c->ops[1], truth, at, l, out, d - 1)) return true;
            reset(out, tests, small);
            return false;
        }
        Vec<Need> own;
        Vec<Poly> qs;
        if (c->op == Op::Ovf && truth && !(c->imm & ovf_unsigned)) {
            bool narrow = c->ops[0]->ty == Ty::I32;
            {
                Collect got(*this);
                Poly x = view(c->ops[0], false), y = view(c->ops[1], false), r = x;
                if ((c->imm & 3) == ovf_mul) r = times(x, y);
                else r.add(y, (c->imm & 3) == ovf_sub ? -1 : 1);
                if (narrow) {
                    Poly low = r;
                    low.add(-i64{INT32_MIN});
                    qs = {low, minus(number(INT32_MAX), r)};
                } else {
                    need(r, nullptr, true);
                }
                if (!r.ok) return false;
                own = std::move(got.got);
            }
            if (all_hold(own, qs, at, l, out)) return true;
        } else {
            Relation r;
            bool told = false;
            {
                Collect got(*this);
                told = relation(c, !truth, r);
                own = std::move(got.got);
            }
            if (told) {
                Poly d0 = minus(r.y, r.x), e = minus(d0);
                if (r.wide) qs.push_back(r.x);
                if (r.op == Op::Ne) {
                    // Above or below. Without a test, if possible.
                    d0.add(-1), e.add(-1);
                    for (int with_tests = 0; with_tests < 2; ++with_tests)
                        for (const Poly& way : {d0, e}) {
                            if (all_hold(own, {way}, at, l, out) && (with_tests || (out.tests.size() == tests && out.small.size() == small)))
                                return true;
                            reset(out, tests, small);
                        }
                } else {
                    if (r.op == Op::Slt) d0.add(-1);
                    qs.push_back(d0);
                    if (r.op == Op::Eq) qs.push_back(e);
                    if (all_hold(own, qs, at, l, out)) return true;
                }
            }
        }
        // A condition that does not change can be tested as it is.
        if (c->ty == Ty::I32 && is_boolean(c) && !c->is_const()) {
            i32 a = atom(Signed, c, -1, 0, 1);
            if (varies(a, l) || !can_make(a, l)) return false;
            Poly q = truth ? minus(just(a)) : just(a);
            if (!truth) q.add(-1);
            return known(q, at, l, out, 1) || ask(q, out);
        }
        return false;
    }

    // What v is a constant distance away from.
    static const Inst* root_of_const(const Inst* v) {
        while (v->op == Op::Add && v->ops[1]->is_const()) v = v->ops[0];
        return v;
    }
    Inst* root_of(Inst* v, Vec<const Inst*>& active, int depth = 6) {
        for (;;) {
            if (Inst* p = pointer_operand(v)) {
                v = p;
                continue;
            }
            if (v->op != Op::Phi || !depth || contains(active, v)) return v;
            Inst* r = nullptr;
            active.push_back(v);
            for (Inst* o : v->ops) {
                Inst* x = root_of(o, active, depth - 1);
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

    // Can the check be decided before loop l? Then what has to hold there is added to out. Those that can take little work. One
    // that cannot must not take what the others need.
    bool plan(const Found& c, i32 l, Conds& out) {
        const int before = work, most = min(work, max_plan);
        work = most;
        bool ok = decide(c, l, out);
        work += before - most;
        return ok;
    }
    bool decide(const Found& c, i32 l, Conds& out) {
        const usize tests = out.tests.size(), small = out.small.size();
        if (!c.check) return avoid(c.block->terminator()->ops[0], c.bad == 0, c.block, l, out);
        Inst* i = c.check;
        Vec<const Inst*> active;
        Inst* root = root_of(i->ops[1], active);
        if (inside(root->block, l)) return false;
        i64 whole = object_size(&m, root);
        if (whole < 0 && loops[l].frees) return false;
        Vec<Need> own;
        Poly start;
        {
            Collect got(*this);
            start = minus(mod(i->ops[0]), mod(root));
            own = std::move(got.got);
        }
        if (!start.ok) return false;
        Poly end = whole >= 0 ? number(whole) : just(atom(Room, root, -1, 0, i64{1} << 62));
        end.add(start, -1);
        end.add(-i64(check_size(i)));
        may_guess = whole >= 0 || guess;
        bool ok = all_hold(own, {start, end}, c.block, l, out);
        if (!ok && whole < 0 && may_ask) {
            // The pointer can be one into the middle of an object.
            reset(out, tests, small);
            start.add(just(atom(Behind, root, -1, 0, i64{1} << 62)));
            may_guess = false;
            ok = all_hold(own, {start, end}, c.block, l, out);
        }
        may_guess = true;
        return ok;
    }

    // ---- The copy

    void visit(i32 l) {
        const Vec<Block*> body = loops[l].body;
        auto open = [&](const Found& c) { return !c.gone && inside(c.block, l); };
        if (none_of(checks, open) || work <= 0) return;
        target = l;
        form_of.clear(), forms.clear(), form_keys.clear(), facts.clear(), own_facts.clear();
        facts_of.assign(f.blocks.size(), -1);
        for (Loop& x : loops) x.counted = 0, x.by = 0;

        usize size = 0;
        for (const Block* b : body) size += b->insts.size();
        bool fits_in = !loops[l].odd && !loops[l].h->cold && size <= max_region && growth + size <= max_growth;
        Vec<usize> now;
        Conds all;
        f64 gain = 0;
        bool later = false;
        // First what holds without a test.
        if (loops[l].pre)
            for (Found& c : checks)
                if (open(c) && plan(c, l, all)) drop(c);
        const bool nest = any_of(loops, [l](const Loop& x) { return x.parent == l; });
        may_ask = true;
        if (loops[l].pre && fits_in && !(guess && nest))
            for (usize k = 0; k < checks.size(); ++k) {
                Found& c = checks[k];
                if (!open(c)) continue;
                usize tests = all.tests.size(), small = all.small.size();
                if (!plan(c, l, all) || all.tests.size() > (nest ? max_nest_tests : max_tests) || level_for(all) < 0) {
                    reset(all, tests, small);
                    continue;
                }
                now.push_back(k);
                gain += f64(u64{1} << (3 * min(loops[loop_at(c.block)].depth - loops[l].depth, 6)));
            }
        may_ask = false;
        if (!now.empty() && gain * 60 >= f64(size)) {
            usize blocks = f.blocks.size();
            leave_out(all);
            forget_bounds(0);
            later = version(l, all) && !last && any_of(loops, [l](const Loop& x) { return x.parent == l; });
            growth += f.blocks.size() > blocks ? size : 0;
            for (usize k : now) drop(checks[k]);
        }
        reset(all, 0, 0);
        // The loops in this one can say more once the loads have left it.
        if (later) return void(again = true);
        for (usize k = 0, n = loops.size(); k < n; ++k)
            if (loops[k].parent == l) visit(i32(k));
    }
    // Drops the tests that follow from others.
    void leave_out(Conds& c) {
        auto about_one = [](const Poly& q) {
            usize n = 0;
            for (const Mono& t : q.m) n += t.a[0] < 0 ? 0 : t.degree() == 1 ? 1 : 2;
            return n == 1;
        };
        Vec<u8> out(c.tests.size(), 0);
        for (usize k = 0; k < c.tests.size(); ++k) {
            const Poly& q = c.tests[k];
            const bool one = about_one(q);
            out[k] = !one && never_negative(q, true);
            for (usize j = 0; j < c.tests.size() && !out[k]; ++j) {
                if (j == k || out[j]) continue;
                Poly r = minus(q, c.tests[j]);
                i64 n = 0;
                out[k] = r.ok && (one ? r.is_number(&n) && n >= 0 : never_negative(r, true));
            }
        }
        usize w = 0;
        for (usize k = 0; k < c.tests.size(); ++k)
            if (!out[k]) {
                if (w != k) c.tests[w] = std::move(c.tests[k]);
                ++w;
            }
        c.tests.resize(w);
    }

    // How large the atoms of the conditions may be, by the degree they occur in, as powers of two.
    static constexpr i32 limits[4][3] = {{52, 28, 18}, {48, 26, 17}, {44, 24, 16}, {38, 20, 13}};
    f64 bound(const Poly& q, int level) const {
        f64 sum = 0;
        for (const Mono& t : q.m) {
            int n = t.degree();
            f64 p = std::fabs(f64(t.k));
            for (i32 a : t.a) {
                if (a < 0) continue;
                f64 v = biggest(a);
                if (atoms[a].kind == Quotient) v = min(v, bound(atoms[a].over, level) / f64(atoms[a].by) + 1);
                else if (!atoms[a].pointer || n > 1) v = min(v, std::ldexp(1.0, limits[level][n - 1]));
                p *= v;
            }
            if (n == 1 && t.k == 1 && (atoms[t.a[0]].kind == Room || atoms[t.a[0]].kind == Behind)) continue;
            sum += p;
        }
        return sum;
    }
    int level_for(const Conds& c) const {
        for (int level = 0; level < 4; ++level) {
            auto ok = [&](const Poly& q) { return bound(q, level) < 0x1p61; };
            if (std::ranges::all_of(c.tests, ok) && std::ranges::all_of(c.small, ok)) return level;
        }
        return -1;
    }

    void drop(Found& c) {
        c.gone = changed = true;
        if (c.check) {
            c.block->erase_inst(c.check);
            c.check->dead = true;
            return;
        }
        Block* b = c.block;
        Block* stop = b->succs[c.bad];
        Block* keep = b->succs[1 - c.bad];
        facts_in(keep);
        remove_pred(stop, b);
        set_form(b->terminator(), Op::Br, {});
        b->succs = {keep};
    }

    using Made = UnorderedMap<i32, Inst*>;
    // An atom as a number of 64 bits, computed at b.
    Inst* make_atom(i32 a, IRBuilder& b, Made& made, i32 l) {
        if (auto it = made.find(a); it != made.end()) return it->second;
        const Atom x = atoms[a];
        Inst* r = x.v;
        if (x.kind == Quotient) {
            Inst* over = make_poly(x.over, b, made, l);
            r = is_pow2(x.by) ? b.make(Op::Sar, Ty::I64, {over, b.constant(Ty::I64, std::countr_zero(u64(x.by)))})
                              : b.make(Op::SDiv, Ty::I64, {over, b.constant(Ty::I64, x.by)});
            return made[a] = r;
        }
        for (i32 k = loop_at(x.v->block); k >= 0; k = loops[k].parent)
            if (loops[k].versioned && !within_loop(l, k)) {
                r = b.load(x.v->ty, x.v->ty, slot_of[x.v]);
                break;
            }
        if (x.kind == Room || x.kind == Behind) {
            r = b.make(Op::Avail, Ty::I64, {r});
            set_imm(r, check_imm(CheckMode::Full, x.kind == Room));
        } else if (x.v->ty != Ty::I64) {
            r = b.make(x.kind == Unsigned ? Op::ZExt : Op::SExt, Ty::I64, {r});
        }
        return made[a] = r;
    }
    Inst* make_poly(const Poly& p, IRBuilder& b, Made& made, i32 l) {
        Inst* sum = nullptr;
        for (int neg = 0; neg < 2; ++neg)
            for (const Mono& t : p.m) {
                if (t.a[0] < 0 || (t.k < 0) != (neg == 1)) continue;
                Inst* v = nullptr;
                for (i32 a : t.a)
                    if (a >= 0) {
                        Inst* y = make_atom(a, b, made, l);
                        v = v ? b.make(Op::Mul, Ty::I64, {v, y}) : y;
                    }
                i64 k = sum ? std::abs(t.k) : t.k;
                if (is_pow2(k)) v = k == 1 ? v : b.make(Op::Shl, Ty::I64, {v, b.constant(Ty::I64, std::countr_zero(u64(k)))});
                else v = b.make(Op::Mul, Ty::I64, {v, b.constant(Ty::I64, k)});
                sum = sum ? b.make(neg ? Op::Sub : Op::Add, Ty::I64, {sum, v}) : v;
            }
        i64 c = p.constant();
        if (!sum) return b.constant(Ty::I64, c);
        return c ? b.make(Op::Add, Ty::I64, {sum, b.constant(Ty::I64, c)}) : sum;
    }

    // Is a condition not met? Null: that needs no test, because the values cannot be that large.
    Inst* make_test(i32 l, const Conds& conds) {
        const Block* pre = loops[l].pre;
        IRBuilder b = IRBuilder(f).before_terminator(loops[l].pre);
        Made made;
        Inst* all = nullptr;
        auto join = [&](Inst* v) { all = all ? b.make(Op::Or, Ty::I64, {all, v}) : v; };
        int level = level_for(conds);
        Vec<Pair<i32, int>> seen;
        auto note = [&](auto& self, const Poly& q) -> void {
            for (const Mono& t : q.m)
                for (i32 a : t.a) {
                    if (a < 0) continue;
                    if (atoms[a].kind == Quotient) self(self, atoms[a].over);
                    if (atoms[a].kind == Quotient || atoms[a].kind == Room || atoms[a].kind == Behind) continue;
                    bool had = false;
                    for (auto& [y, most] : seen)
                        if (y == a) had = true, most = max(most, t.degree());
                    if (!had) seen.push_back({a, t.degree()});
                }
        };
        for (const Poly& q : conds.tests) note(note, q);
        for (const Poly& q : conds.small) note(note, q);
        for (auto [a, n] : seen) {
            i64 top = i64{1} << limits[level][n - 1];
            if (biggest(a) <= f64(top)) continue;
            Conds none;
            Poly low = just(a), high = minus(number(top), just(a));
            low.add(top);
            // Values above it make another condition fail in most cases. Below, a loop has no turns.
            if (atoms[a].hi > top) join(make_poly(high, b, made, l));
            bool tested = any_of(conds.tests, [&](const Poly& q) { return same(q, just(a)); });
            if (atoms[a].lo < -top && !tested && !known(low, pre, l, none, 2))
                join(make_poly(low, b, made, l));
        }
        for (const Poly& q : conds.tests) join(make_poly(q, b, made, l));
        return all ? b.make(Op::Slt, Ty::I32, {all, b.constant(Ty::I64, 0)}) : nullptr;
    }

    Inst* slot_for(Inst* v) {
        Inst*& slot = slot_of[v];
        if (slot) return slot;
        Block* b = v->block;
        slot = f.new_inst(Op::Alloca, ptr_ty);
        slot->imm = max<i64>(ty_size(v->ty), 4);
        slots.push_back(slot);
        f.blocks[0]->insert_at(0, slot);
        IRBuilder(f).at_index(b, v->op == Op::Phi ? b->count_leading(Op::Phi) : b->index_of(v) + 1).store(v->ty, slot, v);
        return slot;
    }

    // Makes a copy of loop l without checks. True if loads may leave it that could not before.
    bool version(i32 l, const Conds& conds) {
        versioned = true;
        Block* h = loops[l].h;
        Block* pre = dedicated_preheader(f, h, loops[l].pre);
        loops[l].pre = pre;
        note_block(pre, loops[l].parent);
        Inst* bad = make_test(l, conds);
        if (!bad) return false;
        // The loop, and the blocks that report its bugs.
        Vec<Block*> region = loops[l].body;
        Vec<u8> in(f.blocks.size(), 0);
        for (const Block* b : region) in[b->id] = 1;
        for (usize k = 0, n = region.size(); k < n; ++k)
            for (Block* s : BlockList(region[k]->succs))
                if (!in[s->id] && stops_program(s) && std::ranges::all_of(s->preds, [&](const Block* p) { return in[p->id] == 1; }))
                    in[s->id] = 2, region.push_back(s);
        // A value that is used after the loop goes through memory for now.
        for (Block* b : region)
            for (Inst* v : Vec<Inst*>(b->insts)) {
                if (v->ty == Ty::None || v->is_const() || usize(v->id) >= old_ids) continue;
                for (Inst* u : uses.of(v)) {
                    if (u->dead || in[u->block->id]) {
                        if (u->dead || u->op != Op::Phi) continue;
                    }
                    for (usize j = 0; j < u->ops.size(); ++j) {
                        if (u->ops[j] != v) continue;
                        Block* from = u->op == Op::Phi ? u->block->preds[j] : u->block;
                        if (in[from->id]) continue;
                        IRBuilder at = u->op == Op::Phi ? IRBuilder(f).before_terminator(from) : IRBuilder(f).before(u);
                        set_operand(u, j, at.load(v->ty, v->ty, slot_for(v)));
                    }
                }
            }
        Vec<Block*> bmap(f.blocks.size(), nullptr);
        ValueMap vm(usize(f.next_id));
        clone_region(f, region, bmap, vm);
        for (Block* b : region) {
            Block* c = bmap[b->id];
            c->cold = true, c->hint_cold = b->hint_cold, c->in_handler = b->in_handler;
            if (c->count) c->count = 1;
            for (Block* s : BlockList(b->succs)) {
                if (in[s->id]) continue;
                usize k = pred_index(s, b);
                s->preds.push_back(c);
                for (Inst* i : s->phis()) add_operand(i, vm.get(i->ops[k]));
            }
        }
        Block* slow = bmap[h->id];
        set_form(pre->terminator(), Op::CondBr, {bad});
        pre->succs = {slow, h};
        Block* to_slow = dedicated_preheader(f, slow, pre);
        to_slow->cold = true;
        note_block(to_slow, loops[l].parent);
        Block* to_fast = dedicated_preheader(f, h, pre);
        note_block(to_fast, loops[l].parent);
        // The objects that have a fixed number of bytes at least: loads from them can leave the loop.
        bool given = false;
        for (const Poly& q : conds.tests) {
            i64 n = -q.constant();
            if (q.m.size() != 2 || n <= 0) continue;
            const Mono& t = q.m[q.m[0].a[0] < 0];
            if (t.degree() != 1 || t.k != 1 || atoms[t.a[0]].kind != Room) continue;
            Inst* p = atoms[t.a[0]].v;
            Inst* c = IRBuilder(f).before_terminator(to_fast).make(Op::Check, Ty::None, {p, p});
            set_imm(c, check_imm(CheckMode::Full, u32(min<i64>(n, check_max_size)), check_given));
            given = given || any_of(loops[l].body, [&](const Block* b) {
                return any_of(b->insts, [&](const Inst* i) { return i->op == Op::Load && root_of_const(i->ops[0]) == p; });
            });
        }
        loops[l].pre = to_fast, loops[l].versioned = true;
        f.cfg_changed();
        return given;
    }
    void note_block(const Block* b, i32 l) {
        if (usize(b->id) >= loop_of.size()) loop_of.resize(usize(b->id) + 1, -1), header.resize(usize(b->id) + 1, -1);
        if (loop_of[b->id] < 0) loop_of[b->id] = l;
    }

    bool run() {
        find_loops();
        find_checks();
        if (checks.empty()) return false;
        uses.build(f);
        old_ids = usize(f.next_id);
        for (usize k = 0, n = loops.size(); k < n; ++k)
            if (loops[k].parent < 0) visit(i32(k));
        if (!changed) return false;
        remove_unreachable(f);
        compute_rpo(f);
        if (!slots.empty()) promote_allocas(f, &slots);
        return true;
    }
};

}

bool version_checked_loops(const Module& m, Function& f, bool last, MoreLoops& more) {
    const bool guess = exchange(more, MoreLoops::None) == MoreLoops::Guesses;
    if (f.calls_setjmp || has_musttail(f)) return false;
    compute_rpo(f);
    compute_dominators(f);
    if (!any_single_entry_loop(f)) return false;
    Versioner v(m, f);
    v.last = last || guess, v.guess = guess;
    bool changed = v.run();
    if (v.again) more = MoreLoops::Loads;
    else if (v.left_out && !guess) more = MoreLoops::Guesses;
    return changed;
}

}
