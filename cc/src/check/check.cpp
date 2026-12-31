// The ways through the program, and the reports. See exec.h

#include "check/exec.h"

namespace Ftl::Check {

// ---- the ways through the program -----------------------------------------------------------------------------------

void Exec::start_way() {
    while (pool.size() < 1) pool.push_back(std::make_unique<Obj>());
    nobj = 1, result = 0;
    syms.assign(1, Sym());
    undefs.assign(1, UndefAt{});
    res.assign(1, Resource());
    env.clear(), globals.clear(), unmet.clear(), order.clear(), texts.clear(), frames.clear(), lens.clear(), spots.clear(), olds.assign(1, Old()), chars.assign(1, CharAt()), turns.clear(), here.clear(), sinks.clear();
    unjoined.clear(), handles.clear(), locks.clear(), closed_std = 0, touches.clear(), handed.clear(), building.clear(), started.clear(), others = None, atomic = false, handlers.clear(), looked.clear(), pending.clear(), temps.clear(), spare.clear(), heaps.clear();
    env_base = 0, frame_ids = 0, lib_steps = 0;
    halt = Halt::No, seek = nullptr, ret = Val(), ret_at = {}, stack_objs = false, in_loop_test = entering = false, counting = false, questions = 0;
    forks = reads = 0, heap_live = scan_count = 0, thread = threads = 0, thread_began = 0, alone = asleep = false, slept_on = Val(), locks_held = 0, watches = 0, watched = Val();
    plain = left = cut = false, decl_init = nullptr, store_at = {}, asked = 0;
    refused = false, reached = nullptr, places.clear(), tried.clear(), nulled.clear();
    epoch = 1, guesses.clear(), made.clear(), under.clear(), rests = loop_rests = call_rests = 0, relations.assign(1, Relation()), answers_used.clear(), ground = {}, far_fetched = two = false, deduced = 0, never_null = 0, stranger = came_back = since = last_open = 0;
    known_loose[0].clear(), known_loose[1].clear(), known_unseen[0].clear(), known_unseen[1].clear(), made_of = {}, settled.clear(), recalls = 0, answers.clear(), lessons.clear(), environment.clear(), ciphers.clear(), logons.clear();
#ifdef FTL_CHECK_DUMP
    trail.clear();
#endif
}

// Follows f along one way after the other, until there is no other way or no time left. Compiling must stay fast: of what is
// found in real programs, nearly all is found within this time, and only few of it on ways that only go where others went
void Exec::run_entry(const Func* f) {
    entry = f;
    bool main = f == start;
    steps0 = steps, ways0 = ways, more0 = -1;
    long most = main ? 500000 : f->attrs & FnAttr::Internal ? 10000 : 50000, least = most / 10;
#ifdef FTL_CHECK_DUMP
    if (const char* v = std::getenv(main ? "VMAIN" : "VROOT")) std::sscanf(v, "%ld,%ld", &most, &least);
#endif
    max_steps = steps + most;
    fresh_ways.clear(), other_ways.clear(), more_ways.clear(), poor_ways.clear(), edges.clear(), states.clear(), too_long.clear(), stumbled.clear();
    long end = 0;  // once only ways without memory are left: when to stop. None of them gets more than a quarter of the time
    Vec<u8> way;
    const Func* in = nullptr;  // where this way goes where no other went
    for (;;) {
        start_way();
        script = &way;
        Vec<Val> args;
        u32 count = 0;
        for (usize k = 0; k < f->params.size(); ++k) {
            const Type* t = f->params[k]->ty;
            if (const bool back = f->ty->base->is_aggregate(); f != start && k == 0 && (back || f->is_ctor)) {
                // whoever calls it has just made room for it, and no other pointer leads there. It can be a part of something larger
                result = new_obj(OK::Other, back ? i64(f->ty->base->size) : -1, f->loc);
                obj(result).fill = BUnk, obj(result).origin = 0;
                args.push_back(Val::ptr(result));
            } else if (f != start && t->is_aggregate() && t->size) {
                u32 id = new_obj(OK::Other, t->size, f->params[k]->loc);
                obj(id).fill = BUnk, obj(id).origin = 0;
                args.push_back(Val::ptr(id));
            } else if (f != start) args.push_back(t->is_integer() ? fresh(t, 0, false, f->params[k]->loc) : Val());
            else if (k == 0) args.push_back(fresh(Types::int_type, FromArgs, false, f->loc, 1, INT32_MAX)), count = args[0].sym;
            else {
                u32 id = new_obj(OK::Other, -1, f->loc);
                obj(id).opaque = obj(id).texts = true, obj(id).count = k == 1 ? count : 0;
                args.push_back(Val::ptr(id));
            }
        }
        [[maybe_unused]] long from = steps;
        // main of a file that is compiled by itself does not call what gives the variables their first values
        if (Vec<Val> none; f == start && prog.unit_init) set_up(prog.unit_init, none, nullptr);
        enter(f, args, nullptr);
#ifdef FTL_CHECK_DUMP
        if (std::getenv("VWAY"))
            std::fprintf(stderr, "way %d: %ld steps, %zu decisions, %zu of them given, halt %d%s%s%s at %s, waiting %zu %zu %zu\n", ways, steps - from, turns.size(), way.size(), int(halt), left ? " left" : "", cut ? " cut" : "", exhausted ? " exhausted" : "", diag_where(last_at).c_str(), fresh_ways.size(), other_ways.size(), more_ways.size());
#endif
        ++ways;
        script = nullptr;
        // what is left in memory at the end is for others when they can see it. A way that was not followed to its end
        // says nothing about what is in memory
        if (!cut) look_at_all(halt == Halt::No || left);
        if (exhausted && end) {
            if (facts.complete = exhausted = false; steps >= end) return;
        } else if (exhausted) {
            // where no way went, or where one stumbled over something, the function is looked at by itself
            for (const Func* g : stumbled)
                if (g != f) not_done(g);
            for (usize k = fresh_ways.next; k < fresh_ways.all.size(); ++k)
                if (const Way& w = fresh_ways.all[k]; w.in && w.in != f && !edges[w.site].n[w.turns.back()]) not_done(w.in);
            if (in && in != f) not_done(in);
            facts.complete = exhausted = false;
            fresh_ways.clear(), other_ways.clear(), more_ways.clear();
        }
        bool any = false;
        in = nullptr;
        while (fresh_ways.size() && !any) {
            Way w = fresh_ways.take();
            u8 side = w.turns.back();
            if (!edges[w.site].n[side]) way = std::move(w.turns), in = w.in, any = true;
            else (edges[w.chain].n[side] ? more_ways : other_ways).all.push_back(std::move(w));
        }
        while (other_ways.size() && !any) {
            Way w = other_ways.take();
            if (!edges[w.chain].n[w.turns.back()]) way = std::move(w.turns), any = true;
            else more_ways.all.push_back(std::move(w));
        }
        if (!any && more_ways.size()) {
            if (more0 < 0) more0 = steps, max_steps = min(max_steps, steps + least + (steps - steps0));
            way = more_ways.take().turns, any = true;
        }
        while (poor_ways.size() && !any) {
            Way w = poor_ways.take();
            if (edges[w.chain].n[w.turns.back()]) continue;
            if (!end) end = steps + most / 5;
            way = std::move(w.turns), any = true;
        }
        if (end) max_steps = min(end, steps + most / 20);
        if (!any) return;
    }
}

// Buffers can be large: eight bytes at a time, and four times that side by side
static u64 key_of_bytes(const Obj& o) {
    constexpr u64 ones = 0x0101010101010101ull;
    static_assert(BKnown == 1 && BSideOn < 8);
    u64 lanes[4] = {1, 2, 3, 4};
    auto mix = [&](u64& h, usize at, usize n) {
        u64 s = 0, b = 0;
        std::memcpy(&s, o.s.data() + at, n), std::memcpy(&b, o.b.data() + at, n);
        // only the bytes that are known count
        u64 other = s ^ ones, known = ~(other | other >> 1 | other >> 2) & ones;
        h = (h ^ (s * 0x9e3779b97f4a7c15ull + (b & known * 255))) * 0x9fb21c651e98df25ull, h ^= h >> 32;
    };
    usize at = 0, n = o.s.size();
    for (; at + 32 <= n; at += 32) mix(lanes[0], at, 8), mix(lanes[1], at + 8, 8), mix(lanes[2], at + 16, 8), mix(lanes[3], at + 24, 8);
    for (; at < n; at += 8) mix(lanes[at / 8 % 4], at, min<usize>(n - at, 8));
    u64 h = n;
    for (u64 l : lanes) h = (h ^ l) * 0x9fb21c651e98df25ull, h ^= h >> 32;
    return h;
}

// The bytes that are known, of an object that is unknown apart from them
static u64 key_of_known(const Obj& o) {
    constexpr u64 ones = 0x0101010101010101ull;
    u64 h = 0;
    for (usize at = 0; at < o.s.size(); at += 8) {
        const usize n = min<usize>(o.s.size() - at, 8);
        u64 s = 0, b = 0;
        std::memcpy(&s, o.s.data() + at, n);
        const u64 other = s ^ ones, known = ~(other | other >> 1 | other >> 2) & ones;
        if (!known) continue;
        std::memcpy(&b, o.b.data() + at, n);
        h = (h ^ (known + at) * 0x9e3779b97f4a7c15ull ^ (b & known * 255)) * 0x9fb21c651e98df25ull, h ^= h >> 32;
    }
    return h;
}

// The values that an object holds and that are not just bytes, and where they are
template <class F> static void each_side(const Obj& o, F&& f) {
    if (o.side.empty()) return;
    constexpr u64 ones = 0x0101010101010101ull;
    for (usize i = 0, end = o.s.size(); i < end; ++i) {
        for (u64 s; i + 8 <= end; i += 8) {
            std::memcpy(&s, o.s.data() + i, 8);
            if (s ^= ones * BSide; (s - ones) & ~s & ones << 7) break;
        }
        if (i >= end || o.s[i] != BSide) continue;
        u32 at = 0;
        usize n = 1;
        while (i + n < end && o.s[i + n] == BSideOn) ++n;
        std::memcpy(&at, o.b.data() + i, min<usize>(n, 4));
        if (at < o.side.size()) f(o.side[at].v, i);
    }
}

// Stands for all that can still happen from here on. When two ways have the same, one of them is enough.
// Objects and symbols count by the order in which they are met, because their numbers differ from way to way.
u64 Exec::state_key(const void* place) {
    // a value that can be anything is as good as one that nobody has looked at
    auto anything = [&](const Val& v) {
        if (v.from || v.res || v.mul > 1 || v.i) return false;
        const Sym& s = syms[v.k == VK::Int ? v.sym : v.nul];
        if (v.k == VK::Unk) return !s.behind && !s.gone.at.line && s.r.lo == 0 && s.r.hi == 1;
        Rng all = v.k == VK::Int && v.sym && s.ty ? type_range(s.ty) : Rng{0, 0};
        return v.k == VK::Int && v.sym && v.mul == 1 && s.op == SOp::None && !s.n_except && !s.not0 && s.ty && s.r.lo == all.lo && s.r.hi == all.hi;
    };
    u64 h = 14695981039346656037ull;
    auto mix = [&](u64 v) { h = (h ^ v) * 0x9fb21c651e98df25ull, h ^= h >> 32; };
    if (key_obj.size() < nobj) key_obj.resize(nobj * 2, 0);
    if (key_sym.size() < syms.size()) key_sym.resize(syms.size() * 2, 0);
    key_work.clear();
    u64 round = ++key_round << 32;
    u32 n_sym = 0;
    auto object = [&](u32 id) {
        if (key_obj[id] < round) key_work.push_back(id), key_obj[id] = round + key_work.size();
        mix(key_obj[id] - round);
    };
    auto sym = [&](auto&& self, u32 id, int depth) -> void {
        if (key_sym[id] >= round) return mix(key_sym[id] - round);
        key_sym[id] = round + ++n_sym;
        const Sym& s = syms[id];
        mix(u64(s.r.lo)), mix(u64(s.r.lo >> 64)), mix(u64(s.r.hi)), mix(u64(s.r.hi >> 64));
        if (s.fp) mix(std::bit_cast<u64>(s.flo)), mix(std::bit_cast<u64>(s.fhi));
        mix(u64(s.op) | u64(s.cmp) << 8 | u64(s.from) << 16 | u64(s.wide.lo) << 62 | u64(s.wide.hi) << 63 | u64(s.not0) << 25 | u64(s.n_except) << 26 | u64(s.gone.at.line) << 32);
        for (u8 k = 0; k < s.n_except; ++k) mix(u64(s.except[k]));
        if (depth < 8)
            for (const Val* v : {&s.x, &s.y})
                if (v->k == VK::Int || v->k == VK::Flt) {
                    mix(u64(v->i)), mix(u64(v->mul));
                    if (v->sym) self(self, v->sym, depth + 1);
                } else if (s.op == SOp::At) {
                    self(self, base(*v), depth + 1);
                }
        if (s.behind && obj(s.behind).listed) object(s.behind);
    };
    auto value = [&](const Val& v) {
        mix(u64(v.k) | u64(v.from) << 8 | u64(v.neg) << 16 | u64(v.mixed) << 24 | u64(v.given) << 25 | u64(v.moot) << 26 | u64(v.mul != 0) << 27);
        mix(u64(v.i));
        if (v.k == VK::Flt) mix(std::bit_cast<u64>(v.f));
        if (v.sym) mix(u64(v.mul)), sym(sym, v.sym, 0);
        if (v.def && !facts.defs[v.def].used) mix(u64{1} << 40 | v.def);
        if (v.k == VK::Ptr) {
            object(v.obj), mix(u64(v.blo) << 32 | v.bhi);
            if (v.nul) sym(sym, v.nul, 0);
        }
        if (v.k == VK::Int && v.res) mix(u64(res[v.res].state) + 77);
        if (v.k == VK::Unk)
            for (u32 s : {v.nul, v.res})
                if (s) sym(sym, s, 0);
    };
    mix(u64(usize(place)));
    for (const Frame& f : frames) mix(u64(usize(f.call)));
    mix(u64(thread) | u64(closed_std) << 48 | u64(locks_held) << 8 | u64(sinks.size()) << 16 | u64(alone) << 40 | u64(asleep) << 41 | u64(others) << 42 | u64(came_back != 0) << 44);
    for (const Handler& s : handlers) mix(u64(s.sig) ^ u64(usize(s.f)));
    for (const Looked& l : looked) mix(u64(l.loc.line) << 20 | l.loc.col);
    for (const Pending& p : pending) mix(u64(p.at.line) << 20 | p.at.col | u64{1} << 60);
    for (const Answer& a : answers)
        if (a.f->runtime && still(a)) mix(u64(usize(a.f))), value(a.v);
    for (const TempFile& f : temps) mix(u64(f.removed) + 5);
    for (const Cipher& c : ciphers) sym(sym, c.sym, 0), mix(u64(c.fed) | u64(c.fixed) << 1);
    for (const Logon& l : logons) mix(u64(l.at.line) << 20 | l.at.col | u64{1} << 59);
    for (const LockAt& l : locks)
        if (res[l.res].state == Resource::Open) mix(u64(l.at) << 8 | res[l.res].holder);
    for (const Slot& s : env) {
        const Obj& o = obj(s.obj);
        if (!o.ended && !(o.scalar && s.v->is_temp)) mix(u64(usize(s.v))), object(s.obj);
    }
    // a variable that still holds what it did at the start only counts when something was found out about that
    auto learnt = [&](const Obj& o) {
        if (!o.met || o.scalar) return o.met && !anything(o.v);
        bool any = false;
        each_side(o, [&](const Val& v, usize) { any = any || !anything(v); });
        return any;
    };
    for (const auto& g : order)
        if (const Obj& o = obj(g.second); o.ver || learnt(o)) mix(u64(usize(g.first))), object(g.second);
    u64 lost = 0;
    for (usize k = 0; k < key_work.size(); ++k) {
        Obj& o = obj(key_work[k]);
        mix(u64(o.kind) | u64(o.how) << 8 | u64(o.scalar) << 16 | u64(o.freed) << 17 | u64(o.ended) << 18 | u64(o.opaque) << 19 | u64(o.shared) << 20
            | u64(o.locked) << 21 | u64(o.beyond) << 22 | u64(o.fill) << 24 | u64(o.fill_from) << 32 | u64(o.width_set) << 62 | u64(o.made_up != nullptr) << 63);
        if (o.freed || o.ended) continue;
        const bool still_first = o.kind == OK::Global && !o.ver;
        if (o.unseen || (still_first && !o.scalar)) {  // only what was found out about it
            if (!still_first) mix(key_of_known(o));
            each_side(o, [&](const Val& v, usize at) {
                if (!anything(v)) mix(u64(at)), value(v);
            });
            continue;
        }
        mix(u64(o.size));
        if (o.size < 0) value(o.vsize);
        if (o.nul) sym(sym, o.nul, 0);
        if (o.res) mix(u64(res[o.res].state) | u64(res[o.res].bound) << 1 | u64(res[o.res].listening) << 2);
        if (o.scalar) {
            value(o.v);
            continue;
        }
        if (o.key_ver != o.ver || !o.key) {
            steps += long(o.s.size() / 1024);
            o.key = key_of_bytes(o) | 1, o.key_ver = o.ver;
        }
        mix(o.key);
        for (const Held& h : o.held)
            if (!facts.defs[h.def].used) mix(u64(h.at)), mix(u64{1} << 40 | h.def);
        each_side(o, [&](const Val& v, usize) { value(v); });
    }
    if (heap_live)
        for (u32 k : heaps)
            if (const Obj& o = obj(k); !o.freed && key_obj[k] < round) lost += (u64(o.made.line) << 16 | o.made.col) * 0x9e3779b97f4a7c15ull;
    mix(lost);
    for (const Spot& s : spots)
        if (s.ver == obj(s.obj).ver && key_obj[s.obj] >= round && key_sym[s.at.sym] >= round) mix(u64(s.at.i)), mix(u64(s.at.mul)), sym(sym, s.at.sym, 0), object(s.obj), value(s.v);
    // what is known about sums and comparisons of values that are still there
    auto part = [&](auto&& self, const Val& v, int depth) -> u64 {
        u64 p = u64(v.k) << 56 ^ u64(v.i);
        if (v.k == VK::Ptr) {
            if (key_obj[v.obj] < round) return 0;
            p ^= (key_obj[v.obj] - round) << 32;
        }
        u32 id = v.k == VK::Unk ? base(v) : v.sym;
        if (!id) return v.k == VK::Unk ? 0 : (p ^ (v.k == VK::Flt ? std::bit_cast<u64>(v.f) : 0)) * 0x9fb21c651e98df25ull | 1;
        p ^= u64(v.mul) << 40;
        if (key_sym[id] >= round) return (p ^ (key_sym[id] - round) << 20) * 0x9fb21c651e98df25ull | 1;
        const Sym& s = syms[id];
        if ((s.op == SOp::None && s.cmp == ExprKind{}) || depth > 6) return 0;
        u64 x = self(self, s.x, depth + 1), y = s.y.k == VK::Unk && !base(s.y) ? 1 : self(self, s.y, depth + 1);
        if (!x || !y) return 0;
        for (u64 q : {x, y, u64(s.r.lo), u64(s.r.hi), u64(s.op) | u64(s.cmp) << 8 | u64(s.not0) << 25 | u64(s.n_except) << 26, u64(s.n_except ? s.except[0] : 0), u64(s.n_except > 1 ? s.except[1] : 0)})
            p = (p ^ q) * 0x9fb21c651e98df25ull, p ^= p >> 32;
        return p | 1;
    };
    u64 all = 0;
    std::erase_if(settled, [&](u32 id) {
        if (key_sym[id] >= round) return false;
        const Val v = Val::of_sym(id);
        u64 p = part(part, v, 0);
        all += p * 0x9e3779b97f4a7c15ull;
        return !p;  // nobody can ask for it again
    });
    mix(all);
    steps += long((key_work.size() + n_sym + settled.size()) / 3);
    return h;
}

// Which side a condition takes that is not known. Each side of it gets its turn on some way
bool Exec::fork(const void* place, int poor) {
    const Expr* from = frames.empty() ? nullptr : frames.back().call;
    u64 site = (u64(usize(place)) ^ (u64(usize(from)) * 0x9e3779b97f4a7c15ull)) | 1;
    u64 chain = (u64(usize(place)) ^ (frames.empty() ? 0 : frames.back().chain)) & ~u64{1};
    Array<u8, 2>& h = here[site];
    usize at = turns.size();
    u8 side;
    Edge &e = edges[site], &c = edges[chain];
    if (script && at < script->size()) {
        side = (*script)[at];
    } else {
        if (!states.insert(state_key(place)).second) return cut = true, end_way(), false;
        side = !e.n[0] == !e.n[1] && c.n[0] != c.n[1] ? c.n[1] < c.n[0] : e.n[1] <= e.n[0];
        // The same decision again and again: that is a loop, and it has to come to an end. When it does so by itself, the
        // side that did not lead out of it is taken until then, to get to what comes after it
        bool on = counting && h[0] + h[1] >= 2 && !h[0] != !h[1];
        if (on) side = h[1] > 0;
        else if (h[side] >= 3 && h[!side] < h[side]) side = !side;
        if (poor >= 0) side = !poor;
        if (h[on && poor < 0 ? side : !side] < 4 && fresh_ways.size() + other_ways.size() + more_ways.size() + poor_ways.size() < 2000) {
            const Func* in = nullptr;
            for (usize k = frames.size(); k-- > 0 && !in;)
                if (!frames[k].lib && !frames[k].f->dispatcher && !frames[k].f->dispatch_of()) in = frames[k].f;
            Way w{site, chain, in, turns};
            w.turns.push_back(!side);
            (poor >= 0 ? poor_ways : !e.n[!side] && !e.waiting[!side] ? fresh_ways : !c.n[!side] && !c.waiting[!side] ? other_ways : more_ways).all.push_back(std::move(w));
            ++e.waiting[!side], ++c.waiting[!side];
        } else {
            look_at_all();  // who knows what happens there
        }
    }
#ifdef FTL_CHECK_DUMP
    if (const char* v = std::getenv("VFORK"); v && std::any_of(frames.begin(), frames.end(), [&](const Frame& f) { return interner().name(f.f->name) == v; }))
        std::fprintf(stderr, "fork way %d %s %zu at %s in %s: %d, edge %d %d, chain %llx %d %d, waiting %zu %zu %zu\n", ways, script && at < script->size() ? "again" : "new", at, diag_where(last_at).c_str(), String(interner().name(frames.back().f->name)).c_str(), side, e.n[0], e.n[1], (unsigned long long)chain, c.n[0], c.n[1], fresh_ways.size(), other_ways.size(), more_ways.size());
#endif
    ++e.n[side], ++c.n[side];
    if (e.waiting[side] && script && at + 1 == script->size()) --e.waiting[side], --c.waiting[side];
    ++forks;
    turns.push_back(side);
    if (h[side] < 255) ++h[side];
    return side;
}

// ---- reports --------------------------------------------------------------------------------------------------------

// The place in the user's own code that leads to at
SrcLoc Exec::user_loc(SrcLoc at) const {
    for (usize k = frames.size(); k-- > 0;) {
        // what calls the right function for an object or a pointer has the place of one of these functions
        if (!frames[k].lib && at.line && !frames[k].f->dispatcher && !frames[k].f->dispatch_of()) return at;
        if (frames[k].call) at = frames[k].call->loc;
    }
    return at;
}

// Something was wrong since a certain step, and shows at a place in a function that was called after that: what has to
// change is where the call is
SrcLoc Exec::blame(long since, SrcLoc at, Notes& notes) const {
    at = user_loc(at);
    usize k = frames.size();
    while (k > 1 && frames[k - 1].lib) --k;
    SrcLoc in = at;
    while (k > 1 && frames[k - 1].began > since && frames[k - 1].call && frames[k - 1].call->loc.line) {
        at = frames[k - 1].call->loc;
        --k;
    }
    if (in.line != at.line || in.col != at.col) notes.insert(notes.begin(), {in, "it happens in here"});
    return at;
}

// The pointer in e was a parameter: the caller chose what it points to
SrcLoc Exec::passed_in(const Expr* e, SrcLoc at, Notes& notes) const {
    SrcLoc in = user_loc(at);
    at = in;
    for (usize k = frames.size(); k > 1; --k) {
        const Frame& f = frames[k - 1];
        while (e && e->kind != ExprKind::Var) e = e->kind == ExprKind::Comma ? e->b : e->a;
        if (!e || !f.call || f.lib) break;
        usize n = 0;
        while (n < f.f->params.size() && f.f->params[n] != e->var) ++n;
        if (n >= f.f->params.size() || n >= f.call->cargs().size() || !f.call->loc.line) break;
        at = f.call->loc, e = f.call->cargs()[n];
    }
    if (in.line != at.line || in.col != at.col) notes.insert(notes.begin(), {in, "it happens in here"});
    return at;
}

// Out of functions that do nothing but call another one
SrcLoc Exec::outside(SrcLoc at) const {
    at = user_loc(at);
    for (usize k = frames.size(); k > 1; --k) {
        const Frame& f = frames[k - 1];
        if (f.lib) continue;
        const Stmt* b = f.f->body;
        while (b && ((b->kind == StmtKind::Block && b->clist().size() == 1) || (b->kind == StmtKind::If && !b->else_stmt()))) b = b->kind == StmtKind::If ? b->body : b->clist()[0];
        if (!b || (b->kind != StmtKind::Expr && b->kind != StmtKind::Return) || !b->expr || !f.call || !f.call->loc.line) break;
        at = f.call->loc;
    }
    return at;
}

bool Exec::report(int cwe, SrcLoc at, String text, Notes notes, bool style) {
    if (far_fetched || (lib() && cwe != 415 && cwe != 416 && cwe != 590 && cwe != 761 && cwe != 762)) return false;
    at = user_loc(at);
    if (!at.line) return false;
    // no memory is at stake: it is his own number, and what he gets for it. The same goes for one from a file that may well be the program's own
    style |= (by_user(ground.from) || ground.from & FromSome) && (cwe == 190 || cwe == 191 || cwe == 194 || cwe == 195 || cwe == 680 || cwe == 681 || cwe == 1335);
    const Finding::Sort sort = style ? Finding::Style : refused ? Finding::Nomem : Finding::Bug;
    const u64 key = Finding::key(cwe, at, sort == Finding::Nomem);
    if (sort == Finding::Nomem && told.contains(Finding::key(cwe, at))) return false;
    if (doubtful(ground.origin, ground.tied, at) || strange(ground.origin)) {
#ifdef FTL_CHECK_DUMP
        if (std::getenv("VDROP")) {
            std::fprintf(stderr, "--- dropped on way %d, %s: %s [%d], rests on origin %u, tied %u, made:", ways, diag_where(at).c_str(), text.c_str(), cwe, ground.origin, ground.tied);
            for (const Made& m : made) std::fprintf(stderr, " %u-%u", m.at, m.closed);
            std::fprintf(stderr, " stranger %u came_back %u\n", stranger, came_back);
        }
#endif
        usize k = frames.empty() ? 0 : frames.size() - 1;
        while (k && frames[k].lib) --k;
        if (!frames.empty()) stumbled.push_back(frames[k].f);
        return false;
    }
    if (!told.insert(key).second) return false;
#ifdef FTL_CHECK_DUMP
    if (std::getenv("VYIELD"))
        std::fprintf(stderr, "yield %s %ld %ld %d %d %s\n", entry == start ? "main" : "root", steps - steps0, more0 < 0 ? -1 : steps - more0, cwe, style, String(interner().name(entry->name)).c_str());
    if (std::getenv("VTRACE")) {
        std::fprintf(stderr, "--- way %d, %s: %s [%d], entry %s\n", ways, diag_where(at).c_str(), text.c_str(), cwe, String(interner().name(entry->name)).c_str());
        std::fprintf(stderr, "    rests on origin %u, tied %u; open guesses:", ground.origin, ground.tied);
        for (const Guess& g : guesses) std::fprintf(stderr, " %u%s%s", g.at, g.goes_on ? "+" : "", made_at(g.at).idle ? " idle" : "");
        std::fputs("; made:", stderr);
        for (const Made& m : made) std::fprintf(stderr, " %u-%u", m.at, m.closed);
        std::fputs("\n", stderr);
        for (const Frame& f : frames)
            std::fprintf(stderr, "    in %s, called at %s\n", String(interner().name(f.f->name)).c_str(), f.call ? diag_where(f.call->loc).c_str() : "-");
        for (const Step& t : trail)
            std::fprintf(stderr, "    %s:%u %s, in %s:%u\n", diag_where(t.user).c_str(), t.user.col, t.yes ? "yes" : "no", t.in ? String(interner().name(t.in->name)).c_str() : "-", t.at.line);
    }
#endif
    Finding f;
    f.cwe = cwe, f.sort = sort, f.at = at, f.text = std::move(text), f.notes = std::move(notes);
    return found.push_back(std::move(f)), true;
}

// ---- guesses that can belong together ---------------------------------------------------------------------------------

// Whether something that is so since origin, and that a guess had a say in, may not go together with how this place was
// reached
bool Exec::doubtful(u32 origin, u32 tied, SrcLoc at) {
    if (tied & several) return true;
    // a function that has returned decided it. Who called it may well know that this answer does not happen. That does not
    // count for what it forgot to give back
    if (tied && !ground.leak && std::none_of(frames.begin(), frames.end(), [&, id = made_at(tied).frame](const Frame& f) { return f.id == id; })) return true;
    // a loop that goes on and on because the checker does not see what ends it
    if (tied) {
        const Made& m = made_at(tied);
        // what somebody gave to a function only goes wrong with this answer to what the function asked then
        if (origin && m.at > origin && std::any_of(frames.begin(), frames.end(), [&](const Frame& f) { return f.id == m.frame && f.epoch > origin; })) return true;
        if (m.idle || m.changed || (m.null && m.macro && m.closed)) return true;
        // a function that got the null pointer had a say in it, too: it may well know what to do then
        for (const Made& o : made)
            if (o.heard == tied) return true;
        // what led here is so because of another guess, of before
        for (const Under& u : under)
            if (rather(u.on, tied) & several) return true;
        for (const Made& o : made)
            if (o.site == m.site && o.at != m.at && (o.at > m.at || o.frame == m.frame)) return true;
    }
    // a function that is called from elsewhere, too, does things that make no sense with what this caller gave it: it asks
    // another one first
    if (origin)
        for (const Under& u : under)
            if (u.began > origin && u.on > origin) return true;
    for (const Guess& g : guesses)
        if (const Made& m = made_at(g.at); m.changed && (m.against ? m.against == tied : m.aside)) return true;
    if (guesses.empty()) return false;
    if (tied && guesses.back().at > tied && made_at(tied).closed) return true;
    // or it asks itself, and so does a macro
    if (origin)
        for (usize k = guesses.size(); k-- > 0 && guesses[k].at > origin;)
            if (const Made& m = made_at(guesses[k].at); frames[guesses[k].frame].epoch > origin || (m.macro && m.loc.line == at.line && m.loc.col == at.col)) return true;
    return false;
}

// The guess that a pointer is null, when it is one
u32 Exec::null_since(const Val& v) const {
    if (v.zero()) return v.tied;
    return v.nul && !syms[v.nul].r.hi ? syms[v.nul].tied : 0;
}

// The same for the one that a function was given that has this answer
u32 Exec::heard(const Val& v, int depth) const {
    if (depth > 4) return 0;
    if (v.nul) return syms[v.nul].heard;
    if (!v.sym) return 0;
    const Sym& s = syms[v.sym];
    if (s.heard || s.op == SOp::None) return s.heard;
    u32 x = heard(s.x, depth + 1);
    return x ? x : heard(s.y, depth + 1);
}

// Whether the checker does not know where this value comes from, and so not what else depends on it
bool Exec::lost(const Val& v) const {
    if (v.k == VK::Unk) return true;
    if (v.k == VK::Ptr) return v.nul && syms[v.nul].from & FromKernel;
    if (!v.sym) return false;
    const Sym& s = syms[v.sym];
    if (s.op == SOp::Cmp || s.op == SOp::Not) return lost(s.x) || lost(s.y);
    return !(v.from | s.from) || (v.from | s.from) & FromKernel;
}

// Whether the answer makes sense whatever it is, because the kernel or the program itself has made what is asked about
bool Exec::makes_sense(const Val& v) const {
    const Sym& s = syms[v.nul ? v.nul : v.sym];
    return (v.from | s.from) & FromKernel || (v.sym && (s.op == SOp::Cmp || s.op == SOp::Not) && (makes_sense(s.x) || makes_sense(s.y)));
}

static const char* const enders[] = {"exit", "_exit", "_Exit", "quick_exit", "abort", "longjmp", "siglongjmp", "_longjmp", "pthread_exit", "__assert_fail", "__ftl_assert_fail", "__ftl_exit"};

// Whether an expression ends the program, or throws
bool Exec::ends(const Expr* e, int depth) {
    while (e && (e->kind == ExprKind::Comma || e->kind == ExprKind::Cast)) {
        if (e->kind == ExprKind::Comma && ends(e->a, depth)) return true;
        e = e->kind == ExprKind::Comma ? e->b : e->a;
    }
    if (!e || e->kind != ExprKind::Call || !e->fn) return false;
    const Func* f = e->fn;
    while (f->link) f = f->link;
    if (f == prog.throw_point || f->attrs & FnAttr::NoReturn) return true;
    if (auto it = no_way_back.find(f); it != no_way_back.end()) return it->second;
    bool r = false;
    if (f->runtime) {
        StringView n = interner().name(f->name);
        for (const char* k : enders) r |= n == k;
    } else if (f->body && depth < 4) {
        no_way_back[f] = false;
        r = leaves(f->body, depth + 1) == Nowhere;
    }
    return no_way_back[f] = r;
}

// Whether the last thing in there is a return, and not a break that only leaves a loop
static bool always_returns(const Stmt* s) {
    if (!s || s->kind != StmtKind::Block) return s && s->kind == StmtKind::Return;
    return !s->clist().empty() && always_returns(s->clist().back());
}

// Where a statement leads to: on to the next one, out of the block, the loop or the function, or nowhere, because the
// program ends there or something is thrown
Exec::Leaves Exec::leaves(const Stmt* s, int depth) {
    if (!s) return Stays;
    switch (s->kind) {
        case StmtKind::Return: case StmtKind::Break: case StmtKind::Goto: return Out;
        case StmtKind::Continue: return NextTurn;
        case StmtKind::Expr: return ends(s->expr, depth) ? Nowhere : Stays;
        case StmtKind::Block: {
            bool back = false;
            for (const Stmt* c : s->clist()) {
                if (Leaves k = leaves(c, depth)) return back && k == Nowhere ? Out : k;
                back |= c->kind != StmtKind::Expr && c->kind != StmtKind::Decl;  // it may leave in some other way
            }
            return Stays;
        }
        case StmtKind::DoWhile: {  // do { ... } while (0), as macros have it
            const Leaves k = s->expr && s->expr->kind == ExprKind::Int && !s->expr->ival ? leaves(s->body, depth) : Stays;
            return k == Out && !always_returns(s->body) ? Stays : k;
        }
        case StmtKind::If: {
            Leaves a = leaves(s->body, depth), b = leaves(s->els, depth);
            return !a || !b ? Stays : a == Nowhere ? b : b == Nowhere ? a : min(a, b);
        }
        default: return Stays;
    }
}

// The variable that a place is a part of, or that points to it
static Change changed_by(const Expr* e, int through) {
    while (e) switch (e->kind) {
        case ExprKind::Var: return {e->var, through > 0 ? Change::Behind : Change::Itself};
        case ExprKind::Deref: ++through, e = e->a; break;
        case ExprKind::AddrOf: --through, e = e->a; break;
        case ExprKind::Comma: e = e->b; break;
        case ExprKind::Member: case ExprKind::Cast: case ExprKind::Add: case ExprKind::Sub: e = e->a; break;
        default: return {nullptr, Change::Itself};
    }
    return {nullptr, Change::Itself};
}

static void collect_changes(const Stmt* s, Vec<Change>& out);
static void collect_changes(const Expr* e, Vec<Change>& out) {
    if (!e || out.size() > 200) return;
    auto add = [&](Change c) {
        if (c.var && std::none_of(out.begin(), out.end(), [&](const Change& o) { return o.var == c.var && o.what == c.what; })) out.push_back(c);
    };
    auto lent = [&](const Expr* a) {  // to a function that can change it
        const Change c = changed_by(a, 1);
        add(c);
        if (c.what == Change::Itself && c.var && c.var->ty->is_ptr()) add({c.var, Change::Behind});
    };
    if (e->kind == ExprKind::Assign || e->kind == ExprKind::PreInc || e->kind == ExprKind::PostInc) add(changed_by(e->a, 0));
    if (e->kind == ExprKind::Assign && e->b->ty->is_ptr() && e->a->kind != ExprKind::Var) add({changed_by(e->b, 0).var, Change::Kept});
    if (e->kind == ExprKind::Assign)
        if (const Var* to = changed_by(e->a, 0).var; to && to->is_temp == Var::more_args) {
            const Expr* a = e->b;
            while (a->kind == ExprKind::Cast) a = a->a;
            if (a->ty->is_ptr()) lent(a);
        }
    if (e->kind == ExprKind::Call && e->fn)
        for (usize k = 0; k < e->args().size(); ++k) {
            const Expr* a = e->args()[k];
            const Type* t = k < e->fn->ty->params.size() ? e->fn->ty->params[k] : nullptr;
            const bool result = !k && e->fn->ty->base->is_aggregate();
            if ((a->ty->is_ptr() || a->ty->kind == TypeKind::Ref) && (result || !(t && t->is_ptr() && (Types::pointee_cv(t) & Type::cv_const)))) lent(a);
            while (a->kind == ExprKind::Cast) a = a->a;
            if (a->kind == ExprKind::Var && a->ty->is_integer()) add({a->var, Change::Open});  // a file can be closed there
        }
    collect_changes(e->a, out), collect_changes(e->b, out), collect_changes(e->third(), out);
    for (const Expr* x : e->cargs()) collect_changes(x, out);
    collect_changes(e->body_stmt(), out);
}
static void collect_changes(const Stmt* s, Vec<Change>& out) {
    if (!s || out.size() > 200) return;
    if (s->kind == StmtKind::Decl && s->expr && s->expr->kind == ExprKind::Assign && s->expr->b->ty->is_ptr())  // T* q = &p[n]: then q stands for p
        if (const Var* v = changed_by(s->expr->b, 0).var) out.push_back({v, Change::Kept});
    collect_changes(s->init, out), collect_changes(s->expr, out), collect_changes(s->step_expr(), out), collect_changes(s->body, out), collect_changes(s->else_stmt(), out);
    if (s->kind != StmtKind::Switch)
        for (const Stmt* c : s->clist()) collect_changes(c, out);
}

// A guess had a say in what the object holds
void Exec::tie(u32 id, u32 at) {
    Obj& o = obj(id);
    if (o.scalar) o.v.tied = rather(o.v.tied, at);
    else o.tied = rather(o.tied, at);
}

// The variables that a statement or an expression can change
template <class T> const Vec<Change>& Exec::changes_of(const T* s) {
    auto it = changes_in.find(s);
    if (it == changes_in.end()) {
        Vec<Change> c;
        collect_changes(s, c);
        it = changes_in.emplace(s, std::move(c)).first;
    }
    return it->second;
}
template const Vec<Change>& Exec::changes_of(const Stmt*);
template const Vec<Change>& Exec::changes_of(const Expr*);

// A guess decided whether all these were changed. also: whatever another guess decided before. unseen: also what is behind
// pointers that are not known
void Exec::tie_changes(const Vec<Change>& all, u32 at, bool also, bool unseen) {
    const auto both = [&](u32 was) { return also && was && was != at ? several : rather(was, at); };
    for (Change c : all) {
        const Var* v = c.var;
        while (v->alias) v = v->alias;
        u32 id = 0;
        if (v->global) {
            if (auto g = globals.find(v); g != globals.end()) id = g->second;
            else if (c.what == Change::Itself) unmet[v] = both(unmet[v]);
        } else if (v->in_return_slot) {
            if (Val p = var_addr(v); p.k == VK::Ptr) id = p.obj;
        } else {
            for (usize k = env.size(); k-- > env_base && !id;)
                if (env[k].v == v) id = env[k].obj;
        }
        if (!id) continue;
        const Obj& o = obj(id);
        if (c.what == Change::Open) {
            if (Resource* r = o.scalar ? res_of(o.v) : nullptr) r->tied = both(r->tied);
            continue;
        }
        if (c.what == Change::Behind) {
            if (!o.scalar) continue;
            id = o.v.k == VK::Ptr ? o.v.obj : unseen && o.v.k == VK::Unk && place_of(o.v) ? syms[place_of(o.v)].behind : 0;
            if (!id) continue;
        }
        if (c.what == Change::Kept) {
            const bool relied_on = at & several || made_at(at).macro;  // as on a function that does not say whether it worked
            if (Obj* to = o.scalar && o.v.k == VK::Ptr ? &obj(o.v.obj) : nullptr) to->offered = relied_on ? several : both(to->offered);
            continue;
        }
        Obj& to = obj(id);
        u32& tied = to.scalar ? to.v.tied : to.tied;
        tied = both(tied);
    }
}

// What comes next is reached with either answer of all but the first open guesses. other: what the other answer leads to
void Exec::settle(usize open, const Stmt* other, bool unseen) {
    if (guesses.size() <= open) return;
    if (other) tie_changes(all_changes_of(other), tied(), true, unseen);
    close(open);
}

String Exec::text(const Expr* x) const {
    while (x->kind == ExprKind::Cast || (x->kind == ExprKind::AddrOf && x->a->ty->kind == TypeKind::Array)) x = x->a;
    switch (x->kind) {
        case ExprKind::Var: {
            if (!x->var->name || x->var->is_temp) return "";
            StringView s = interner().name(x->var->name);
            return String(s.substr(0, s.find('.')));
        }
        case ExprKind::Int: return num_text(x->ival);
        case ExprKind::Member: {
            const Expr* base = x->a;
            const Type* st = base->ty;
            if (!st || !st->is_struct() || !st->sd) return "";
            String field;
            for (const Field& f : st->sd->fields)
                if (i64(f.offset) == x->ival && f.ty == x->ty && f.name) field = interner().name(f.name);
            if (field.empty()) return "";
            if (base->kind == ExprKind::Deref) {
                const Expr* pb = base->a;
                while (pb->kind == ExprKind::Cast) pb = pb->a;
                if (pb->kind == ExprKind::Var && pb->var->name == S_this) return field;
                String b = text(base->a);
                return b.empty() ? b : b + "->" + field;
            }
            String b = text(base);
            return b.empty() ? b : b + "." + field;
        }
        case ExprKind::Deref: {
            const Expr* pe = x->a;
            if (pe->kind == ExprKind::Add && pe->a->ty->is_ptr()) {
                const Expr* k = pe->b;
                // a constant index is there in bytes
                const i64 one = i64(x->ty->size), whole = k->kind == ExprKind::Int && one > 0 && k->ival % one == 0 ? k->ival / one : -1;
                while (k->kind == ExprKind::Cast || k->kind == ExprKind::Mul || k->kind == ExprKind::Comma) k = k->kind == ExprKind::Comma ? k->b : k->a;
                String b = text(pe->a), i = whole >= 0 ? num_text(whole) : text(k);
                return b.empty() || i.empty() ? String() : b + "[" + i + "]";
            }
            String b = text(pe);
            bool ref = pe->kind == ExprKind::Var && pe->var->ty->kind == TypeKind::Ref;
            return b.empty() || ref ? b : "*" + b;
        }
        default: return "";
    }
}

// ---- which global variables stay as they are --------------------------------------------------------------------------

// The variable that an expression is a part of, not one that it is reached through
static const Var* part_of(const Expr* e) {
    bool through = false;
    while (e) switch (e->kind) {
        case ExprKind::Var: return through ? nullptr : e->var;
        case ExprKind::Member: e = e->a; break;
        case ExprKind::Deref: through = true, e = e->a; break;
        case ExprKind::Cast: case ExprKind::Add: case ExprKind::Sub: e = e->a; break;
        case ExprKind::AddrOf: through = false, e = e->a; break;
        default: return nullptr;
    }
    return nullptr;
}

// Collects the global variables that are changed, or whose address goes somewhere. place: e only says where something is
static void find_changes(const Expr* e, bool place, Exec::Changed& out);
static void find_changes(const Stmt* s, Exec::Changed& out) {
    if (!s) return;
    find_changes(s->init, out), find_changes(s->expr, false, out), find_changes(s->step_expr(), false, out), find_changes(s->body, out), find_changes(s->else_stmt(), out);
    if (s->kind != StmtKind::Switch)
        for (const Stmt* c : s->clist()) find_changes(c, out);
}
static void find_changes(const Expr* e, bool place, Exec::Changed& out) {
    if (!e) return;
    auto change = [&](const Expr* x, UnorderedSet<const Var*>& how) {
        if (const Var* v = part_of(x); v && v->global) how.insert(v);
    };
    bool a = false, b = false;
    switch (e->kind) {
        case ExprKind::Var:
            if (!place && e->ty->is_aggregate()) change(e, out.lent);
            return;
        case ExprKind::Assign: change(e->a, out.named), a = true, b = e->ty->is_aggregate(); break;
        case ExprKind::PreInc: case ExprKind::PostInc: change(e->a, out.named), a = true; break;
        case ExprKind::Deref: case ExprKind::Member: a = true; break;
        case ExprKind::Cast: case ExprKind::Add: case ExprKind::Sub: a = place; break;
        case ExprKind::AddrOf:
            if (!place) change(e->a, out.lent);
            a = true;
            break;
        default: break;
    }
    find_changes(e->a, a, out), find_changes(e->b, b, out), find_changes(e->third(), false, out);
    for (const Expr* x : e->cargs()) find_changes(x, false, out);
    find_changes(e->body_stmt(), out);
}

// What a statement or an expression calls
template <class T> static void calls_in(const T* s, Vec<const Func*>& out) {
    each_expr(s, [&](const Expr* e) {
        const Func* f = e->kind == ExprKind::Call ? e->fn : nullptr;
        while (f && f->link) f = f->link;
        if (f && f->body && !f->runtime && std::find(out.begin(), out.end(), f) == out.end()) out.push_back(f);
    });
}

const Exec::Own& Exec::itself(const Func* f) {
    if (auto it = own_of.find(f); it != own_of.end()) return it->second;
    Own o;
    Changed c;
    find_changes(f->body, c), calls_in(f->body, o.calls);
    o.changes.assign(c.named.begin(), c.named.end());
    return own_of[f] = std::move(o);
}

// What changes_of says, and the global variables that are changed by the functions that are called there, as far as they are not too many
template <class T> const Vec<Change>& Exec::all_changes_of(const T* s) {
    if (auto it = would_change.find(s); it != would_change.end()) return it->second;
    Vec<Change> all = changes_of(s);
    Vec<const Func*> work;
    calls_in(s, work);
    UnorderedSet<const void*> seen(work.begin(), work.end());
    for (usize k = 0; k < work.size() && k < 64; ++k) {
        for (const Var* v : itself(work[k]).changes)
            if (seen.insert(v).second) all.push_back({v, Change::Itself});
        for (const Func* f : itself(work[k]).calls)
            if (seen.insert(f).second) work.push_back(f);
    }
    return would_change[s] = std::move(all);
}
template const Vec<Change>& Exec::all_changes_of(const Stmt*);
template const Vec<Change>& Exec::all_changes_of(const Expr*);

bool Exec::changes(const Var* v) {
    if (v->is_const || v->cv & Var::obj_const) return false;
    if (!exchange(looked_for_changes, true)) {
        for (const Func* f : prog.funcs)
            if (f->body && !f->runtime) find_changes(f->body, changing);
        for (const Var* g : prog.globals)
            for (const Var::Reloc& r : g->crelocs())
                if (r.target) changing.lent.insert(r.target);
    }
    return changing.named.contains(v) || changing.lent.contains(v);
}

// What f and all that it calls change
const Exec::Changed& Exec::changed_from(const Func* f) {
    auto [it, fresh] = changing_from.try_emplace(f);
    Changed& out = it->second;
    if (!fresh) return out;
    UnorderedSet<const Func*> seen;
    Vec<const Func*> todo;
    auto reach = [&](const Func* g) {
        while (g && g->link) g = g->link;
        if (!g || g->dispatcher || (g->runtime ? !g->c_runtime : !g->body)) out.unknown = true;
        else if (!g->runtime && seen.insert(g).second) todo.push_back(g);
    };
    for (reach(f); !todo.empty() && !out.unknown;) {
        const Func* g = take_back(todo);
        find_changes(g->body, out);
        each_expr(g->body, [&](const Expr* e) {
            if (e->kind != ExprKind::Call) return;
            reach(e->fn);
            for (const Expr* a : e->cargs())
                if (a->ty->is_ptr() && a->ty->base->kind == TypeKind::Func) out.unknown = true;
        });
    }
    return out;
}

// Whether the other threads that were at work can have changed it
bool Exec::others_change(const Var* v) {
    if (others == None || !(changes(v) || others_see(v))) return false;
    return others == All || others_see(v) || changing.lent.contains(v) || any_of(started, [&](const Func* f) {
        return changed_from(f).unknown || changed_from(f).named.contains(v);
    });
}

// Whether a function in another file can change it
bool Exec::others_see(const Var* v) const { return one_file && (v->external || v->undefined) && !v->is_const && !(v->cv & Var::obj_const); }

// ---- what is never given back ---------------------------------------------------------------------------------------

void Exec::mark(const Val& v, Vec<u32>& seen, u32 who) const {
    if (v.k == VK::Ptr) mark(v.obj, seen, who);
    else if (u32 r = res_in(v); r && r < res.size() && !res_seen[r]) res_seen[r] = who;
}

void Exec::mark(u32 id, Vec<u32>& seen, u32 who) const {
    if (id >= seen.size() || seen[id]) return;
    seen[id] = who;
    const Obj& o = obj(id);
    if (o.scalar) return mark(o.v, seen, who);
    each_side(o, [&](const Val& v, usize) { mark(v, seen, who); });
}

// The program is done
void Exec::at_end() {
    for (const Pending& p : pending) report(391, p.at, p.text);
    pending.clear();
    for (const Logon& l : logons) hint(223, l.at, "nothing is written down about who logs in here: when somebody tries out one name after the other, nobody will know");
    logons.clear();
    for (const Cipher& c : ciphers)
        if (c.key && c.made && syms[c.made].r.lo > 0) keys_idle.push_back(c.at);
}

void Exec::never_back(u32 id) {
    const Obj& o = obj(id);
    On on(*this, o.origin, rather(o.tied, o.offered), true);
    Notes notes;
    bool file = o.kind == OK::Stream;
    if (o.got.line) notes.push_back({o.made, file ? "it is opened here" : "it is allocated here"});
    if (file) report(775, o.got.line ? o.got : o.made, String("the file that '") + res[o.res].how + "' opens here is never closed", std::move(notes));
    else report(401, o.got.line ? o.got : o.made, "this memory is never given back: the last pointer to it is lost", std::move(notes), o.how == How::Malloc && never_frees());
}

// A program that calls malloc all over the place and nowhere speaks of free leaves that to its end, on purpose
bool Exec::never_frees() {
    if (frees < 0) {
        int takes = 0;
        frees = one_file;
        for (const Func* f : prog.funcs)
            if (!f->runtime) each_expr(f->body, [&](const Expr* e) {
                const Func* g = e->kind == ExprKind::Call || e->kind == ExprKind::FuncRef ? e->fn : nullptr;
                while (g && g->link) g = g->link;
                if (!g || !g->runtime) return;
                const StringView n = interner().name(g->name);
                for (StringView k : {"malloc", "calloc", "realloc", "strdup", "strndup"}) takes += n == k;
                frees |= n == "free";
            });
        frees |= takes < 6;
    }
    return !frees;
}

// Whether a function can store its argument with the number k where it stays, or what that leads to, or give it to one that can
bool Exec::keeps(const Func* f, usize k) {
    while (f->link) f = f->link;
    if (f->runtime) return native(f).carries;
    if (!f->body || k >= f->params.size()) return true;
    if (const auto [it, first] = kept_params.emplace(f->params[k], false); !first) return it->second;
    UnorderedSet<const Var*> names{f->params[k]};  // the variables that it goes to, too
    auto it_is = [&](const Expr* e) {
        while (e && (e->kind == ExprKind::Cast || e->kind == ExprKind::Member || e->kind == ExprKind::Deref || e->kind == ExprKind::AddrOf || e->kind == ExprKind::Comma)) e = e->kind == ExprKind::Comma ? e->b : e->a;
        return e && e->kind == ExprKind::Var && names.contains(e->var);
    };
    bool r = false;
    for (usize before = 0; before != names.size() && !r;) {
        before = names.size();
        each_expr(f->body, [&](const Expr* e) {
            if (e->kind == ExprKind::Assign && (e->b->ty->is_ptr() || e->b->ty->is_aggregate()) && it_is(e->b)) {
                if (e->a->kind == ExprKind::Var && !e->a->var->global) names.insert(e->a->var);
                else r = true;
            }
            if (e->kind == ExprKind::Call)
                for (usize n = 0; n < e->cargs().size() && !r; ++n) r = it_is(e->cargs()[n]) && (e->cargs()[n]->ty->is_ptr() || e->cargs()[n]->ty->is_aggregate()) && (!e->fn || keeps(e->fn, n));
        });
    }
    return kept_params[f->params[k]] = r;
}

// All memory that v leads to
void Exec::offered(const Val& v) {
    Vec<u32> work;
    auto next = [&](const Val& p) { if (p.k == VK::Ptr && work.size() < 64 && std::find(work.begin(), work.end(), p.obj) == work.end()) work.push_back(p.obj); };
    next(v);
    for (usize k = 0; k < work.size(); ++k) {
        Obj& o = obj(work[k]);
        if (o.kind == OK::Heap || o.kind == OK::Stream) o.offered = several;
        if (o.scalar) next(o.v);
        for (const Side& s : o.side) next(s.v);
    }
}

// Whether a function that returns a pointer says in one place that it returns a null pointer
static bool returns_null(const Stmt* s) {
    if (!s) return false;
    if (s->kind == StmtKind::Return) {
        const Expr* e = s->expr;
        while (e && e->kind == ExprKind::Cast) e = e->a;
        return e && e->kind == ExprKind::Int && !e->ival;
    }
    if (returns_null(s->body) || returns_null(s->else_stmt())) return true;
    for (const Stmt* c : s->clist())
        if (returns_null(c)) return true;
    return false;
}
bool Exec::gives_null(const Func* f) {
    auto it = null_too.find(f);
    return it != null_too.end() ? it->second : null_too[f] = returns_null(f->body);
}

// Whether a function is there to hand out memory: it returns a void*, and asks malloc or another one like it for it
bool Exec::hands_out(const Func* f) {
    const Type* t = f->ty->base;
    if (!f->body || !t->is_ptr() || t->base->kind != TypeKind::Void) return false;
    if (auto it = gives_memory.find(f); it != gives_memory.end()) return it->second;
    gives_memory[f] = false;
    bool r = false;
    each_expr(f->body, [&](const Expr* e) {
        const Func* g = e->kind == ExprKind::Call && !r ? e->fn : nullptr;
        while (g && g->link) g = g->link;
        if (g && g->runtime)
            for (StringView n : {"malloc", "calloc", "realloc", "aligned_alloc", "memalign", "mmap", "__ftl_alloc_raw"}) r |= interner().name(g->name) == n;
        else if (g) r = hands_out(g);
    });
    return gives_memory[f] = r;
}

// A function returns r, or throws. Of the memory that was allocated in it, nobody can give back what only its own variables
// point to. That is told here, because the program may not get to its end. When it throws because there is no memory left,
// nobody cares
void Exec::lost_here(const Val& r) {
    auto refused = [&](u32 id) { return obj(id).nul && syms[obj(id).nul].r.hi == 0; };
    if (halt == Halt::Thrown && std::any_of(heaps.begin(), heaps.end(), refused)) return;
    // a function that was called from here threw because of something the checker had to guess: that may never happen
    if (halt == Halt::Thrown && threw > frames.size()) return;
    for (usize k = heaps.size(); k-- > 0 && heaps[k] >= frames.back().obj0;) {
        Obj& o = obj(heaps[k]);
        if (o.freed || o.shared || o.stored || o.lost || (r.k == VK::Ptr && r.obj == heaps[k]) || refused(heaps[k])) continue;
        o.lost = true;
        never_back(heaps[k]);
    }
}

void Exec::leaks() {
    for (const TempFile& f : temps)
        if (!exhausted && !f.removed && (entry == start || (obj(f.obj).kind == OK::Local && !obj(f.obj).loose && !obj(f.obj).copied)) && !(f.fd && syms[f.fd].r.hi < 0) && !(f.nul && syms[f.nul].r.hi == 0) && !obj(f.obj).shared && guesses.empty())
            report(459, f.made, String("the temporary file that '") + f.how + "' makes here is never removed");
    bool any = heap_live > 0;
    for (usize k = 1; k < res.size(); ++k) any |= res[k].state == Resource::Open && !res[k].escaped;
    if (!any || exhausted) return;
    Vec<u32> seen(nobj, 0);
    res_seen.assign(res.size(), 0);
    // the user's variables that are there until the end come last
    auto lasts = [](const Var* v) {
        const Type* t = v->ty->elem();
        return v->loc.line && !v->is_temp && (!t->is_struct() || !t->sd || !t->sd->dtor);
    };
    constexpr u32 anyone = 1;
    if (result) mark(result, seen, anyone);
    for (const auto& g : globals)
        if (!lasts(g.first)) mark(g.second, seen, anyone);
    // the variables of main are there until the end, those of another function are gone with it
    for (usize k = 0; k < (entry == start ? env.size() : frames[0].env_base); ++k) mark(env[k].obj, seen, anyone);
    for (usize k = 0; k < order.size(); ++k)
        if (lasts(order[k].first)) mark(order[k].second, seen, u32(k) + 2);
    auto remains = [&](u32 who, SrcLoc made, const char* how) {
        if (who < 2 || std::any_of(kept.begin(), kept.end(), [&](const Kept& p) { return place(p.made) == place(made); })) return;
        kept.push_back({made, order[who - 2].first, how});
    };
    Vec<u32> gone;
    for (u32 k = 1; k < nobj; ++k) {
        const Obj& o = obj(k);
        if (o.shared || o.lost || (o.nul && syms[o.nul].r.hi == 0)) continue;
        const bool open = o.kind == OK::Stream && o.res && res[o.res].state == Resource::Open && !res[o.res].escaped;
        if ((o.kind != OK::Heap || o.freed) && !open) continue;
        if (seen[k]) remains(seen[k], o.made, open ? res[o.res].how : nullptr);
        else gone.push_back(k);
    }
    // what is only lost with something else is not told as well
    Vec<u32> inner(nobj, 0), told_with(nobj, 0);
    for (u32 k : gone) each_side(obj(k), [&](const Val& v, usize) { if (v.k == VK::Ptr && v.obj != k) inner[v.obj] = 1; });
    for (u32 rings : {0, 1})  // where one leads to the other and back, the first is as good as any
        for (u32 k : gone)
            if (inner[k] == rings && !told_with[k]) mark(k, told_with, anyone), never_back(k);
    // fork takes the locks of the library, and gives them back in a way of its own
    for (const LockAt& l : locks)
        if (lib_own(Val::ptr(l.obj))) res[l.res].escaped = true;
    for (usize k = 1; k < res.size(); ++k) {
        const Resource& r = res[k];
        if (r.state != Resource::Open || r.escaped) continue;
        On on(*this, r.origin, r.tied, true);
        // up to 2 it is the standard input, output or error, which stays open
        if ((r.kind == Resource::Fd && !(r.fd && syms[r.fd].r.hi <= 2)) || (r.kind == Resource::Handle && syms[r.fd].r.hi > r.none)) {
            if (!res_seen[k]) report(775, r.made, String("what '") + r.how + "' opens here is never closed");
            else remains(res_seen[k], r.made, r.how);
        }
        if (r.kind == Resource::Lock && entry == start) report(667, r.made, "this lock is never released: whoever waits for it waits forever");
        if (r.kind == Resource::Lock && entry != start) still_locked.push_back(r.made);
    }
}

}
