// Objects, bytes, strings, and what may be done with a pointer. See exec.h

#include "check/exec.h"

namespace Ftl::Check {

u32 Exec::new_obj(OK kind, i64 size, SrcLoc made, bool scalar) {
    u32 id = nobj;
    if (scalar && !spare.empty()) id = spare.back(), spare.pop_back();
    else ++nobj;
    if (id >= pool.size()) pool.push_back(std::make_unique<Obj>());
    Obj& o = *pool[id];
    o.reset();
    o.kind = kind, o.size = size, o.made = made, o.self = id;
    o.frame = frames.empty() ? 0 : frames.back().id;
    o.began = o.since = steps;
    o.origin = kind == OK::Global || kind == OK::Text ? 1 : epoch;
    return id;
}

void Exec::gone(u32 id, SrcLoc at) {
    Obj& o = obj(id);
    if (o.ended) return;
    if (o.fill_from & FromSecret && halt == Halt::No) left_behind(id, 226, {}, "when the function is left");
    o.ended = true, o.gone = at, o.since = steps, o.gone_origin = epoch, o.gone_tied = tied();
    if (o.scalar && !o.pointed && !threads) spare.push_back(id);
}

u32 Exec::text_obj(i64 index, i64 size) {
    if (auto it = texts.find(index); it != texts.end()) return it->second;
    const String& s = (*prog.strings)[usize(index)];
    size = max<i64>(size, i64(s.size()) + 1);
    u32 id = new_obj(OK::Text, size, {});
    Obj& o = obj(id);
    o.ro = true, o.fill = BKnown;
    o.b.assign(s.begin(), s.end());
    o.s.assign(s.size(), BKnown);
    return texts[index] = id;
}

u32 Exec::global_obj(const Var* v) {
    if (auto it = globals.find(v); it != globals.end()) return it->second;
    const u32 id = new_global(v);
    if (auto it = unmet.find(v); it != unmet.end()) tie(id, it->second);
    return id;
}

u32 Exec::new_global(const Var* v) {
    // the values for an array at the end of a struct make it longer than its type
    u32 id = new_obj(OK::Global, max(i64(v->ty->size), i64(v->cdata().size())), v->loc);
    globals[v] = id;
    order.insert(std::lower_bound(order.begin(), order.end(), v, [](const auto& a, const Var* b) { return usize(a.first) < usize(b); }), {v, id});
    if (v->ty->is_ptr() && interner().name(v->name) == "environ") {
        u32 texts = new_obj(OK::Other, -1, v->loc);
        obj(texts).opaque = obj(texts).texts = true;
        Obj& o = obj(id);
        return o.ty = v->ty, o.var = v, o.scalar = true, o.v = Val::ptr(texts), id;
    }
    if (v->ty->is_ptr() && interner().name(v->name).starts_with("program_invocation_")) {  // set before main
        u32 text = new_obj(OK::Other, -1, v->loc);
        obj(text).opaque = true, obj(text).fill_from = FromInput | FromArgs;
        Obj& o = obj(id);
        return o.ty = v->ty, o.var = v, o.scalar = true, o.v = Val::ptr(text), o.v.from = FromInput | FromArgs, id;
    }
    // in a function that main never came to, anything can have changed it before, and other threads can do so at any time
    const bool changed = v->undefined || (entry != start ? changes(v) || others_see(v) : v->loc.line && others_change(v));
    // when that needs a pointer to a table that is written in the program, most likely nobody has done so
    const bool hardly = changed && entry != start && !v->undefined && !others_see(v) && !changing.named.contains(v) && !v->ty->is_scalar() && !v->cdata().empty();
    if (changed && !hardly) {
        Obj& o = obj(id);
        o.ty = v->ty, o.var = v, o.named = true, o.frame = 0;
        o.scalar = v->ty->is_scalar(), o.opaque = !o.scalar;
        if (v->undefined && !v->ty->size) o.size = -1;  // extern int table[];
        return id;
    }
    first_values(id, v);
    for (int k = 0; k < 2 && hardly; ++k) {
        Vec<u32> it{id};
        obj(id).loose = true, obj(id).listed |= u8(1 << k), forget(it, k == 1, 0, nullptr);
    }
    return id;
}

void Exec::first_values(u32 id, const Var* v) {
    {
        Obj& o = obj(id);
        o.ty = v->ty, o.var = v, o.named = true, o.frame = 0;
        o.ro = v->is_const && v->ty->elem()->is_scalar();
        o.fill = BKnown;
        const Vec<u8>& d = v->cdata();
        const u32 since = changes(v);  // what the program changes is only so since it has started
        if (v->const_init && v->ty->is_integer() && d.empty()) {
            o.scalar = true, o.v = Val::num(wrap_to(v->const_value, v->ty)), o.v.origin = since;
            return;
        }
        usize n = min<usize>(d.size(), usize(most_bytes));
        while (n && !d[n - 1]) --n;
        o.b.assign(d.begin(), d.begin() + isize(n));
        o.s.assign(n, BKnown);
        if (n == 0 && v->crelocs().empty() && v->ty->is_scalar()) {
            o.scalar = true;
            o.v = v->ty->is_float() ? Val::flt(0) : Val::num(0), o.v.origin = since;
            if (interner().name(v->name) == "__ftl_threaded") o.v = Val::num(1);  // or locks would be left out while there is one thread
        }
        if (v->ty->is_scalar() && !v->is_const && !(v->cv & Var::obj_const) && !is_volatile(v) && v->loc.line && entry == start && entry) {
            u32 d = new_def(v, Def::Initial, v, v->loc, {});
            if (o.scalar) o.v.def = d;
            else if (d) o.held.push_back({0, u32(o.size), d});
        }
        if (o.scalar) return;
    }
    for (const Var::Reloc& r : v->crelocs()) {
        if (r.offset >= most_bytes) break;
        Val p;
        if (r.target) p = Val::ptr(global_obj(r.target), r.addend);
        else if (r.string_index >= 0) p = Val::ptr(text_obj(r.string_index, 0), r.addend);
        Obj& o = obj(id);
        if (grow(o, r.offset + 8)) put_side(o, r.offset, 8, p);
    }
    put_records(id);
}

void Exec::declare(const Var* v, u32 id) {
    const_cast<Var*>(v)->ce_slot = u32(env.size());
    env.push_back({v, id});
}

u32 Exec::local_obj(const Var* v) {
    if (usize h = v->ce_slot; h >= env_base && h < env.size() && env[h].v == v) return env[h].obj;
    for (usize k = env.size(); k-- > env_base;)
        if (env[k].v == v) return const_cast<Var*>(v)->ce_slot = u32(k), env[k].obj;
    bool scalar = v->ty->is_scalar() || v->ty->kind == TypeKind::Ref;
    u32 id = new_obj(OK::Local, v->ty->kind == TypeKind::Ref ? target_ptr_size : v->ty->size, v->loc, scalar);
    Obj& o = obj(id);
    o.ty = v->ty, o.var = v, o.named = !v->is_temp && v->name;
    o.scalar = scalar;
    if (o.scalar) o.v = Val::undef();
    else if (v->ty->needs_zero_init()) o.fill = BKnown;
    declare(v, id);
    return id;
}

Val Exec::var_addr(const Var* v) {
    if (v->global) return Val::ptr(global_obj(v));
    const Var* a = v;
    while (a->alias) a = a->alias;
    if (a->in_return_slot) {
        const Func* f = frames.empty() ? nullptr : frames.back().f;
        if (!f || f->params.empty()) return Val::unk();
        const Obj& o = obj(local_obj(f->params[0]));
        return o.scalar ? o.v : Val::unk();
    }
    if (a != v) return var_addr(a);
    if (v->at_ptr) {
        Val p = var_addr(v->at_ptr);
        return load(p, v->at_ptr->ty, nullptr);
    }
    return Val::ptr(local_obj(v));
}

Val Exec::heap(const Val& size, How how, const Expr* at, bool zero, bool may_fail) {
    SrcLoc loc = user_loc(at->loc);
    i64 n = -1;
    if (size.cint() && size.i >= 0) n = size.i;
    u32 id = new_obj(OK::Heap, n, loc);
    Obj& o = obj(id);
    o.how = how;
    o.fill = zero ? BKnown : BUndef;
    if (n < 0) o.vsize = size, o.opaque = size.k != VK::Int;
    o.sized = rests_deep(size);
    if (size.sym) may_fail ? limit(size, Types::ulong_type, 0, INT64_MAX) : had_memory(size);  // nobody ever gets more
    if (lib()) o.shared = true;
    ++heap_live, heaps.push_back(id);
    o.tied = tied();
    Val p = Val::ptr(id);
    p.origin = epoch, p.tied = o.tied;
    if (may_fail && !size.zero()) {
        p.nul = new_sym({0, 1}, Types::int_type, 0, true, loc);
        syms[p.nul].isnull = syms[p.nul].nomem = true, syms[p.nul].x = size;
        obj(id).nul = p.nul;
    }
    return p;
}

bool Exec::grow(Obj& o, i64 to) {
    if (o.scalar) spill(o);
    if (to <= i64(o.b.size())) return true;
    if (to > most_bytes || (o.size >= 0 && to > o.size) || to < 0) return false;
    i64 n = max<i64>(to, min<i64>(o.size < 0 ? to + 64 : o.size, 256));
    o.b.resize(usize(n), 0);
    o.s.resize(usize(n), o.fill);
    return true;
}

void Exec::spill(Obj& o) {
    if (!o.scalar) return;
    Val v = o.v;
    o.scalar = false;
    o.b.clear(), o.s.clear(), o.side.clear();
    o.b.resize(usize(o.size), 0);
    o.s.resize(usize(o.size), BUndef);
    const Type* t = o.ty && o.ty->is_scalar() ? o.ty : Types::ulong_type;
    if (v.def) o.held.push_back({0, u32(o.size), v.def}), v.def = 0;
    if (v.cint()) {
        std::memcpy(o.b.data(), &v.i, usize(min<i64>(8, o.size)));
        std::fill(o.s.begin(), o.s.end(), BKnown);
    } else if (v.cflt() && (o.size == 8 || o.size == 4)) {
        f32 f = f32(v.f);
        std::memcpy(o.b.data(), o.size == 8 && t->kind != TypeKind::Float ? static_cast<const void*>(&v.f) : &f, usize(o.size));
        std::fill(o.s.begin(), o.s.end(), BKnown);
    } else if (v.k != VK::Undef) {
        put_side(o, 0, u8(min<i64>(o.size, 16)), v);
    }
}

void Exec::put_side(Obj& o, i64 at, u8 n, const Val& v) {
    if (v.k == VK::Unk && !v.from && !v.nul && !v.res && !v.moot) return set_state(o, at, n, BUnk);
    if (v.k == VK::Undef) return set_state(o, at, n, BUndef);
    usize k = o.side.size();
    if ((n == 1 && k > 255) || (n < 4 && k > 65535) || k > 1000000)
        return set_state(o, at, n, v.from & FromInput ? BInput : BUnk);
    o.side.push_back({v, n});
    o.side.back().v.def = 0;
    u32 id = u32(k);
    std::memcpy(o.b.data() + at, &id, min<usize>(n, 4));
    o.s[usize(at)] = BSide;
    for (u8 i = 1; i < n; ++i) o.s[usize(at + i)] = BSideOn;
}

// Bytes at the edges of what is written over no longer belong to a value
static void cut_sides(Obj& o, i64 at, i64 n) {
    i64 k = at;
    if (k < i64(o.s.size()) && o.s[usize(k)] == BSideOn) {
        while (k > 0 && o.s[usize(k)] == BSideOn) --k;
        for (; k < at; ++k) o.s[usize(k)] = BUnk;
    }
    for (k = at + n; k < i64(o.s.size()) && o.s[usize(k)] == BSideOn; ++k) o.s[usize(k)] = BUnk;
}

// ---- who looks at a value that was stored ---------------------------------------------------------------------------

u32 Exec::new_def(const void* site, Def::Kind kind, const Var* v, SrcLoc at, String name) {
    if (auto it = def_of.find(site); it != def_of.end()) return it->second;
    if (facts.defs.empty()) facts.defs.emplace_back();
    Def d;
    d.kind = kind, d.f = frames.empty() ? nullptr : frames.back().f, d.var = v, d.at = at, d.name = std::move(name);
    facts.defs.push_back(std::move(d));
    ++open;
    return def_of[site] = u32(facts.defs.size() - 1);
}

void Exec::over(u32 def) {
    if (!def || !open) return;
    Def& d = facts.defs[def];
    if (!d.over) d.over = true, d.over_at = store_at;
}

// Something that the checker does not follow gets p, and may look at whatever p leads to: four pointers deep, the nearest
// first, and at every object once, however many pointers lead there
void Exec::look_through(const Val& p) {
    if (!open) return;
    ++look_round, look_seen.resize(max<usize>(look_seen.size(), nobj)), look_work.clear();
    auto next = [&](const Val& v) {
        used(v);
        if (v.k == VK::Ptr && exchange(look_seen[v.obj], look_round) != look_round) look_work.push_back(v.obj);
    };
    next(p);
    for (usize k = 0, end = 0, deep = 0; k < look_work.size(); ++k) {
        if (k == end && (end = look_work.size(), ++deep > 4)) break;
        const Obj& o = obj(look_work[k]);
        if (o.scalar) next(o.v);
        for (const Held& h : o.held) used(h.def);
        for (const Side& s : o.side)
            if (s.v.k == VK::Ptr) next(s.v);
    }
}

void Exec::look_at_all(bool only_shared) {
    if (!open) return;
    for (u32 k = 1; k < nobj; ++k) {
        const Obj& o = obj(k);
        if (only_shared && (o.kind == OK::Local || o.kind == OK::Stack || o.freed)) continue;
        if (o.scalar) used(o.v);
        for (const Held& h : o.held) used(h.def);
    }
}

// Bytes at..at+n get other contents
static void drop_held(Exec& x, Obj& o, i64 at, i64 n, bool seen = false) {
    usize k = 0;
    for (const Held& h : o.held) {
        if (h.at >= at + n || at >= h.at + i64(h.n)) o.held[k++] = h;
        else if (seen || h.at < at || h.at + i64(h.n) > at + n) x.used(h.def);
        else x.over(h.def);
    }
    o.held.resize(k);
}

void Exec::set_state(Obj& o, i64 at, i64 n, u8 st, u8 byte) {
    if (!o.held.empty()) drop_held(*this, o, at, n);
    if (at >= 0 && at < i64(o.was.size())) std::fill_n(o.was.begin() + at, min<i64>(max<i64>(n, 0), i64(o.was.size()) - at), BUnk);
    // up to the end of something large: that is what the rest is filled with
    if (i64 end = o.size < 0 ? most_bytes : o.size; at >= 0 && n > 1024 && at + n >= end && (st != BKnown || !byte) && grow(o, at)) {
        if (i64 left = i64(o.b.size()) - at; left > 0) cut_sides(o, at, left), o.b.resize(usize(at)), o.s.resize(usize(at));
        o.fill = st, o.beyond &= at > 0;
        return;
    }
    if (at + n > most_bytes) {
        if (o.beyond = true, at >= most_bytes) return;
        n = most_bytes - at;
    }
    if (n <= 0 || !grow(o, min(at + n, o.size < 0 ? at + n : o.size))) {
        if (at == 0) o.b.clear(), o.s.clear(), o.fill = st;
        return;
    }
    n = min<i64>(n, i64(o.b.size()) - at);
    if (at < 0 || n <= 0) return;
    cut_sides(o, at, n);
    std::memset(o.b.data() + at, byte, usize(n));
    std::memset(o.s.data() + at, st, usize(n));
}

// The bytes in there that are a or b are c from now on
void Exec::turn(Obj& o, i64 at, i64 n, u8 a, u8 b, u8 c) {
    i64 all = i64(o.s.size());
    for (i64 k = max<i64>(at, 0); k < min(at + n, all); ++k)
        if (o.s[usize(k)] == a || o.s[usize(k)] == b) o.s[usize(k)] = c;
    if (at + n > all && (o.fill == a || o.fill == b)) o.fill = c;
}

Val Exec::read(u32 id, i64 at, const Type* t, const Expr* e) {
    if (open && entry != start && obj(id).kind == OK::Global && obj(id).var) facts.apart.insert(obj(id).var);
    if (handling) handler_uses(Val::ptr(id, at), Val::num(t->kind == TypeKind::Ref ? target_ptr_size : i64(t->size)));
    Val v = read_bits(id, at, t, e);
    const Obj& o = obj(id);
    if (o.held.empty()) return v;
    i64 n = t->kind == TypeKind::Ref ? target_ptr_size : i64(t->size);
    v.def = 0;
    for (const Held& h : o.held)
        if (h.at == at && h.n == n) v.def = h.def;
        else if (h.at < at + n && at < h.at + i64(h.n)) used(h.def);
    return v;
}

// A number whose bytes have different origins: what is known about its upper bytes says how large it is. The last byte of
// a short string is its length, and tells that the bytes before it are no capacity
Val Exec::pieces(const Obj& o, i64 at, const Type* t, Src from, SrcLoc loc) {
    i64 n = i64(t->size);
    if (!t->is_integer() || t->kind == TypeKind::Bool || n < 2 || n > 8) return Val::unk(from);
    i128 lo = 0, hi = 0;
    for (i64 k = n - 1; k >= 0; --k) {
        i128 a = 0, b = 255;
        i64 q = at + k;
        if (o.s[usize(q)] == BKnown) {
            a = b = o.b[usize(q)];
        } else if (o.s[usize(q)] == BSide) {
            u32 i = o.b[usize(q)];  // of a single byte, when it is one
            if ((q + 1 >= i64(o.s.size()) || o.s[usize(q + 1)] != BSideOn) && i < o.side.size() && o.side[i].n == 1 && o.side[i].v.k == VK::Int) {
                Rng r = range(o.side[i].v, Types::long_type);
                if (r.hi < 0) r.lo += 256, r.hi += 256;
                if (r.lo >= 0 && r.hi <= 255) a = r.lo, b = r.hi;
            }
        }
        lo += a << 8 * k, hi += b << 8 * k;
        if (k == n - 1 && a == 0 && b == 255) return Val::unk(from);
    }
    if (!is_uns(t)) {
        i128 half = i128{1} << (8 * n - 1);
        if (lo >= half) lo -= 2 * half, hi -= 2 * half;
        else if (hi >= half) return Val::unk(from);
    }
    return fresh(t, from, false, loc, lo, hi);
}

// The bits of a number, read as one of the other sort: the same bits always give the same
Val Exec::other_view(const Val& v, const Type* t, const Expr* e) {
    const SrcLoc loc = e ? e->loc : SrcLoc{};
    if (!v.sym || (v.k != VK::Int && v.k != VK::Flt) || !(t->is_integer() || t->is_float())) return Val::unk(v.from);
    const Type* bits = t->size == 8 ? Types::ulong_type : Types::uint_type;
    if (v.k == VK::Int) {
        if (const Sym& s = syms[v.sym]; s.op == SOp::FBits && v.mul == 1 && !v.i) return s.x;
        constexpr f64 inf = std::numeric_limits<f64>::infinity();
        return derived_fp(SOp::FromBits, t, -inf, inf, false, v, bits, Val(), loc);
    }
    if (const Sym& s = syms[v.sym]; s.op == SOp::FromBits && s.x.k == VK::Int) return convert(s.x, bits, t, e);
    return derived(SOp::FBits, t, type_range(t), false, v, t->size == 8 ? Types::double_type : Types::float_type, Val(), loc);
}

Val Exec::read_bits(u32 id, i64 at, const Type* t, const Expr* e) {
    Obj& o = obj(id);
    i64 n = t->kind == TypeKind::Ref ? target_ptr_size : i64(t->size);
    auto undef = [&] {
        o.pointed = true;
        undefs.push_back({e, id, false, nullptr, at, n});
        return Val::undef(u32(undefs.size() - 1));
    };
    // how much was written can be a guess, or one of a function that came to it by another way and has returned
    auto left_out = [&] {
        Val v = undef();
        v.tied = rather(v.tied, o.partly), v.origin = o.blank ? o.blank : o.origin;
        if (o.stored && std::any_of(made.rbegin(), made.rend(), [&](const Made& m) { return m.at > o.origin && std::none_of(frames.begin(), frames.end(), [&](const Frame& f) { return f.id == m.frame; }); })) v.tied = several;
        return v;
    };
    if (o.scalar && at == 0 && n == o.size) {
        Val v = o.v;
        if (v.k == VK::Undef) {
            if (v.why) return v;
            o.v = undef(), o.v.tied = v.tied, o.v.origin = o.origin;
            return o.v;
        }
        if (v.k == VK::Unk || !o.ty || o.ty->is_float() == t->is_float()) {
            // the same bits, read with or without a sign
            if (v.k == VK::Int && o.ty && t->is_integer() && o.ty->is_integer() && is_uns(t) != is_uns(o.ty)) return linear(v, 1, 0, t, e ? e->loc : SrcLoc{});
            return v;
        }
        if (v.cflt() && t->is_integer()) {
            i64 r = 0;
            f32 f = f32(v.f);
            if (n == 8) std::memcpy(&r, &v.f, 8);
            else std::memcpy(&r, &f, 4);
            return Val::num(wrap_to(r, t));
        }
        if (v.k == VK::Flt && t->is_integer()) return other_view(v, t, e);
        if (v.k == VK::Int && v.sym && t->is_float() && syms[v.sym].op == SOp::FAbsBits) {
            Val x = syms[v.sym].x;
            const Sym& s = syms[x.sym];
            f64 lo = s.flo > 0 ? s.flo : s.fhi < 0 ? -s.fhi : 0, hi = max(std::fabs(s.flo), std::fabs(s.fhi));
            return derived_fp(SOp::FAbs, t, lo, hi, s.wide, x, t, Val(), e ? e->loc : SrcLoc{});
        }
        if (!v.cint()) return other_view(v, t, e);
    }
    if (o.texts && t->is_ptr()) {
        // each of them is always the same one
        for (const Side& s : o.side)
            if (s.v.i == at) {
                Val p = s.v;
                p.i = 0;
                if (const Sym* n = p.nul ? &syms[p.nul] : nullptr; n && n->count && !syms[n->count].r.has(n->nth)) narrow(p.nul, n->nth < syms[n->count].r.lo, n->nth < syms[n->count].r.lo);
                return p;
            }
        Expr here;
        here.loc = e ? e->loc : SrcLoc{};
        Val p = outside_text(&here, false, Src(FromInput | FromArgs)), k = p;
        // the one behind the last one is null
        if (at && !(o.count && at / target_ptr_size < syms[o.count].r.lo))
            p.nul = new_sym({0, 1}, Types::int_type, FromArgs, false, here.loc), syms[p.nul].isnull = true, k.nul = p.nul, syms[p.nul].count = o.count, syms[p.nul].nth = at / target_ptr_size;
        k.i = at;
        obj(id).side.push_back({k, 0});
        return p;
    }
    // that the system has answered something else that went here says nothing about this
    const Src source = o.fill_from & ~Src(FromSystem);
    if (o.opaque) return Val::unk(source);
    if (!grow(o, at + n) || at + n > i64(o.b.size())) {
        if (o.beyond && at + n > most_bytes) return Val::unk(source);
        if (o.fill == BKnown) return t->is_float() ? Val::flt(0) : Val::num(0);
        if (o.fill == BUndef) return left_out();
        return o.fill == BInput ? fresh(t, FromInput, true, e ? e->loc : SrcLoc{}) : Val::unk(source);
    }
    const u8* s = o.s.data() + at;
    if (s[0] == BSide) {
        u32 k = 0;
        std::memcpy(&k, o.b.data() + at, usize(min<i64>(4, n)));
        if (k < o.side.size() && o.side[k].n == n) {
            Val v = o.side[k].v;
            if ((v.k == VK::Flt) != t->is_float() && v.k != VK::Unk) return other_view(v, t, e);
            if (v.k == VK::Int && t->is_integer() && t->kind != TypeKind::Bool) {
                // it was stored with a sign and is read without one, or the other way round
                if (!v.sym) return v.i = wrap_to(v.i, t), v;
                Rng r = range(v, t), tr = type_range(t);
                if (r.lo < tr.lo || r.hi > tr.hi) return linear(v, 1, 0, t, e ? e->loc : SrcLoc{});
            }
            return v;
        }
        return pieces(o, at, t, k < o.side.size() ? o.side[k].v.from : 0, e ? e->loc : SrcLoc{});
    }
    if (s[0] == BSideOn && t->is_integer()) {
        // some of the bytes of a larger number
        i64 from = at;
        while (from > 0 && o.s[from] == BSideOn) --from;
        u32 k = 0;
        if (o.s[from] == BSide) std::memcpy(&k, o.b.data() + from, 4);
        i64 skip = at - from;
        if (o.s[from] != BSide || k >= o.side.size() || skip + n > o.side[k].n) return {};
        const Val& v = o.side[k].v;
        if (v.cint()) return Val::num(wrap_to(v.i >> 8 * skip, t));
        if (v.k == VK::Int && skip + n == o.side[k].n) {
            // the upper ones have the sign
            Rng r = range(v, Types::long_type);
            i128 up = is_uns(t) && r.hi < 0 ? i128{1} << 8 * n : 0;
            if (r.hi < 0 || (r.lo >= 0 && r.hi <= INT64_MAX >> (64 - 8 * o.side[k].n))) return fresh(t, v.from, false, e ? e->loc : SrcLoc{}, (r.lo >> 8 * skip) + up, (r.hi >> 8 * skip) + up);
        }
        return Val::unk(v.from);
    }
    bool known = true, input = false, never = false;
    for (i64 k = 0; k < n; ++k) {
        known &= s[k] == BKnown;
        input |= s[k] == BInput || s[k] == BInputZ;
        never |= s[k] == BUndef;
    }
    if (known) {
        if (t->kind == TypeKind::Float) {
            f32 f;
            std::memcpy(&f, o.b.data() + at, 4);
            return Val::flt(f);
        }
        if (t->kind == TypeKind::Double) {
            f64 f;
            std::memcpy(&f, o.b.data() + at, 8);
            return Val::flt(f);
        }
        if (n > 8) return Val::unk();
        i64 v = 0;
        std::memcpy(&v, o.b.data() + at, usize(n));
        return Val::num(t->is_integer() ? wrap_to(v, t) : v);
    }
    if (never && !lib()) return left_out();
    if (Val v = pieces(o, at, t, input ? FromInput : source, e ? e->loc : SrcLoc{}); v.k != VK::Unk) return v;
    if (never) return left_out();
    if (input) {
        Val v = fresh(t, Src(FromInput | (o.endless ? o.fill_from : 0)), true, e ? e->loc : SrcLoc{});
        if (t->is_integer())
            for (const Len& l : lens)  // strlen has been here
                if (l.obj == id && l.ver == o.ver && i64(l.width) == n && !l.at.sym && at >= l.at.i && l.v.k == VK::Int && l.how == Len::Exactly)
                    if (const Rng r = range(l.v, Types::ulong_type); r.one() && r.lo == (at - l.at.i) / n) return Val::num(0);
        v.given = t->is_ptr() && !lib();  // a string keeps a short text where the pointer to a long one would be
        if (s[0] == BInput || s[0] == BInputZ) {
            // the next look at it finds the same. The end of a text stays where it was
            bool ends = false;
            for (i64 k = 0; k < n; ++k) ends |= s[k] == BInputZ;
            // when everything before it was looked at, this is the end
            bool last = ends && (at + n < i64(o.s.size()) ? o.s[usize(at + n)] != BInputZ : o.size == at + n || o.fill != BInputZ);
            if (last && at > 0 && s[-1] != BInputZ && t->is_integer()) return Val::num(0);
            if (!ends || (at + n < i64(o.s.size()) ? o.s[usize(at + n)] == BInputZ : o.size != at + n && o.fill == BInputZ)) put_side(o, at, u8(n), v);
        }
        return v;
    }
    return Val::unk(source);
}

// Whether there was a null pointer at first, and what is written now is only written on some ways
bool Exec::was_null(const Obj& o, i64 at) const {
    if (o.scalar) return o.v.moot || (o.v.zero() && !made.empty() && made.back().at > o.v.origin);
    if (o.opaque || at < 0 || at + target_ptr_size > i64(o.s.size())) return false;
    if (o.s[usize(at)] == BSide) {  // of a value with less than 4 bytes, there are only that many of the number
        u32 k = 0;
        usize n = 1;
        while (n < 4 && o.s[usize(at) + n] == BSideOn) ++n;
        std::memcpy(&k, o.b.data() + at, n);
        return k < o.side.size() && o.side[k].v.moot;
    }
    for (i64 k = at; k < at + target_ptr_size; ++k)
        if (o.s[usize(k)] != BKnown || o.b[usize(k)]) return false;
    return !made.empty() && made.back().at > o.origin;
}

void Exec::write(u32 id, i64 at, const Type* t, const Val& v) {
    Obj& o = obj(id);
    i64 n = t->kind == TypeKind::Ref ? target_ptr_size : i64(t->size);
    if (handling) handler_uses(Val::ptr(id, at), Val::num(n));
    if (v.k == VK::Unk && !v.moot && t->is_ptr() && (!v.nul || (!syms[v.nul].wide && syms[v.nul].r.lo != 1 && syms[v.nul].r.hi)) && was_null(o, at)) {
        Val m = v;
        m.moot = true;
        return write(id, at, t, m);
    }
    changed(o, t);
    if (o.loose) escapes(v);
    if (ties_values(o)) {
        Val w = v;
        if (w.tied = rather(rather(w.tied, tied()), under.empty() ? 0 : under.back().on); w.tied && grow(o, at + n)) {
            o.origin = older(o.origin, v.origin);
            return cut_sides(o, at, n), put_side(o, at, u8(n), w);
        }
    } else if (v.tied && !o.scalar) {
        o.tied = rather(o.tied, v.tied);
    }
    if (o.unseen) o.origin = older(o.origin, v.origin);  // it was only met now, and what goes there can be older
    if (v.k == VK::Undef && !o.scalar) o.blank = older(o.blank, v.origin);
    if (v.zero() && !o.scalar && n == target_ptr_size && (v.origin || t->is_ptr())) o.nulls = older(o.nulls, v.origin ? v.origin : epoch);
    if (v.k == VK::Ptr && !(o.scalar && o.kind == OK::Local && o.frame == frames.back().id)) obj(v.obj).stored = true;
    if (o.scalar && at == 0 && n == o.size && (!o.ty || o.ty->is_float() == t->is_float() || v.k == VK::Unk)) {
        if (o.v.def != v.def) over(o.v.def);
        o.v = v, o.old = Val();
        if (!v.origin) o.v.origin = epoch;
        if (!v.tied) o.v.tied = tied();
        if (v.k == VK::Int && !v.sym && o.ty && o.ty->is_integer()) o.v.i = wrap_to(v.i, o.ty);
        return;
    }
    if (o.opaque || !grow(o, at + n)) return o.beyond |= at + n > most_bytes, used(v), escapes(v);
    if (!o.held.empty()) drop_held(*this, o, at, n);
    if (v.cint() && n <= 8) {
        cut_sides(o, at, n);
        std::memcpy(o.b.data() + at, &v.i, usize(n));
        std::memset(o.s.data() + at, BKnown, usize(n));
    } else if (v.cflt() && (n == 4 || n == 8)) {
        cut_sides(o, at, n);
        f32 f = f32(v.f);
        std::memcpy(o.b.data() + at, n == 8 ? static_cast<const void*>(&v.f) : &f, usize(n));
        std::memset(o.s.data() + at, BKnown, usize(n));
    } else {
        cut_sides(o, at, n);
        put_side(o, at, u8(n), v);
    }
    if (v.def) o.held.push_back({at, u32(n), v.def});
}

void Exec::copy(u32 d, i64 doff, u32 s, i64 soff, i64 n) {
    if (n <= 0) return;
    Obj &to = obj(d), &from = obj(s);
    changed(to);
    if (from.tied && !to.scalar) to.tied = rather(to.tied, from.tied);
    if (to.scalar && doff == 0 && n == to.size && from.scalar && soff == 0 && n == from.size) {
        if (to.v.def != from.v.def) over(to.v.def);
        if (to.loose) escapes(from.v);
        if (from.v.k == VK::Ptr) obj(from.v.obj).stored = true;
        return void((to.v = from.v, to.old = from.old));
    }
    if (from.opaque) return blur(d, doff, n, from.fill_from);
    if (to.opaque) return look_through(Val::ptr(s)), escapes(Val::ptr(s));
    if (from.scalar) spill(from);
    if (to.scalar) spill(to);
    // what lies behind the bytes that are followed is all the same
    if (i64 known = std::clamp<i64>(i64(from.b.size()) - soff, 0, n); d != s && soff >= 0 && n - known > 1024) {
        if (known) copy(d, doff, s, soff, known);
        return set_state(to, doff + known, n - known, from.beyond && soff + n > most_bytes ? BUnk : from.fill);
    }
    Vec<Held> moved;
    for (const Held& h : from.held)
        if (h.at >= soff && h.at + i64(h.n) <= soff + n) moved.push_back({h.at - soff + doff, h.n, h.def});
        else if (h.at < soff + n && soff < h.at + i64(h.n)) used(h.def);
    if (!to.held.empty()) drop_held(*this, to, doff, n);
    if (!grow(to, doff + n)) return set_state(to, doff, n, BUnk), look_through(Val::ptr(s)), escapes(Val::ptr(s));
    n = min<i64>(n, i64(to.b.size()) - doff);
    if (n <= 0) return;
    grow(from, min(soff + n, from.size < 0 ? soff + n : from.size));
    Vec<u8> b(usize(n), 0), st(usize(n), from.fill);
    i64 have = min<i64>(n, i64(from.b.size()) - soff);
    if (have > 0) {
        std::memcpy(b.data(), from.b.data() + soff, usize(have));
        std::memcpy(st.data(), from.s.data() + soff, usize(have));
    }
    cut_sides(to, doff, n);
    Vec<Side> old;
    const Vec<Side>& side = &to == &from ? (old = from.side) : from.side;
    std::memcpy(to.b.data() + doff, b.data(), usize(n));
    std::memcpy(to.s.data() + doff, st.data(), usize(n));
    if (doff < i64(to.was.size())) std::fill_n(to.was.begin() + doff, min<i64>(n, i64(to.was.size()) - doff), BUnk);
    if (std::any_of(st.begin(), st.end(), [](u8 c) { return c == BUndef; })) to.blank = older(to.blank, older(from.blank, from.origin));
    to.nulls = older(to.nulls, from.nulls);
    if (Src more = from.fill_from & of_text; more & ~to.fill_from)
        if (std::any_of(st.begin(), st.end(), [](u8 c) { return c == BUnk || c == BInput || c == BInputZ; })) to.fill_from |= more;
    for (i64 k = 0; k < n; ++k) {
        if (st[usize(k)] == BSideOn) {
            to.s[usize(doff + k)] = BUnk;
        } else if (st[usize(k)] == BSide) {
            u32 idx = 0;
            i64 left = n - k, w = 1;
            while (w < left && st[usize(k + w)] == BSideOn) ++w;
            std::memcpy(&idx, b.data() + k, usize(min<i64>(4, w)));
            if (idx < side.size() && side[idx].n == w) {
                Val v = side[idx].v;
                if (v.k == VK::Ptr) obj(v.obj).stored = true;
                put_side(to, doff + k, u8(w), v);
                if (to.loose) escapes(v);
            } else {
                for (i64 j = 0; j < w; ++j) to.s[usize(doff + k + j)] = BUnk;
            }
            k += w - 1;
        }
    }
    to.held.insert(to.held.end(), moved.begin(), moved.end());
}

void Exec::blur(u32 id, i64 at, i64 n, Src from) {
    Obj& o = obj(id);
    changed(o);
    if (o.scalar) return used(o.v), void(o.v = Val::unk(from));
    if (o.opaque) return;
    if (!o.held.empty()) drop_held(*this, o, at, n, true);
    o.fill_from |= from;
    if (o.size >= 0) n = min(n, o.size - at);
    if (at < 0 || n <= 0) return;
    set_state(o, at, n, from & FromInput ? BInput : BUnk);
}

// Where p can point to, and the end of the array that it points into (-1: nobody knows). What is written at a place that is
// not known does not leave this array
Exec::Near Exec::near(const Val& p) const {
    const Rng r = offset(p);
    if (p.bhi && r.hi >= p.blo && r.lo < p.bhi) return {max<i128>(r.lo, p.blo), r.hi, p.bhi};
    return {max<i128>(r.lo, 0), r.hi, obj(p.obj).size};
}

// Up to n bytes from p on get other contents, when nobody knows exactly where that is, or how many they are
void Exec::blur_near(const Val& p, i128 n, Src from) {
    const Near a = near(p);
    const i128 hi = min<i128>(a.hi + n, a.end < 0 ? most_bytes : a.end);
    if (a.lo < hi) blur(p.obj, i64(a.lo), i64(hi - a.lo), from);
}

void Exec::scatter(u32 id) {
    Obj& o = obj(id);
    if (o.scalar) return escapes(o.v);
    for (usize k = 0; k < o.side.size(); ++k)
        if (Val v = o.side[k].v; v.k == VK::Ptr && v.obj != id) escapes(v);
}

// It goes where the checker does not follow it, and may be given back or changed there. So may all that can be reached from it
void Exec::escapes(const Val& p) {
    if (u32 r = res_in(p)) res[r].escaped = true;
    if (p.k == VK::Int && p.sym)
        for (Handle& h : handles) h.away |= h.sym == p.sym;
    if (p.k != VK::Ptr) return;
    Vec<u32> work{p.obj};
    while (!work.empty()) {
        Obj& o = obj(work.back());
        work.pop_back();
        if (o.kind == OK::Heap || o.kind == OK::Stream) o.shared = true;
        if (o.loose || o.kind == OK::Text) continue;
        o.loose = true;
        if (!o.ro) list(o);
        auto next = [&](const Val& v) {
            if (v.k == VK::Ptr) work.push_back(v.obj);
            else if (u32 r = res_in(v)) res[r].escaped = true;
        };
        if (o.scalar) next(o.v);
        for (const Side& s : o.side) next(s.v);
    }
}

// The library keeps a zero behind the text of a string. It writes that before the text, of which the checker may not know
// how long it is
void Exec::ends_text(const Val& s) {
    if (s.k != VK::Ptr || s.sym || obj(s.obj).opaque || obj(s.obj).freed || obj(s.obj).ended) return;
    auto part = [&](i64 at, const Type* t) {
        Val p = s;
        p.i += at;
        return load(p, t, nullptr);
    };
    Val n = part(23, Types::uchar_type), p = s;
    if (n.k != VK::Int) return;
    if (Rng tag = range(n, Types::uchar_type); tag.lo >= 128) p = part(0, Types::long_type), n = part(8, Types::long_type);
    else if (tag.hi >= 128) return;
    if (p.k != VK::Ptr || p.sym || n.k != VK::Int || !n.sym) return;
    Obj& o = obj(p.obj);
    if (o.scalar || o.opaque || o.freed || o.ended || o.size < 0) return;
    Rng r = range(n, Types::long_type);
    i64 lo = p.i + i64(max<i128>(r.lo, 0)), hi = i64(min<i128>(p.i + r.hi, o.size - 1));
    if (p.obj == s.obj) hi = min(hi, p.i + 22);
    if (hi - lo > most_bytes || hi < lo || !grow(o, hi + 1)) return;
    while (lo > p.i && o.s[usize(lo - 1)] == BInput) --lo;
    bool any = false;
    for (i64 k = lo; k <= hi; ++k)
        if (o.s[usize(k)] != BInput && o.s[usize(k)] != BUndef && o.s[usize(k)] != BInputZ && !(o.s[usize(k)] == BKnown && !o.b[usize(k)])) return;
        else any |= o.s[usize(k)] == BInput;
    if (any) std::memset(o.s.data() + lo, BInputZ, usize(hi - lo + 1)), ++o.ver;
}

// The struct that something is a member of
static const Type* struct_of(const Expr* e) {
    if (!e || e->kind != ExprKind::Member) return nullptr;
    while (e->kind == ExprKind::Member) e = e->a;
    return e->kind == ExprKind::Deref && e->ty->is_struct() ? e->ty : nullptr;
}

// Whether they are the same struct. Each file has its own copy of those in a header
static bool same_struct(const Type* a, const Type* b) { return a->sd == b->sd || (a->size == b->size && (a->sd->name == b->sd->name || !a->sd->name || !b->sd->name)); }

static bool holds_struct(const Type* a, const Type* b, int depth = 0) {
    while (a && a->kind == TypeKind::Array) a = a->base;
    if (!a || !a->is_struct() || !a->sd || depth > 8) return false;
    if (same_struct(a, b)) return true;
    for (const BaseSpec& s : a->sd->bases)
        if (holds_struct(s.ty, b, depth + 1)) return true;
    return any_of(a->sd->fields, [&](const Field& f) { return holds_struct(f.ty, b, depth + 1); });
}

// Whether one of them can be a part of the other
bool Exec::can_share(const Type* a, const Type* b) {
    if (a->sd == b->sd) return true;
    const auto [it, first] = sharing.emplace((u64(usize(a->sd)) * 0x9e3779b97f4a7c15ull) ^ u64(usize(b->sd)), false);
    if (first) it->second = holds_struct(a, b) || holds_struct(b, a);
    return it->second;
}

void Exec::used_as(Obj& o, const Type* in) {
    if (!in || (o.as && !can_share(o.as, in))) o.mixed = true;
    else if (!o.as || holds_struct(in, o.as)) o.as = in;
}

void Exec::wild(const Type* t, u32 but, const Type* in) {
    for (int k = 0; k < 2; ++k)
        if (!t || t->is_ptr() == (k == 1)) forget(known_loose[k], k == 1, but, in), forget(known_unseen[k], k == 1, but, in);
}

// A pointer that was not null may have changed by now. But when the program asks again, that need not mean that it can be
bool Exec::not_null(const Val& v) const { return v.moot || (v.k == VK::Ptr && !v.nul) || (v.nul && syms[v.nul].r.lo == 1); }
Val Exec::once_more(const Val& old) const {
    Val v = Val::unk(old.from);
    v.moot = true, v.why = old.k == VK::Unk && !old.mul && !old.i ? base(old) ? base(old) : old.why : 0;
    return v;
}

// The pointers, or everything else, in these objects can be anything from now on
void Exec::forget(Vec<u32>& list, bool pointers, u32 but, const Type* in) {
    // a member of one struct is not in another one, nor a variable by itself
    auto elsewhere = [&](const Obj& o) {
        const Type* t = in ? root_type(o) : nullptr;
        return t && (t->is_struct() || in->is_struct()) && !(t->is_struct() && in->is_struct() && can_share(t, in));
    };
    Vec<u32> ids = std::move(list);
    list.clear();
    for (u32 id : ids) {
        Obj& o = obj(id);
        if (!o.loose || !(o.listed & 1 << pointers)) continue;
        if (id == but || elsewhere(o)) {
            list.push_back(id);
            continue;
        }
        o.listed &= u8(~(1 << pointers));
        if (o.ended || o.freed || o.opaque || o.ro) continue;
        next_ver(o, pointers), o.since = steps;
        if (o.scalar) {
            if (o.v.k != VK::Undef && o.ty && o.ty->is_ptr() != pointers) continue;
            if (used(o.v); o.v.k == VK::Int) o.old = o.v;
            o.v = pointers && not_null(o.v) ? once_more(o.v) : Val::unk(o.v.from);
            continue;
        }
        keep_was(o);
        for (usize i = 0, end = o.s.size(); i < end;) {
            // Buffers can be large: eight bytes at a time, as long as none of them is part of a value of its own
            constexpr u64 ones = 0x0101010101010101ull;
            static_assert(!BUndef && BSideOn == BSide + 1 && BSideOn < 8);
            for (u64 st, b; i % 8 == 0 && i + 8 <= end; i += 8) {
                std::memcpy(&st, o.s.data() + i, 8), std::memcpy(&b, o.b.data() + i, 8);
                if ((st + ones * (8 - BSide)) & ones * 8) break;
                if (!pointers || (st == ones * BKnown && !b)) st = ones * BUnk;  // the second is a null pointer
                else st |= (~(st | st >> 1 | st >> 2) & ones) * BUnk;
                std::memcpy(o.s.data() + i, &st, 8);
            }
            if (i == end) break;
            usize n = 1;
            bool pointer = false;
            if (o.s[i] == BSide) {
                u32 idx = 0;
                while (i + n < end && o.s[i + n] == BSideOn) ++n;
                std::memcpy(&idx, o.b.data() + i, min<usize>(n, 4));
                if (idx < o.side.size()) pointer = o.side[idx].v.k == VK::Ptr || o.side[idx].v.nul || o.side[idx].v.moot;
                if (pointer && pointers && n == target_ptr_size && not_null(o.side[idx].v)) {
                    put_side(o, i64(i), u8(n), once_more(o.side[idx].v));
                    i += n;
                    continue;
                }
            } else if (o.s[i] == BKnown && pointers && i % 8 == 0 && i + 8 <= end) {  // a null pointer
                pointer = true;
                for (usize j = i; j < i + 8; ++j) pointer &= o.s[j] == BKnown && !o.b[j];
                n = pointer ? 8 : 1;
            }
            if (o.s[i] == BUndef || pointer == pointers) std::memset(o.s.data() + i, BUnk, n);
            i += n;
        }
        if (o.fill == BKnown || o.fill == BUndef || !pointers) o.fill = BUnk;
        for (const Held& h : o.held) used(h.def);
        o.held.clear();
    }
}

void Exec::keep_was(Obj& o) {
    if (o.s.size() > 4096 || o.size > 4096) return;
    if (o.size > 0 && o.fill == BKnown) grow(o, o.size);  // the zeros at its end are not kept one by one
    o.was.resize(o.s.size(), BUnk);
    for (usize i = 0; i < o.s.size(); ++i)
        if (o.s[i] != BUnk) o.was[i] = o.s[i];
}

// A function that is not known gets this pointer: it can change what is there on purpose. n: it is one member with so many bytes
void Exec::handed_over(const Val& p, int depth, i64 n) {
    const Root r = p.k == VK::Unk && depth < 4 ? root_of(p) : Root{0, Val()};
    const u32 id = r.place ? syms[r.place].behind : 0;
    if (!id) return;
    Obj& o = obj(id);
    if (n >= 0 && r.by.cint() && r.by.i + ahead >= 0) return set_state(o, r.by.i + ahead, n, BUnk);
    o.was.clear(), std::erase_if(spots, [&](const Spot& s) { return s.obj == id; });
    for (usize k = 0; k < o.side.size(); ++k) handed_over(o.side[k].v, depth + 1);
}

Val Exec::was_there(const Obj& o, i64 at, const Type* t) const {
    const i64 n = t->size;
    if (at < 0 || n > 8 || at + n > i64(o.was.size()) || !(t->is_integer() || t->is_ptr())) return {};
    const auto first = o.was.begin() + at;
    if (std::all_of(first, first + n, [](u8 s) { return s == BKnown; })) {
        i64 v = 0;
        std::memcpy(&v, o.b.data() + at, usize(n));
        return t->is_ptr() && v ? Val() : Val::num(wrap_to(v, t));
    }
    u32 k = 0;
    std::memcpy(&k, o.b.data() + at, usize(min<i64>(4, n)));
    return *first == BSide && k < o.side.size() && o.side[k].n == n && o.side[k].v.k == VK::Int ? o.side[k].v : Val();
}

void Exec::remember_old(const Val& v, const Val& old, bool answer) {
    if (const u32 id = v.nul ? v.nul : v.k == VK::Int ? v.sym : 0; id && old.k == VK::Int && syms[id].op == SOp::None) syms[id].was = u32(olds.size()), olds.push_back({old, answer});
}

// Something that is not known does with it what it likes. n: it was given one member with so many bytes, and hardly changes more
void Exec::havoc(const Val& p, int depth, i64 n) {
    if (depth == 0) look_through(p);
    if (depth > 3) return escapes(p);
    if (p.k == VK::Unk && (p.nul || p.res)) wild(nullptr), handed_over(p);
    if (p.k != VK::Ptr) return escapes(p);
    Obj& o = obj(p.obj);
    if (o.ro || (o.shared && o.opaque)) return;
    o.shared = true;
    if (o.kind == OK::Text) return;
    o.loose = true;
    changed(o);
    if (o.scalar) {
        Val v = o.v;
        o.v = Val::unk(), o.old = Val();
        return havoc(v, depth + 1);
    }
    Vec<Side> side = o.side;
    if (i64 at; n >= 0 && n < o.size && target(p, &at) && at >= 0 && !o.opaque) {
        keep_was(o);
        for (int k = 0; k < 2; ++k) {
            Vec<u32> it{p.obj};
            o.listed |= u8(1 << k), forget(it, k == 1, 0, nullptr);
        }
        set_state(o, at, n, BUnk);
        for (const Side& s : side) havoc(s.v, depth + 1);
        return;
    }
    o.b.clear(), o.s.clear(), o.was.clear(), o.side.clear(), o.held.clear();
    o.fill = BUnk, o.fill_from &= ~Src(FromSecret);  // it may well have been cleared
    for (const Side& s : side) havoc(s.v, depth + 1);
}

Rng Exec::offset(const Val& p) const {
    if (!p.sym) return {p.i, p.i};
    const Rng& s = syms[p.sym].r;
    i128 a = s.lo * p.mul + p.i, b = s.hi * p.mul + p.i;
    return a <= b ? Rng{a, b} : Rng{b, a};
}

String Exec::name(const Val& p) const {
    if (p.k != VK::Ptr) return "this address";
    const Obj& o = obj(p.obj);
    if (o.var && o.var->name && !o.var->is_temp) {
        StringView s = interner().name(o.var->name);
        return "'" + String(s.substr(0, s.find('.'))) + "'";
    }
    auto line = [&] {
        const char* f = nullptr;
        u32 l = 0;
        return o.made.line && diag_line_file(o.made.line, &f, &l) ? " from line " + std::to_string(l) : String();
    };
    switch (o.kind) {
        case OK::Heap: return (o.size >= 0 ? "the " + size_text(o.size) + " of memory" : "the memory") + line();
        case OK::Stack: return (o.size >= 0 ? "the " + size_text(o.size) + " of stack memory" : "the stack memory") + line();
        case OK::Text: return "a string literal";
        default: return o.var && o.var->is_temp == Var::more_args ? "an argument of this call" : "this object";
    }
}

// Whether there is something at p at all. Reports a null pointer, one that was never set, and memory that is gone
// The front end puts v.p[i] in the place of v[i]
static String box_of(const Expr* e) {
    while (e && (e->kind == ExprKind::Deref || e->kind == ExprKind::Cast || e->kind == ExprKind::Add || e->kind == ExprKind::Sub)) e = e->a;
    if (!e || e->kind != ExprKind::Member || !e->a->ty->is_struct()) return "";
    String n = Types::str(e->a->ty);
    return n.starts_with("std::vector") || n.starts_with("std::string") || n.starts_with("std::span") ? ": this '" + n + "' is empty" : "";
}

// The pointer that something is reached through: p in p->x and in p[3]
static const Expr* pointer_of(const Expr* e) {
    while (e && e->kind == ExprKind::Member) e = e->a;
    if (!e || e->kind != ExprKind::Deref) return nullptr;
    e = e->a;
    while (e && (e->kind == ExprKind::Cast || e->kind == ExprKind::Add || e->kind == ExprKind::Sub)) e = e->a;
    return e;
}

// Where the program itself says that a pointer can be null
Exec::Notes Exec::why_null(u32 tied, SrcLoc at, bool asked) {
    if (!tied || tied & several) return {};
    SrcLoc l = made_at(tied).loc;
    if (!l.line || l.line == user_loc(at).line) return {};
    return {{l, asked ? "here the program asks whether it is null" : "this decides whether it is null"}};
}

// The same for memory that nobody has seen being allocated
bool Exec::was_freed(const Val& p, Acc a, const Expr* e, const char* what) {
    if (p.k != VK::Unk || !(p.nul || p.res)) return false;
    Sym::Gone& g = syms[p.nul && syms[p.nul].gone.at.line ? p.nul : p.res].gone;
    if (!g.at.line) return false;
    On on(*this, g.origin, rather(rests_on(p), g.tied));
    Notes notes{{g.at, "it was freed here"}};
    if (exchange(g.reported, true)) return true;
    SrcLoc at = blame(g.since, e ? e->loc : SrcLoc{}, notes);
    report(416, at, (what ? String("'") + what + "' " : String("this ")) + (a == Acc::Read ? "reads" : "writes") + " memory that was given back already", std::move(notes));
    return true;
}

bool Exec::usable(const Val& p, Acc a, const Expr* e, const char* what) {
    SrcLoc at = e ? e->loc : SrcLoc{};
    auto by = [&] { return what ? String("'") + what + "' " : String("this "); };
    const char* does = a == Acc::Read ? "reads" : "writes";
    auto was_used = [&](u32 nul) {  // and so it is not null
        if (syms[nul].doubted.line && !lib() && syms[nul].used_in == frames.back().id && stranger <= so_since(p)) hint(476, at, by() + does + " through a pointer without looking whether it is null, although the program asks that in another place", {{syms[nul].doubted, "it asks here"}});
        if (syms[nul].y.k == VK::Int) narrow(nul, 1, 1);
        syms[nul].r.lo = 1;
        if (!lib() && !syms[nul].asked) syms[nul].used = at, syms[nul].used_in = frames.back().id, syms[nul].used_by = pointer_of(e);
    };
    if (p.k == VK::Undef) {
        Val v = p;
        use(v, e);
        return false;
    }
    if (p.k == VK::Int && !p.sym) {
        if (const Expr* by_hand = p.i ? nullptr : pointer_of(e); by_hand && by_hand->kind == ExprKind::Int && !lib()) return end_way(), false;  // *(int*)0 = 0 crashes on purpose
        if (p.i == 0 || p.off) {
            On on(*this, p.origin, p.tied);
            report(476, at, by() + does + " through a null pointer" + box_of(e), why_null(p.tied, at, false));
            if (!lib()) end_way();
        }
        return false;
    }
    if (p.k != VK::Ptr) {
        if (was_freed(p, a, e, what)) return false;
        // p[i], where the program has just found out that p is null. When there was another decision after that, it may be
        // that there are no elements then
        if (p.k == VK::Unk && p.res && !p.nul && !syms[p.res].r.hi && syms[p.res].forks == forks) {
            On on(*this, syms[p.res].origin, syms[p.res].tied);
            report(476, at, by() + does + " through a null pointer", why_null(syms[p.res].tied, at, true));
            if (!lib()) return end_way(), false;
        }
        if (p.k == VK::Unk && p.nul) {
            if (syms[p.nul].r.hi == 0) {
                On on(*this, syms[p.nul].origin, rather(syms[p.nul].tied, p.tied));
                report(476, at, by() + does + " through a null pointer", why_null(syms[p.nul].tied, at, true));
                if (!lib()) end_way();
            } else if (syms[p.nul].r.lo == 0) {
                was_used(p.nul);
            }
        }
        // the same for p, when this is p[i]
        if (p.k == VK::Unk && p.res && p.res != p.nul && syms[p.res].isnull && !syms[p.res].r.lo && syms[p.res].r.hi) was_used(p.res);
        if (p.k == VK::Int && !exclude(p, Types::ulong_type, 0)) end_way();
        if (p.k == VK::Unk && p.given)
            report(a == Acc::Read ? 822 : 123, at, by() + does + " at an address that comes from outside: whoever sends it can choose any place in memory");
        return false;
    }
    Obj& o = obj(p.obj);
    if (p.nul) {
        Rng r = syms[p.nul].r;
        if (r.hi == 0) {
            On on(*this, syms[p.nul].origin, rather(syms[p.nul].tied, p.tied));
            report(476, at, by() + does + " through a null pointer", why_null(syms[p.nul].tied, at, true));
            if (!lib()) end_way();
            return false;
        }
        if (r.lo == 0) {
            const bool was = exchange(refused, refused || syms[p.nul].nomem);
            if ((!lib() || what) && syms[p.nul].wide)
                report(690, at, by() + does + " through a pointer that is null when " + (syms[p.nul].nomem && o.kind == OK::Heap ? String("'malloc'") : o.res ? String("'") + res[o.res].how + "'" : String("the call"))
                                    + " fails, and nothing has checked that", {{o.made, "it comes from here"}});
            refused = was;
            was_used(p.nul);
        }
    }
    if (o.freed) {
        On on(*this, o.gone_origin, end_tied(o));
        Notes notes{{o.gone, "it was freed here"}, {o.made, "it was allocated here"}};
        if (!o.reported) at = blame(o.since, at, notes), report(416, at, by() + does + " memory that was given back already", std::move(notes));
        o.reported = true;
        return false;
    }
    if (o.ended) {
        On on(*this, o.gone_origin, rather(end_tied(o), p.tied));
        Notes notes{{o.gone, "it ended here"}};
        if (!o.reported) at = blame(o.since, at, notes), report(562, at, by() + does + " " + name(p) + ", which no longer exists", std::move(notes));
        o.reported = true;
        return false;
    }
    if (a == Acc::Write && o.kind == OK::Text) {
        report(758, at, by() + "writes into a string literal");
        return false;
    }
    return true;
}

// Whether the n bytes at p may be read or written. Reports what is wrong with it
bool Exec::region(const Val& p, const Val& n, Acc a, const Expr* e, const char* what) {
    // how large the block is can be a guess, too
    u32 tied = p.k == VK::Ptr ? rather(obj(p.obj).sized, obj(p.obj).size < 0 ? rests_deep(obj(p.obj).vsize) : 0) : 0;
    On on(*this, older(p.origin, n.origin), rather(tied, rather(rests_on(p), rests_on(n))), false, source(n));
    if (p.k == VK::Ptr && !what && !lib() && e && n.cint() && !p.sym && p.i >= 0 && obj(p.obj).size >= 0 && i128(p.i) + n.i > obj(p.obj).size) {
        const Obj& q = obj(p.obj);
        const Expr* m = e;
        while (m->kind == ExprKind::Member && m->a->kind == ExprKind::Member) m = m->a;
        bool child = q.scalar && q.var && q.ty && m->kind == ExprKind::Member && m->a->kind == ExprKind::Deref && m->a->ty->is_struct() && m->a->ty->size > q.size;
        bool other = q.scalar && q.var && q.ty && e->kind == ExprKind::Deref && p.i == 0 && e->ty->is_scalar() && e->ty->size > q.ty->size;
        if (child || other) {
            Notes notes;
            SrcLoc at = passed_in(e, e->loc, notes);
            if (q.made.line) notes.push_back({q.made, "it is declared here"});
            report(child ? 588 : 843, at, String("this treats ") + name(p) + " as '" + Types::str(child ? m->a->ty : e->ty) + "', which has "
                                              + size_text(child ? m->a->ty->size : e->ty->size) + ", but it has only " + size_text(q.size), std::move(notes));
            if (a == Acc::Write) blur(p.obj, 0, q.size, 0);
            return false;
        }
    }
    if (handling) handler_uses(p, n);
    // nothing is touched: then it can be null, too
    if (what && n.k == VK::Int && p.k != VK::Undef && !(p.k == VK::Ptr && (obj(p.obj).freed || obj(p.obj).ended)) && range(n, Types::ulong_type).hi == 0) return true;
    if (!usable(p, a, e, what)) return false;
    Obj& o = obj(p.obj);
    if (a == Acc::Write && !o.scalar) o.partly = rather(o.partly, rests_on(n));
    bool write = a == Acc::Write;
    if (n.k != VK::Int) return true;
    Val index = Val::num(p.i);
    index.sym = p.sym, index.mul = p.mul;
    const Rng len = tight(n, Types::ulong_type), off = tight(index, Types::long_type);
    if (len.hi == 0) return true;
    const Ends off_real = ends(index), n_real = ends(n);
    SrcLoc at = e ? e->loc : SrcLoc{};
    String by = what ? String("'") + what + "' " : String("this ");
    const char* does = write ? "writes" : "reads";
    Vec<Pair<SrcLoc, String>> notes;
    auto origin = [&](u32 s, const char* t) {
        if (s && syms[s].from && syms[s].loc.line) notes.push_back({syms[s].loc, t});
    };
    if (off.lo < 0 && (off.hi < 0 || off_real.lo)) {
        origin(p.sym, "the index comes from here");
        report(write ? 124 : 127, at, by + (off.hi < 0 ? "" : "can ") + (off.hi < 0 ? does : write ? "write" : "read") + " " + (off.lo < -1000000 ? String("far") : size_text(-off.lo))
                                          + " before the start of " + name(p), std::move(notes));
        return false;
    }
    if (off.lo < 0) return false;
    i128 end = off.hi + len.hi, least = off.lo + len.lo;
    Sum far;
    spread(index, 1, far);
    if (n.sym) spread(n, 1, far);
    else far.c += len.lo;
    if (p.sym && n.sym) {
        const Rng r = range(far);
        end = min(end, r.hi), least = max(least, r.lo);
    }
    i128 size = o.size;
    if (o.size < 0) {
        // no memory has room for so much, whatever its size is
        if (what && n.neg && n.sym && n_real.hi && len.hi > INT64_MAX) {
            origin(n.sym, "the size comes from here");
            report(n.neg == 2 ? 194 : 195, at, by + "can get a negative size, which turns into a huge one", std::move(notes));
            if (!limit(n, Types::ulong_type, 0, INT64_MAX)) end_way();
            return false;
        }
        if (o.vsize.k != VK::Int) return true;
        size = range(o.vsize, Types::ulong_type).hi;
        if (o.vsize.sym) {  // what the size and the end have to do with each other
            spread(o.vsize, -1, far);
            const Rng r = range(far);
            if (r.lo > 0) {
                report(write ? past_end(o) : 126, at, by + does + " " + size_text(r.lo) + " past the end of " + name(p));
                return false;
            }
            if (r.hi <= 0) return true;
        }
        if ((p.sym || n.sym) && least <= size) return true;
    }
    i64 n_cwe = 0;
    if (n.neg && len.lo + off.lo > size) n_cwe = n.neg == 2 ? 194 : 195;
    auto past = [&](i128 limit, auto where) {
        bool certain = least > limit;
        if (!certain && !(end > limit && off_real.hi && n_real.hi)) return false;
        if (!certain && !p.sym && !n.sym) return false;
        if (certain && not_passed(p, i64(len.lo), e, what)) return true;
        origin(p.sym, "the index comes from here"), origin(n.sym, "the size comes from here");
        if (o.kind == OK::Heap && o.made.line) notes.push_back({o.made, "allocated here"});
        else if (o.var && o.var->loc.line && o.named) notes.push_back({o.var->loc, "declared here"});
        if (n_cwe || (n.neg && !certain)) {
            report(n.neg == 2 ? 194 : 195, at, by + (certain ? "gets" : "can get") + " a negative size, which turns into a huge one: it "
                                                   + does + " far past the end of " + name(p), std::move(notes));
            return true;
        }
        i128 over = (certain ? least : end) - limit;
        String much = over > 1000000 ? String("far") : size_text(over);
        report(write ? past_end(o) : 126, at,
               by + (certain ? does : write ? "can write" : "can read") + " " + much + " past the end of " + where(), std::move(notes));
        return true;
    };
    // One by one through something that the checker does not know: it does not see what says that this is the end
    bool blind = !write && off.one() && len.one() && off.lo == size && len.lo <= min<i128>(size, 8) && !o.scalar && !o.opaque && state(obj(p.obj), i64(size - len.lo)) == BUnk;
    On end_on(*this, ground.origin, blind ? several : ground.tied);
    if (past(size, [&] { return name(p) + (o.size >= 0 ? ", which has " + size_text(o.size) : String()); })) return false;
    if (p.member && !what && !lib() && o.kind != OK::Heap && off.one() && (off.lo < p.blo || off.lo + len.hi > p.bhi)) {
        report(188, at, String("this ") + does + " what comes " + (off.lo < p.blo ? "before" : "after") + " the member that the pointer points to: "
                            + "where that is depends on how the compiler lays out the struct", std::move(notes));
        return true;
    }
    if (p.bhi && !p.member && off.lo >= p.blo && off.lo <= p.bhi && !lib()
        && past(p.bhi, [&] { return "an array of " + size_text(p.bhi - p.blo) + " inside of " + name(p) + ", into what comes after it"; })) return false;
    // it went well, and so that much was there
    if (o.size < 0 && o.vsize.sym && least > 0) limit(o.vsize, Types::ulong_type, least, INT64_MAX);
    if (index.sym && !lib()) o.size < 0 ? at_most(index, o.vsize, i64(len.lo)) : limit(index, Types::long_type, 0, o.size - len.lo, 0, {off_real.lo, false});
    return true;
}

// Something that is not known gets a symbol, so that all that is found out about it holds the next time, too
Val Exec::with_name(const Val& v, const Type* t, const Expr* e) {
    const SrcLoc loc = e ? e->loc : SrcLoc{};
    Val n = v;
    if (t->is_integer() || t->is_float()) {
        n = fresh(t, v.from, false, loc);
    } else if (t->is_ptr() || t->kind == TypeKind::Ref) {
        n.nul = new_sym({t->is_ptr() && !v.nul ? 0 : 1, 1}, Types::int_type, v.from, false, loc);
        syms[n.nul].isnull = true, syms[n.nul].before = v.why, n.why = 0;
    }
    return n.origin = v.origin, n.tied = v.tied, n.def = v.def, n;
}

void Exec::named(Val& v, u32 id, i64 at, const Type* t, const Expr* e) {
    if (!t->is_scalar() && t->kind != TypeKind::Ref) return;
    Obj& o = obj(id);
    const Val n = with_name(v, t, e);
    if (nameless(v)) remember_old(n, o.scalar ? o.old : was_there(o, at, t));
    v = n;
    if (n.nul && o.scalar && o.kind == OK::Global) syms[n.nul].of = o.var;
    if (o.loose) list(o);  // whoever may change it may change that, too
    o.met |= o.kind == OK::Global, o.key = 0;
    if (o.scalar && at == 0 && i64(t->size) == o.size && o.ty && o.ty->is_float() == t->is_float()) o.v = n;
    else if (!o.scalar && !o.opaque && at >= 0 && at + i64(t->size) <= i64(o.s.size()) && (o.s[usize(at)] == BUnk || (n.moot && o.s[usize(at)] == BSide))) cut_sides(o, at, t->size), put_side(o, at, u8(t->size), n);
}

// The object that an unknown pointer leads to. Nothing is known about it at first. What is read there is the same the next
// time, unless something can have changed it: a function that is not known, or a store through another such pointer or to
// a variable that this one can lead to
u32 Exec::behind(const Val& p) {
    u32 s = place_of(p);
    if (p.k != VK::Unk || p.given || !s || p.i < -ahead || p.i >= 65536) return 0;
    if (!syms[s].behind) {
        u32 id = new_obj(OK::Other, -1, {});
        Obj& o = obj(id);
        o.fill = BUnk, o.fill_from = p.from, o.loose = o.unseen = true;
        syms[s].behind = id;
        // what the program knew not to be null there is most likely still not
        if (u32 was = syms[s].before ? syms[syms[s].before].behind : 0) {
            const Obj& w = obj(was);
            for (usize i = 0; i + target_ptr_size <= w.s.size(); i += target_ptr_size) {
                u32 k = 0;
                if (w.s[i] != BSide) continue;
                std::memcpy(&k, w.b.data() + i, 4);
                if (k < w.side.size() && w.side[k].n == target_ptr_size && w.side[k].v.k != VK::Int && not_null(w.side[k].v) && grow(o, i64(i) + target_ptr_size))
                    put_side(o, i64(i), target_ptr_size, once_more(w.side[k].v));
            }
        }
    }
    list(obj(syms[s].behind));
    return syms[s].behind;
}

Val Exec::located(const Val& p) {
    if (p.k != VK::Unk) return p;
    const Root r = root_of(p);
    if (!r.by.sym) {
        const u32 id = behind(p);
        return id ? Val::ptr(id, p.i + ahead) : p;
    }
    Val from = syms[place_of(p)].x;
    const u32 id = behind(from);
    if (!id) return p;
    Val q = Val::ptr(id, r.by.i + ahead);
    return q.sym = r.by.sym, q.mul = r.by.mul, q.origin = p.origin, q.tied = p.tied, q;
}

void Exec::dump_access([[maybe_unused]] const char* what, [[maybe_unused]] u32 id, [[maybe_unused]] const Val& p, [[maybe_unused]] const Val& v, [[maybe_unused]] const Expr* e) {
#ifdef FTL_CHECK_DUMP
    static const char* const way = std::getenv("VMEM");
    if (way && std::atoi(way) == ways)
        std::fprintf(stderr, "@@ %s object %u behind %u, byte %ld: k%d obj %u sym %u + %ld nul %u res %u moot %d tied %u/%u, at %s\n", what, id, base(p), long(p.i), int(v.k), v.obj, v.sym, long(v.i), v.nul, v.res, int(v.moot), v.tied, id ? obj(id).tied : 0, e ? diag_where(e->loc).c_str() : "-");
#endif
}

Val Exec::load(const Val& p, const Type* t, const Expr* e) {
    const Val v = load_any(p, t, e);
    if (!lens.empty() && t->is_integer() && (t->size == 1 || t->size == 4) && halt == Halt::No) char_of(v, located(p), t);
    return v;
}

void Exec::store(const Val& p, const Type* t, Val v, const Expr* e) {
    const bool character = !lens.empty() && t->is_integer() && (t->size == 1 || t->size == 4);
    const Val at = character || !spots.empty() ? located(p) : Val();
    const u32 ver = at.k == VK::Ptr ? obj(at.obj).ver : 0;
    const Vec<Len> was = character ? texts_in(at) : Vec<Len>();
    store_any(p, t, v, e);
    if (at.k == VK::Ptr) keep_spots(at, t->size, ver);
    if (!character || halt != Halt::No || v.k != VK::Int) return;
    const bool zero = v.zero(), sure = zero || !possible(v, t, 0);
    if (sure && (!was.empty() || (zero && at.sym))) text_goes(at, t->size, Val::num(!zero), zero ? Len::Exactly : Len::Least, was);
}

Val Exec::load_any(const Val& p, const Type* t, const Expr* e) {
    if (p.k == VK::Unk && !p.given) {
        if (p.nul || p.res) usable(p, Acc::Read, e);
        if (const Val q = halt == Halt::No && !(e && is_volatile(e)) ? located(p) : p; q.k == VK::Ptr) {
            used_as(obj(q.obj), struct_of(e));
            Val v = q.sym ? element(q, t, e) : read(q.obj, q.i, t, e);
            ++recalls;
            v.tied = rather(rather(v.tied, obj(q.obj).tied), p.tied);
            if (!v.origin && (v.cint() || v.cflt() || v.k == VK::Ptr)) v.origin = obj(q.obj).origin;  // the program has stored it there
            if (nameless(v) && !q.sym) named(v, q.obj, q.i, t, e);
            dump_access("load", q.obj, p, v, e);
            return v;
        }
        if (!t->is_integer() || t->kind == TypeKind::Bool) return Val::unk(p.from);
        // nothing is known about it but its type
        Val v = fresh(t, p.from, false, e ? e->loc : SrcLoc{});
        v.tied = p.tied;
        return v;
    }
    i64 n = t->kind == TypeKind::Ref ? target_ptr_size : i64(t->size);
    if (e && !lib() && is_volatile(e)) ++watches, watched = p;
    if (threads && p.k == VK::Ptr) touch(p, t->size, Acc::Read, e);
    auto from = [&](i64 at) {
        const Obj& o = obj(p.obj);
        if (o.scalar && o.var && !o.var->is_temp && o.ty && o.ty->is_scalar() && t->is_scalar() && t->is_float() != o.ty->is_float() && t->size > 1 && !lib() && e && e->kind == ExprKind::Deref)
            hint(843, e->loc, "this reads the '" + Types::display(o.ty) + "' in " + name(p) + " as if it were a '" + Types::display(t) + "'", {{o.made, "it is declared here"}});
        const bool unclear = o.opaque || (!spots.empty() && !o.scalar && (at >= i64(o.s.size()) || (o.s[usize(at)] != BKnown && o.s[usize(at)] != BSide)));
        const Spot* s = unclear ? spot_at(p, t) : nullptr;
        Val v = s && s->ver == o.ver ? s->v : o.opaque && !o.scalar && !o.texts ? element(p, t, e) : read(p.obj, at, t, e);
        if (!o.scalar) {
            v.tied = rather(v.tied, o.tied);
            if (!v.origin && !o.ro) v.origin = t->is_ptr() && v.zero() && o.nulls ? o.nulls : o.origin;
        }
        if (p.tied) v.tied = rather(v.tied, p.tied);
        if (nameless(v)) named(v, p.obj, at, t, e);
        return v;
    };
    if (p.k == VK::Ptr && !p.sym && !p.nul && !p.bhi) {  // the usual way
        const Obj& o = obj(p.obj);
        if (!o.freed && !o.ended && p.i >= 0 && p.i <= o.size - n) return from(p.i);
    }
    if (!region(p, Val::num(n), Acc::Read, e)) return Val::unk();
    i64 at;
    if (target(p, &at)) return from(at);
    Val v = element(p, t, e);
    if (p.tied) v.tied = rather(v.tied, p.tied);
    return v;
}

// What was read at the same place before. Something can have been stored there since then when its ver is another one
const Exec::Spot* Exec::spot_at(const Val& p, const Type* t) const {
    const Spot* old = nullptr;
    for (const Spot& s : spots) {
        if (s.obj != p.obj || (s.t != t && (s.t->kind != t->kind || s.t->size != t->size))) continue;
        if (!(s.at.sym == p.sym && s.at.mul == p.mul && s.at.i == p.i))
            if (const Rng d = gap(s.at, p); d.lo || d.hi) continue;
        old = &s;
        if (s.ver == obj(p.obj).ver) break;
    }
    return old;
}

// p stands for one of several elements. That one is the same the next time
Val Exec::element(const Val& p, const Type* t, const Expr* e) {
    const Spot* old = spot_at(p, t);
    if (old && old->ver == obj(p.obj).ver) return old->v;
    Val v = any_element(p, t, e);
    if (nameless(v)) {
        if (old && t->is_ptr() && not_null(old->v)) v = once_more(old->v);
        v = with_name(v, t, e);
        if (old) remember_old(v, old->v);
    }
    return remember(p, t, v), v;
}

void Exec::remember(const Val& p, const Type* t, const Val& v) {
    if (!t->is_scalar()) return;
    std::erase_if(spots, [&](const Spot& s) { return s.obj == p.obj && s.at.sym == p.sym && s.at.mul == p.mul && s.at.i == p.i; });
    if (spots.size() >= 32) spots.erase(spots.begin());
    spots.push_back({p.obj, obj(p.obj).ver, p, t, v});
}

// n bytes were stored at p, in the object that had this version. What was read elsewhere in there is still the same
void Exec::keep_spots(const Val& p, i64 n, u32 was) {
    const u32 ver = obj(p.obj).ver;
    if (ver != was)
        for (Spot& s : spots)
            if (s.obj == p.obj && s.ver == was)
                if (const Rng d = gap(s.at, p); d.lo >= n || d.hi <= -i64(s.t->size)) s.ver = ver;
}

// All that is known of the texts and numbers in one object holds in the other, which has its bytes now
void Exec::moved(u32 from, u32 to) {
    const u32 was = obj(from).ver, ver = obj(to).ver;
    const auto go = [&](auto& all) {
        for (usize k = 0, n = all.size(); k < n; ++k)
            if (auto x = all[k]; x.obj == from && x.ver == was) x.obj = to, x.ver = ver, all.push_back(x);
    };
    go(lens), go(spots);
}

// Only the pointers in it can be others now, or only the rest
void Exec::next_ver(Obj& o, bool pointers) {
    for (Spot& s : spots) s.ver += s.obj == o.self && s.ver == o.ver && s.t->is_ptr() != pointers;
    ++o.ver;
}

Val Exec::any_element(const Val& p, const Type* t, const Expr* e) {
    const i64 n = t->kind == TypeKind::Ref ? target_ptr_size : i64(t->size);
    Obj& o = obj(p.obj);
    if (o.opaque || o.scalar || o.unseen) return Val::unk(p.from | o.fill_from);
    Rng r = offset(p);
    r.lo = max<i128>(r.lo, 0);
    if (o.size >= 0) r.hi = min<i128>(r.hi, o.size - n);
    i64 step = max<i64>(p.mul < 0 ? -p.mul : p.mul, 1);
    // of a table that only has zeros, or the like
    if (o.fill == BKnown && r.lo >= i64(o.s.size()) && !o.beyond) return t->is_float() ? Val::flt(0) : Val::num(0);
    if (r.hi - r.lo > 4096 || !grow(o, i64(r.hi) + n)) return Val::unk(p.from | (o.fill == BInput ? FromInput : 0));
    if (t->is_ptr()) {  // whether there is a null pointer among them
        Val v = Val::unk(p.from);
        for (i64 k = i64(r.lo); k <= i64(r.hi); k += step)
            if (o.s[usize(k)] != BSide || !not_null(read(p.obj, k, t, e))) return v;
        return v.mul = 1, v.nul = some_place(), v;
    }
    if (!t->is_integer()) return Val::unk(p.from);
    bool known = true, input = false;
    Rng all{0, 0};
    for (i64 k = i64(r.lo), first = 1; k <= i64(r.hi); k += step, first = 0) {
        for (i64 j = 0; j < n; ++j) known &= o.s[usize(k + j)] == BKnown, input |= o.s[usize(k + j)] == BInput || o.s[usize(k + j)] == BInputZ;
        if (!known) break;
        i64 v = 0;
        std::memcpy(&v, o.b.data() + k, usize(n));
        i128 m = math(wrap_to(v, t), t);
        all = first ? Rng{m, m} : join(all, {m, m});
    }
    // it is one of these
    if (known) return o.ro ? derived(SOp::Lookup, t, all, false, p, nullptr, Val(), e ? e->loc : SrcLoc{}) : fresh(t, Src(p.from | syms[p.sym].from), false, e ? e->loc : SrcLoc{}, all.lo, all.hi);
    return input ? fresh(t, FromInput, true, e ? e->loc : SrcLoc{}) : Val::unk(p.from);
}

void Exec::store_any(const Val& p, const Type* t, Val v, const Expr* e) {
    if (p.k == VK::Unk && !p.given) {
        if (p.nul || p.res) usable(p, Acc::Write, e);
        const Val q = halt == Halt::No && !(e && is_volatile(e)) ? located(p) : p;
        const u32 id = q.k == VK::Ptr && !q.sym ? q.obj : 0;
        dump_access("store", id, p, v, e);
        if (q.k == VK::Ptr) used_as(obj(q.obj), struct_of(e));
        wild(t, id, struct_of(e)), used(v), escapes(v);
        if (id) v.def = 0, write(id, q.i, t, v);
        else if (q.k == VK::Ptr) v.def = 0, next_ver(obj(q.obj), t->is_ptr()), remember(q, t, v);
        return;
    }
    i64 n = t->kind == TypeKind::Ref ? target_ptr_size : i64(t->size);
    if (threads && p.k == VK::Ptr) touch(p, t->size, Acc::Write, e);
    if (p.k == VK::Ptr && !p.sym && !p.nul && !p.bhi) {
        const Obj& o = obj(p.obj);
        if (!o.freed && !o.ended && o.kind != OK::Text && p.i >= 0 && p.i <= o.size - n) return write(p.obj, p.i, t, v);
    }
    if (!region(p, Val::num(n), Acc::Write, e)) return used(v), escapes(v);
    i64 at;
    if (target(p, &at)) return write(p.obj, at, t, v);
    used(v), escapes(v);  // it is somewhere in there
    struct Then { Exec& x; const Val& p; const Type* t; const Val& v; ~Then() { x.remember(p, t, v); } } then{*this, p, t, v};
    Obj& o = obj(p.obj);
    changed(o);
    if (o.opaque) return;
    scatter(p.obj);
    const Near a = near(p);
    const Rng r{a.lo, a.end < 0 ? a.hi : min<i128>(a.hi, a.end - n)};
    if (r.hi < r.lo || r.hi - r.lo > most_bytes || !grow(o, i64(r.hi) + n)) return blur(p.obj, 0, o.size < 0 ? most_bytes : o.size, v.from);
    if (v.zero() && (n == 1 || n == 4)) {
        // the end of a text of unknown length: what was read before it stays, and one of these is the end
        i64 lo = i64(r.lo), k = lo;
        while (k > 0 && (o.s[usize(k - 1)] == BInput || o.s[usize(k - 1)] == BUndef)) --k;
        bool whole = true, input = false;
        for (i64 j = k; j < i64(r.hi) + n; ++j) whole &= o.s[usize(j)] != BSide && o.s[usize(j)] != BSideOn, input |= o.s[usize(j)] == BInput || o.s[usize(j)] == BInputZ;
        if (whole && input) {
            for (i64 j = lo; j < i64(r.hi) + n; ++j) o.s[usize(j)] = BInputZ;
            return;
        }
    }
    blur(p.obj, i64(r.lo), i64(r.hi - r.lo) + n, v.from);
}

void Exec::copy_agg(const Val& d, const Val& s, i64 n, const Expr* e) {
    if (!n) return;
    Val len = Val::num(n);
    if (s.k == VK::Unk && (s.nul || s.res)) usable(s, Acc::Read, e);
    if (d.k == VK::Unk && (d.nul || d.res)) usable(d, Acc::Write, e);
    if (halt != Halt::No) return;
    if (u32 id = s.k == VK::Unk ? behind(s) : 0) return copy_agg(d, Val::ptr(id, s.i + ahead), n, e);
    bool ok = s.k == VK::Ptr ? region(s, len, Acc::Read, e) : (s.k == VK::Unk ? false : usable(s, Acc::Read, e));
    if (d.k == VK::Unk) {
        u32 id = behind(d);
        wild(nullptr, id), look_through(s), escapes(s);
        if (id) copy_agg(Val::ptr(id, d.i + ahead), s, n, e);
        return;
    }
    if (!region(d, len, Acc::Write, e)) return look_through(s), escapes(s);
    i64 at, from;
    Obj* to = target(d, &at);
    if (!to) return look_through(s), escapes(s), scatter(d.obj), blur_near(d, n, 0);
    if (ok && target(s, &from)) copy(d.obj, at, s.obj, from, n);
    else blur(d.obj, at, n, s.from);
    if (s.tied) tie(d.obj, s.tied);
}

// ---- strings --------------------------------------------------------------------------------------------------------
// w is the size of a character: 1 for char, 4 for wchar_t

// Whether a character was a number before, that is more than a character read from somewhere
bool Exec::was_number(const Val& v) const {
    const Sym* s = v.sym ? &syms[v.sym] : nullptr;
    while (s && s->op == SOp::Convert && s->x.sym) s = &syms[s->x.sym];
    return s && s->ty && s->ty->size > 1 && (s->r.lo < -1 || s->r.hi > 255);
}

static Val byte_of(const Val& p) {
    Val v = Val::num(p.i);
    return v.sym = p.sym, v.mul = p.mul, v;
}

// How many characters p is after the byte `at` of the same object
Val Exec::chars_between(const Val& at, const Val& p, u32 w) {
    Val d = byte_of(p);
    if (at.sym && !(d.sym == at.sym && d.mul == at.mul)) d = arith(ExprKind::Sub, d, at, Types::long_type, &nowhere);
    else if (d.i -= at.i; at.sym) d.sym = 0, d.mul = 0;
    if (w > 1 && d.k == VK::Int && (d.i % w || d.mul % w)) return {};
    return d.i /= w, d.mul /= w, d;
}

Vec<Exec::Len> Exec::texts_in(const Val& p) const {
    Vec<Len> r;
    if (p.k == VK::Ptr)
        for (const Len& l : lens)
            if (l.obj == p.obj && l.ver == obj(p.obj).ver) r.push_back(l);
    return r;
}

void Exec::text_is(const Val& p, u32 w, const Val& v, Len::How how) {
    if (p.k != VK::Ptr || v.k != VK::Int) return;
    constexpr usize most = 32;
    if (lens.size() >= most) std::erase_if(lens, [&](const Len& l) { return l.ver != obj(l.obj).ver || obj(l.obj).freed || obj(l.obj).ended; });
    if (lens.size() >= most) lens.erase(lens.begin());
    lens.push_back({p.obj, obj(p.obj).ver, w, byte_of(p), v, how});
}

// From p on there is another text now. was: what was known before of the texts in this object. Those that begin before p, and
// have not ended there, end with it
void Exec::text_goes(const Val& p, u32 w, const Val& v, Len::How how, const Vec<Len>& was) {
    if (p.k != VK::Ptr || v.k != VK::Int) return;
    const u32 ver = obj(p.obj).ver;
    bool any = false;
    for (Len l : was) {
        if (l.width != w || l.v.k != VK::Int) continue;
        const Val d = chars_between(l.at, p, w);
        if (d.k != VK::Int) continue;
        const Rng at = range(d, Types::long_type), left = gap(l.v, d);
        l.ver = ver;
        if (at.hi < 0 || (l.how != Len::Least && left.hi < 0)) {  // it is somewhere else
            lens.push_back(l);
        } else if (at.lo >= 0 && left.lo >= 0 && l.how != Len::Most) {
            // one character is another one now, or a zero cuts it in two
            if (how == Len::Least && v.cint() && left.lo >= v.i) { lens.push_back(l); continue; }
            if (how == Len::Exactly && v.zero() && l.how == Len::Exactly && left.lo > 0) {
                Val rest = p;
                rest.i += w;
                Val more = arith(ExprKind::Sub, l.v, d, Types::ulong_type, &nowhere);
                if (more = arith(ExprKind::Sub, more, Val::num(1), Types::ulong_type, &nowhere); more.k == VK::Int) text_is(rest, w, more, Len::Exactly);
            }
            l.v = arith(ExprKind::Add, d, v, Types::ulong_type, &nowhere), l.how = how, any = true;
            if (l.v.k == VK::Int) lens.push_back(l);
        }
    }
    if (any) return;
    if (!p.sym || !v.zero() || how != Len::Exactly) return text_is(p, w, v, how);
    // buf[n] = 0: the text in buf has at most n characters
    Val n = Val::num(0);
    n.sym = p.sym, n.mul = p.mul;
    if (p.mul % w == 0 && range(n, Types::long_type).lo >= 0) n.mul /= w, text_is(Val::ptr(p.obj, p.i), w, n, Len::Most);
}

// How long the text at p is, as far as that follows from what is known of the one that it is a part of
Val Exec::text_len(const Val& p, u32 w) {
    if (p.k != VK::Ptr) return {};
    for (usize k = lens.size(); k-- > 0;) {
        const Len l = lens[k];
        if (l.obj != p.obj || l.ver != obj(p.obj).ver || l.width != w || l.how != Len::Exactly || l.v.k != VK::Int) continue;
        const Val d = chars_between(l.at, p, w);
        if (d.zero()) return l.v;
        if (d.k == VK::Int && range(d, Types::long_type).lo >= 0 && gap(l.v, d).lo >= 0) return arith(ExprKind::Sub, l.v, d, Types::ulong_type, &nowhere);
    }
    return {};
}

// c was read at p: it is zero where a text ends, and nowhere before that
void Exec::char_of(const Val& c, const Val& p, const Type* t) {
    if (p.k != VK::Ptr || c.k != VK::Int || !c.sym || c.mul != 1 || c.i || syms[c.sym].in_text) return;
    CharAt r{p.obj, obj(p.obj).ver, t->size, c.sym, byte_of(p)};
    for (usize k = lens.size(); k-- > 0 && !r.ends;) {
        const Len l = lens[k];
        if (l.obj != r.obj || l.ver != r.ver || l.width != r.width || l.v.k != VK::Int) continue;
        const Val d = chars_between(l.at, p, l.width);
        if (d.k != VK::Int || range(d, Types::long_type).lo < 0) continue;
        const Rng left = gap(l.v, d);
        if (left.lo > 0 && l.how != Len::Most) return void(exclude(c, t, 0));
        if (left.lo >= 0 && l.how != Len::Least && r.at.k != VK::Int) r.at = d, r.len = l.v, r.ends = l.how == Len::Exactly;
    }
    if (r.at.k == VK::Int) syms[c.sym].in_text = u32(chars.size()), chars.push_back(r);
}

// sym says whether this character is somewhere in the text at p
void Exec::searched(const Val& p, u32 w, i64 wanted, u32 sym) {
    if (p.k != VK::Ptr) return;
    CharAt r{p.obj, obj(p.obj).ver, w, sym, byte_of(p)};
    r.wanted = wanted, syms[sym].in_text = u32(chars.size()), chars.push_back(r);
    for (usize k = 1; k + 1 < chars.size(); ++k)
        if (chars[k].wanted == wanted && before(Val::of_sym(chars[k].sym)).lo == 1) char_seen(chars[k].sym, 0);
        else if (chars[k].wanted < 0 && syms[chars[k].sym].r.one()) char_seen(chars[k].sym, 0);
}

// The text at p has all of these characters that are no letters or digits, if that is so
void Exec::contains(const Val& p, u32 w, const String& marks, const Val& when) {
    if (p.k != VK::Ptr || when.k != VK::Int || when.zero()) return;
    for (usize k = 0; k < marks.size(); ++k) {
        if (std::isalnum(u8(marks[k])) || marks.find(marks[k]) != k) continue;
        CharAt r{p.obj, obj(p.obj).ver, w, when.sym, byte_of(p)};
        if (!when.sym) r.sym = new_sym({1, 1}, Types::int_type, 0, false, {});
        r.wanted = marks[k], syms[r.sym].in_text = u32(chars.size()), chars.push_back(r);
    }
}

bool Exec::char_seen(u32 id, int depth) {
    const CharAt c = chars[syms[id].in_text];
    const Rng r = syms[id].op == SOp::Cmp ? before(Val::of_sym(id)) : syms[id].r;
    if (depth > 10 || (c.wanted >= 0 && !r.one())) return true;
    auto same_text = [&](const CharAt& o) { return o.sym != id && o.obj == c.obj && o.ver == c.ver && o.width == c.width; };
    if (c.wanted >= 0 && !r.hi)  // it is nowhere from there on
        return !any_of(chars, [&](const CharAt& o) { return same_text(o) && syms[o.sym].r.one() && syms[o.sym].r.lo == (o.wanted < 0 ? c.wanted : o.wanted == c.wanted ? 1 : -1) && gap(o.pos, c.pos).lo >= 0; });
    const i128 is = c.wanted >= 0 ? c.wanted : r.one() ? r.lo : 0;
    if (is)
        for (usize k = 1; k < chars.size(); ++k)  // and so it is found by whoever looks for it
            if (const CharAt o = chars[k]; o.wanted == is && same_text(o) && gap(c.pos, o.pos).lo >= 0 && !narrow(o.sym, 1, 1, depth + 1)) return false;
    if (c.wanted >= 0) return true;
    if (r.one() && !r.lo) return !c.ends || at_most(c.len, c.at, 0, depth);
    return r.has(0) && !syms[id].not0 ? true : at_most(c.at, c.len, 1, depth);
}

Val Exec::length(const Val& where, u32 w, const Expr* e, const char* what, i64 most) {
    const Val p = located(where);
    if (p.k == VK::Ptr && where.k == VK::Unk) {
        if (!usable(where, Acc::Read, e, what)) {
            if (halt != Halt::No) return Val::unk();
        }
        Val v = text_len(p, w);
        if (v.k == VK::Int || most != INT64_MAX) return v.k == VK::Int ? v : fresh(Types::ulong_type, where.from, false, e ? e->loc : SrcLoc{}, 0, most);
        v = fresh(Types::ulong_type, where.from, false, e ? e->loc : SrcLoc{}, 0, i128{1} << 47);
        return syms[v.sym].op = SOp::Length, text_is(p, w, v, Len::Exactly), v;
    }
    const Type* t = Types::ulong_type;
    SrcLoc loc = e ? e->loc : SrcLoc{};
    // Linux takes no longer one as an argument or in the environment
    const auto longest = [](Src from) { return from & (FromArgs | FromEnv) && !(from & (FromFile | FromWire)) ? (i128{1} << 17) - 1 : i128{1} << 47; };
    if (p.k != VK::Ptr) {
        usable(p, Acc::Read, e, what);
        if (p.k != VK::Unk) return Val::unk(p.from);
        Val v = fresh(t, p.from, false, loc, 0, longest(p.from));
        syms[v.sym].op = SOp::Length;
        return v;
    }
    if (!usable(p, Acc::Read, e, what)) return Val::unk();
    if (const Val v = text_len(p, w); v.k == VK::Int && (most == INT64_MAX || range(v, t).hi < most)) return v;
    i64 at;
    Obj* o = target(p, &at);
    if (!o) {
        Rng r = offset(p);
        const Obj& q = obj(p.obj);
        if (q.size >= 0 && r.lo >= 0 && r.hi >= q.size && syms[p.sym].wide.hi) region(p, Val::num(w), Acc::Read, e, what);
        return Val::unk(p.from);
    }
    if (o->opaque) {
        Val v = fresh(t, o->fill_from, o->endless, loc, 0, longest(o->fill_from));
        syms[v.sym].op = SOp::Length;
        if (most == INT64_MAX) text_is(p, w, v, Len::Exactly);
        return v;
    }
    if (o->scalar) spill(*o);
    On on(*this, p.origin, rather(rests_on(p), o->tied));
    i64 first = -1, early = -1;
    auto done = [&](Val v) {
        if (most != INT64_MAX) return v;
        for (const Len& l : texts_in(p))
            if (l.width == w && l.how == Len::Most && !l.at.sym && l.at.i == at) at_most(v, l.v);
        return text_is(p, w, v, Len::Exactly), v;
    };
    auto between = [&](i64 lo, i64 hi) {
        Val v = fresh(t, Src(FromInput | (o->endless ? o->fill_from : 0)), true, loc, lo, hi);
        if (v.sym) syms[v.sym].op = SOp::Length;
        return done(v);
    };
    if (at < 0) return region(p, Val::num(w), Acc::Read, e, what), Val::unk();
    for (i64 k = 0;; ++k) {
        if (k >= most) return first < 0 ? Val::num(most) : between(first, most);
        i64 q = at + k * w;
        if (o->size >= 0 && q + w > o->size) {
            Notes notes;
            loc = blame(o->since, loc, notes);
            report(126, loc, (what ? "'" + String(what) + "' " : String("this ")) + (first < 0 ? "reads" : "can read") + " past the end of " + name(p)
                                 + ": the text in it has no terminating zero", std::move(notes));
            return Val::unk(first < 0 ? 0 : FromInput);
        }
        if (q > most_bytes) return Val::unk();
        if (q >= i64(o->s.size()) && o->fill == BInput) {  // it goes on like this to the end
            if (first < 0) first = k;
            if (o->size < 0 && most == INT64_MAX) return Val::unk();
            k = min(most, o->size < 0 ? most : (o->size - at) / w) - 1;
            continue;
        }
        if (!(k & 15)) ++steps;
        if (!grow(*o, q + w)) return Val::unk();
        u8 st = o->s[usize(q)];
        for (u32 j = 1; j < w; ++j)
            if (o->s[usize(q + j)] != st && !(st == BSide && o->s[usize(q + j)] == BSideOn)) st = BUnk;
        if (st == BKnown) {
            u32 c = 0;
            std::memcpy(&c, o->b.data() + q, w);
            if (!c) return first < 0 ? done(Val::num(k)) : between(first, k);
            if (early >= 0) {
                Notes notes;
                loc = blame(o->since, loc, notes);
                report(464, loc, "the text in " + name(p) + " can end after " + num_text(early) + " characters: the next one is a number from outside, which can be 0", std::move(notes));
                early = -1;
            }
        } else if (st == BInput) {
            if (first < 0) first = k;
        } else if (st == BInputZ) {
            if (first < 0) first = k;
            i64 z = q;
            while (z + w < i64(o->s.size()) && o->s[usize(z + w)] == BInputZ) z += w;
            if (z + w >= i64(o->s.size()) && o->fill == BInputZ) z = max(z, (o->endless ? i64(longest(o->fill_from)) : o->size < 0 ? most_bytes : o->size) - w);
            return between(first, (z - at) / w);
        } else if (st == BSide) {
            Val v = read(p.obj, q, w == 1 ? Types::char_type : Types::int_type, e);
            if (v.k != VK::Int) return Val::unk(v.from);
            if (possible(v, w == 1 ? Types::char_type : Types::int_type, 0)) {
                if (!(v.from & FromInput)) return Val::unk(v.from);
                if (first < 0) first = k, early = was_number(v) ? k : -1;
            }
        } else if (st == BUndef) {
            if (k) {
                On on(*this, ground.origin, rather(ground.tied, o->partly));
                Notes notes;
                loc = blame(o->since, loc, notes);
                report(126, loc, (what ? "'" + String(what) + "' " : String("this ")) + "reads past the end of the text in " + name(p)
                                     + ": it has no terminating zero, and nothing was written after it", std::move(notes));
                return Val::unk();
            }
            Val v = read(p.obj, q, w == 1 ? Types::char_type : Types::int_type, e);
            v.tied = rather(v.tied, ground.tied);
            use(v, e);
            return Val::unk();
        } else {
            // it ends somewhere in the array that it is in
            return o->size < 0 ? Val::unk(o->fill_from) : done(fresh(t, o->fill_from, false, loc, first < 0 ? k : first, max<i64>(min(most, (o->size - at) / w - 1), k)));
        }
    }
}

// The same when no more than n characters are looked at, whatever n is
Val Exec::length_up_to(const Val& p, u32 w, const Val& n, const Expr* e, const char* what) {
    const Rng all = n.k == VK::Int ? range(n, Types::ulong_type) : Rng{0, INT64_MAX}, most = meet(all, {0, INT64_MAX});
    if (most.lo >= most.hi) return length(p, w, e, what, i64(min<i128>(most.lo, INT64_MAX)));
    const Val sure = most.lo ? length(p, w, e, what, i64(most.lo)) : Val::num(0);
    if (halt != Halt::No || sure.k != VK::Int || range(sure, Types::ulong_type).hi < most.lo) return sure;
    const Val v = fresh(Types::ulong_type, text_from(p, w), false, e ? e->loc : SrcLoc{}, range(sure, Types::ulong_type).lo, most.hi);
    String text;
    if (all.lo >= 0) at_most(v, n);
    at_most(v, text_len(located(p), w));
    if (constant_text(p, text, w)) limit(v, Types::ulong_type, 0, i64(text.size()));
    return v;
}

bool Exec::begins(const Val& p, StringView with) {
    i64 at;
    const Obj* o = target(p, &at);
    if (!o || o->scalar || o->opaque || at < 0 || usize(at) + with.size() > o->s.size()) return false;
    for (usize k = 0; k < with.size(); ++k)
        if (o->s[usize(at) + k] != BKnown || o->b[usize(at) + k] != u8(with[k])) return false;
    return true;
}

bool Exec::constant_text(const Val& p, String& out, u32 w) {
    i64 at;
    if (p.k != VK::Ptr) return false;
    Obj* o = target(p, &at);
    if (!o || o->opaque || o->scalar || at < 0 || o->freed) return false;
    out.clear();
    for (i64 q = at; q + w <= (o->size < 0 ? i64(o->b.size()) : o->size) && q < at + 100000; q += w) {
        u32 c = 0;
        if (grow(*o, q + w)) {
            for (u32 j = 0; j < w; ++j)
                if (o->s[usize(q + j)] != BKnown) return false;
            std::memcpy(&c, o->b.data() + q, w);
        } else if (o->fill != BKnown) {
            return false;
        }
        if (!c) return true;
        out += c < 128 ? char(c) : '?';
    }
    return false;
}

// Wide text that is passed for plain text ends after its first character on a little-endian machine. What was meant is
// the whole of it
u32 Exec::text_width(const Val& p, u32 w) {
    i64 at;
    Obj* o = target(p, &at);
    if (w != 1 || !o || o->opaque || o->scalar || at < 0 || at % 4 || !grow(*o, at + 8) || i64(o->s.size()) < at + 8) return w;
    const u8 *s = o->s.data() + at, *b = o->b.data() + at;
    for (int k = 1; k < 4; ++k)
        if (s[k] != BKnown || b[k]) return w;
    return s[0] == BKnown && b[0] && ((s[4] == BKnown && b[4] && s[5] == BKnown && !b[5]) || s[4] == BInput || s[4] == BInputZ) ? 4 : w;
}

Src Exec::text_from(const Val& p, u32 w) {
    if (p.k != VK::Ptr) return p.from;
    Src from = p.from;
    i64 at;
    Obj* o = target(p, &at);
    if (!o || o->scalar) return from;
    if (o->opaque) return from | o->fill_from;
    w = text_width(p, w);
    // the bytes that are followed, and one that stands for the rest
    i64 all = i64(o->s.size());
    for (i64 q = max<i64>(at, 0); q <= all; q = q < all ? min<i64>(q + w, all) : all + 1) {
        if (q == all && o->size >= 0 && q >= o->size) break;
        u8 st = q < all ? o->s[usize(q)] : o->fill;
        if (st == BInput || st == BInputZ) return from | FromInput | (o->fill_from & of_text);
        if (st == BSide) {
            u32 k = 0;
            if (q + w <= all) std::memcpy(&k, o->b.data() + q, w);
            if (k < o->side.size()) from |= o->side[k].v.from;
        } else if (st == BUnk) {
            from |= o->fill_from;
        } else if (st == BKnown && q + w <= all) {
            u32 c = 0;
            std::memcpy(&c, o->b.data() + q, w);
            if (!c) break;
        } else {
            break;
        }
    }
    return from;
}

// Whether whoever gives the input can choose the characters in there, and the program has not looked at any of them. One that it took
// out of the input by itself is not enough
bool Exec::chosen_text(const Val& p, u32 w) {
    i64 at;
    Obj* o = target(p, &at);
    if (!o || o->scalar || at < 0) return text_from(p, w) & FromInput;
    if (o->opaque) return o->fill_from & FromInput;
    bool any = false;
    for (i64 q = at; q < i64(o->s.size()); q += w) {
        const u8 st = o->s[usize(q)];
        if (st == BSide || st == BUndef || (st == BKnown && !o->b[usize(q)])) return any && st != BSide;
        any |= st == BInput || st == BInputZ;
    }
    return any || o->fill == BInput || o->fill == BInputZ;
}

// The characters of a text and its end go from s to d. Whether there is room was checked before
void Exec::copy_text(const Val& d, const Val& s, const Val& len, u32 w, const Expr*) {
    i64 to, from;
    Obj* o = target(d, &to);
    if (!o) {
        if (d.k != VK::Ptr) return;
        // wherever it begins, it ends in there
        const Near a = near(d);
        const Rng n = len.k == VK::Int ? range(len, Types::ulong_type) : Rng{0, most_bytes};
        const i128 end = a.end < 0 ? most_bytes : a.end;
        const Src f = text_from(s, w) | d.from;
        if (obj(d.obj).scalar || a.lo >= end) return blur(d.obj, 0, i64(end), f);
        const i64 much = i64(min(end - a.lo, a.hi - a.lo + (n.hi + 1) * w));
        return f & FromInput ? input_text(Val::ptr(d.obj, i64(a.lo)), much, w, f) : blur(d.obj, i64(a.lo), much, f);
    }
    i64 room = o->size < 0 ? most_bytes : o->size - to;
    if (len.k != VK::Int || s.k != VK::Ptr || !target(s, &from)) {
        Src f = text_from(s, w);
        if (f & FromInput) return input_text(d, room, w, f);
        return blur(d.obj, to, room, f);
    }
    const Rng l = range(len, Types::ulong_type);
    i64 n = min<i128>(room, (l.hi + 1) * w);
    copy(d.obj, to, s.obj, from, n);
    if (!l.one()) {
        // it ends somewhere in here
        turn(obj(d.obj), to, n, BInput, BUndef, BInputZ);
    }
    if (n == (l.hi + 1) * w && !(l.lo < l.hi && state(obj(d.obj), to + n - w) == BInputZ)) set_state(obj(d.obj), to + n - w, w, BKnown);  // whatever is known about the place that it comes from
}

void Exec::input_text(const Val& p, i64 n, u32, Src from, i64) {
    i64 at;
    Obj* o = target(p, &at);
    if (!o) {
        if (p.k == VK::Ptr) blur_near(p, n, from);
        return;
    }
    changed(*o);
    if (o->opaque) return void(o->fill_from |= from);
    if (o->size >= 0) n = min(n, o->size - at);
    if (n <= 0) return;
    o->fill_from |= from;
    set_state(*o, at, n, BInputZ);
}

// ---- giving memory back ---------------------------------------------------------------------------------------------

void Exec::release(const Val& p, How how, const Expr* e) {
    SrcLoc at = user_loc(e->loc);
    const char* call = how == How::Malloc ? "free" : how == How::New ? "delete" : "delete[]";
    if (p.k == VK::Undef) {
        Val v = p;
        use(v, e);
        return;
    }
    if (p.k == VK::Int) {
        if (p.cint() && p.i && lib()) return end_way();  // the library knows better: this way does not exist
        if (p.cint() && p.i) report(590, at, String("'") + call + "' of an address that was never allocated");
        return;
    }
    if (p.k == VK::Unk && !(p.nul && !syms[p.nul].r.hi)) {
        for (u32 s : {p.nul, p.res})
            if (const Sym::Gone& g = syms[s].gone; s && g.at.line) {
                On on(*this, g.origin, rather(rests_on(p), g.tied));
                report(415, at, String("'") + call + "' of memory that was given back already", {{g.at, "the first time was here"}});
                return;
            }
        for (u32 s : {p.nul, p.res})
            if (s && s != never_null) syms[s].gone = {at, steps, epoch, rather(rests_on(p), tied())};
#ifdef FTL_CHECK_DUMP
        if (const char* v = std::getenv("VTRACE"); v && *v == '2')
            std::fprintf(stderr, "~~~ way %d: gives back what symbol %u and %u lead to, at %s, epoch %u\n", ways, p.nul, p.res, diag_where(at).c_str(), epoch);
#endif
    }
    if (p.k != VK::Ptr) return;
    if (p.nul && syms[p.nul].r.hi == 0) return;
    Obj& o = obj(p.obj);
    if (o.kind == OK::Other || o.kind == OK::Stream) return;
    On about_p = about(p);
    if (o.kind != OK::Heap) {
        report(590, at, String("'") + call + "' of " + name(p) + ", which was not allocated on the heap",
               o.made.line ? Vec<Pair<SrcLoc, String>>{{o.made, "it is declared here"}} : Vec<Pair<SrcLoc, String>>{});
        return;
    }
    if (o.freed) {
        On on(*this, o.gone_origin, end_tied(o));
        report(415, at, String("'") + call + "' of memory that was given back already", {{o.gone, "the first time was here"}, {o.made, "it was allocated here"}});
        return;
    }
    Rng off = offset(p);
    if (o.shared && lib()) {
        // the library gives back in its own way what it allocated itself
    } else if (o.how != how && o.how != How::None && !(cleanup_in && cleanup_in == frames.size())
               && !interner().name(frames.back().f->name).starts_with("operator delete")) {  // the program's own one knows what its operator new does
        const char* made = o.how == How::Malloc ? "malloc" : o.how == How::New ? "new" : "new[]";
        const char* need = o.how == How::Malloc ? "free" : o.how == How::New ? "delete" : "delete[]";
        report(762, at, String("'") + call + "' of memory that came from '" + made + "', which needs '" + need + "'", {{o.made, "it was allocated here"}});
    } else if ((off.lo > 0 || off.hi < 0) && !lib()) {
        report(761, at, String("'") + call + "' of a pointer that is " + (off.lo > 0 ? size_text(off.lo) + " after" : size_text(-off.hi) + " before")
                            + " the start of its memory", {{o.made, "it was allocated here"}});
    }
    if (o.fill_from & FromSecret) left_behind(p.obj, 244, at, "when it is given back");
    o.freed = true;
    o.gone = at, o.since = steps, o.gone_origin = epoch, o.gone_tied = rather(rests_on(p), tied());
#ifdef FTL_CHECK_DUMP
    if (const char* v = std::getenv("VTRACE"); v && *v == '2') {
        std::fprintf(stderr, "~~~ way %d: gives back object %u from %s, at epoch %u; open guesses:", ways, p.obj, diag_where(o.made).c_str(), epoch);
        for (const Guess& g : guesses) std::fprintf(stderr, " %u", g.at);
        std::fputs("\n", stderr);
        for (const Frame& f : frames) std::fprintf(stderr, "    in %s, called at %s\n", String(interner().name(f.f->name)).c_str(), f.call ? diag_where(f.call->loc).c_str() : "-");
    }
#endif
    given_back.insert(place(o.made));
    --heap_live;
}

}
