// MIT License, see LICENSE
// Copyright (c) 2026 Rysana, Inc.
//
// A program that is compiled at once has a number for each class with virtual functions, for each type that is thrown and for
// each class whose objects are in a std::function, and what depends on them is a switch. In a C++ file that is compiled by itself
// (sema_separate.cpp) the address of a record takes the place of the number (rt/runtime/pieces.c has the functions that read them).

#include "front/parser_impl.h"

namespace Ftl {

// The record of a class with virtual functions lists them, as other compilers do it. An object with several bases has several
// numbers. The record of each lists the functions of the largest part of the object that has its number there. They get the
// address of that word as `this`.
static const BaseSpec* number_base(const StructDef* sd) {      // the base that has the same word
    for (const BaseSpec& b : sd->bases)
        if (b.ty->sd->polymorphic && !b.is_virtual) return &b;
    return nullptr;
}
static u32 number_depth(const StructDef* sd) {
    u32 n = 0;
    for (const BaseSpec* b = number_base(sd); b; b = number_base(b->ty->sd)) ++n;
    return n;
}
constexpr u32 record_size = 8, record_release = 32, record_destroy = 40, record_slots = 48;

Expr* Parser::class_number(Type* cls, u32 word) {
    if (!separate || !cxx()) return int_lit(word_class_id(cls, word), int_type);
    Vec<u32>& known = records_of_[cls->sd];
    auto it = find_if(known, [&](u32 k) { return class_records_[k].word == word; });
    u32 k = u32(class_records_.size());
    if (it != known.end()) {
        k = *it;
    } else {
        Var* g = new_global("__ftl_class." + String(interner().name(cls->sd->name)) + "." + std::to_string(k), array(long_type, 1));
        class_records_.push_back({cls, word, g});
        known.push_back(k);
    }
    Expr* e = int_lit(i64(Program::class_number_base + k), int_type);
    e->var = class_records_[k].var;
    return e;
}

i64 Parser::class_of_number(i64 number) {
    const u64 k = u64(number) - Program::class_number_base;
    return k < class_records_.size() ? word_class_id(class_records_[k].cls, class_records_[k].word) : number;
}

// Whether a dynamic_cast to `to` works for the part `from` at `at` of an object of class `c`, and where it leads
bool Parser::cast_reaches(Type* c, Type* from, u32 at, Type* to, u32* to_at) {
    if (c->sd->poly_repeat) return subobject_downcast(c, from, at, to, to_at);
    *to_at = 0;
    if (c->sd != to->sd && !is_base_of(to, c, to_at)) return false;
    const bool down = from->sd != to->sd && is_base_of(from, to, nullptr);
    if (c->sd != to->sd && (base_subobjects(to, c) != 1 || (!down && !public_base(to, c)))) return false;
    return c->sd == from->sd || public_base(from, down ? to : c);
}

// A function that changes `this` from the address of the word to that of the class which has the virtual function, and the
// object that this returns to the part of it that the callers of `f` know
Func* Parser::slot_thunk(const ClassRecord& r, Type* root, Func* f, Func* impl, u32 io) {
    SrcLoc loc = impl->loc;
    Func* d = virtual_shell(f, ".at" + std::to_string(r.word));
    generated_fns_.insert(d);
    Override in_d(fn_, d);
    Var* self = d->params[f->hidden - 1];
    self->ty = ptr(root);
    Expr* to = rebase(r.cls, root, self, r.word, io, loc);
    if (!to) to = bin(ExprKind::Add, long_type, cast(var_node(self, self->ty, loc), long_type), int_lit(i64(io) - i64(r.word), long_type));
    const bool sret = f->ty->base->is_aggregate();
    Expr* c = mk(ExprKind::Call, sret ? void_type : impl->ty->base, loc);
    c->fn = impl;
    for (Var* p : d->params) c->args().push_back(p == self ? cast(to, ptr(impl->cls)) : var_node(p, p->ty, loc));
    if (sret || impl->ty->base->kind == TypeKind::Void) d->body = block_of({expr_stmt(c, loc), return_of(nullptr, loc)}, loc);
    else d->body = block_of({return_of(covariant_return(c, f->ty->base, loc), loc)}, loc);
    return d;
}

void Parser::make_class_record(const ClassRecord& r) {
    Type* c = r.cls;
    StructDef* sd = c->sd;
    SrcLoc loc{};
    Vec<Type*> chain;           // the parts of the object that have the word, beginning with the largest
    for (auto& [t, at] : poly_subobjects(c))
        if (at + t->sd->cid_offset == r.word && (chain.empty() || number_depth(t->sd) > number_depth(chain[0]->sd))) chain = {t};
    if (chain.empty()) separate_impossible("a class whose bases are not where they should be");
    while (const BaseSpec* b = number_base(chain.back()->sd)) chain.push_back(b->ty);
    if (chain.size() > 32) separate_impossible("a class with more than 32 bases in a row");

    Vec<i64> words(record_slots / 8, 0);
    Vec<Var::Reloc> relocs;
    auto number = [&](Func* f) {
        use(f);
        return func_id(f, f->ty);
    };
    relocs.push_back({0, -1, typeid_var(c, nullptr, loc), 0});
    words[record_size / 8] = c->size;
    words[2] = vbase_at(c, r.word) ? -1 : i64(r.word);
    auto same_address = [&](Type* from, Type* to) {     // of what an overriding function returns and what the overridden one does
        u32 off = 0;
        return (from->kind != TypeKind::Ptr && from->kind != TypeKind::Ref) || !from->base->is_struct() || !to->base->is_struct()
            || from->base->sd == to->base->sd || !is_base_of(to->base, from->base, &off) || (!off && !vbase_at(from->base, 0));
    };
    bool dies = false;          // with a virtual destructor
    for (usize j = 0; j < chain[0]->sd->vtable.size(); ++j) {
        Func* f = chain[0]->sd->vtable[j];
        dies |= f->method == S_dtor;
        u32 io = 0;
        Func* impl = sd->poly_repeat ? subobject_overrider(c, r.word - f->cls->sd->cid_offset, f, &io) : final_overrider(c, f);
        if (!sd->poly_repeat && sd != impl->cls->sd) is_base_of(impl->cls, c, &io);
        if (impl->is_pure) {
            words.push_back(number(rt("__ftl_pure_virtual")));
            continue;
        }
        use(impl);
        for (Type* t : chain)
            if (j < t->sd->vtable.size() && !same_address(f->ty->base, t->sd->vtable[j]->ty->base))
                separate_impossible("a virtual function that returns different parts of an object in classes that share a place for it");
        const bool moved = io != r.word || vbase_at(c, r.word) != vbase_at(c, io) || !same_address(impl->ty->base, f->ty->base);
        words.push_back(number(moved ? slot_thunk(r, chain.back(), f, impl, io) : impl));
    }

    if (dies && alloc_ops_) {
        Type* tag = nullptr;
        Vec<Func*> own;
        collect_methods(c, interner().intern("operator delete"), own);
        if (Func* dd = destroying_delete_of(c, &tag)) {
            Func* f = internal_func(interner().intern(String(interner().name(sd->name)) + ".destroy"), void_type, {ptr(void_type)});
            Override in_f(fn_, f);
            Expr* obj = cast(var_node(f->params[0], f->params[0]->ty, loc), ptr(c));
            Type* want = dd->ty->params[0];
            if (want->is_ptr() && want->base->is_struct() && want->base->sd != sd) obj = upcast(obj, want->base);
            f->body = block_of({expr_stmt(destroying_call(dd, tag, c, obj, loc), loc)}, loc);
            words[record_destroy / 8] = number(f);
        } else if (!own.empty() || c->align > 16) {
            Func* f = internal_func(interner().intern(String(interner().name(sd->name)) + ".release"), void_type, {ptr(void_type), ulong_type});
            Override in_f(fn_, f);
            f->body = block_of({expr_stmt(class_release(c, var_node(f->params[0], f->params[0]->ty, loc), var_node(f->params[1], ulong_type, loc), false, false, loc), loc)}, loc);
            words[record_release / 8] = number(f);
        }
    }

    // The ways of dynamic_cast
    relocs.push_back({24, -1, r.var, i64(words.size() * 8)});
    Vec<Type*> parts{c};
    auto collect = [&](auto& self, const StructDef* of) -> void {
        for (const BaseSpec& b : of->bases) {
            if (none_of(parts, [&](const Type* t) { return t->sd == b.ty->sd; })) parts.push_back(b.ty);
            self(self, b.ty->sd);
        }
    };
    collect(collect, sd);
    const VBase* here = vbase_at(c, r.word);
    for (Type* t : parts) {
        struct Way {
            i64 by;
            u32 how, from;
        };
        Vec<Way> ways;
        for (usize k = 0; k < chain.size(); ++k) {
            u32 to = 0;
            if (!cast_reaches(c, chain[k], r.word - chain[k]->sd->cid_offset, t, &to)) continue;
            const VBase* there = vbase_at(c, to);
            Way w{i64(to) - i64(r.word), 0, 0};
            if (here != there) w = {i64(to) - (there ? i64(there->offset) : 0), there ? there->ptr_offset + 2 : 1, 0};
            auto it = find_if(ways, [&](const Way& x) { return x.by == w.by && x.how == w.how; });
            if (it == ways.end()) it = ways.insert(ways.end(), w);
            it->from |= u32{1} << (chain.size() - 1 - k);
        }
        for (const Way& w : ways) {
            relocs.push_back({u32(words.size() * 8), -1, typeid_var(t, nullptr, loc), 0});
            words.insert(words.end(), {0, w.by, i64(u64(w.how) << 32 | w.from)});
        }
    }
    words.insert(words.end(), {0, 0, 0});

    Var* g = r.var;
    g->ty = array(long_type, words.size());
    g->data().resize(words.size() * 8);
    std::memcpy(g->data().data(), words.data(), words.size() * 8);
    g->relocs() = std::move(relocs);
    g->has_init = g->is_const = g->const_init = g->ro_image = true;
}

// The functions that find something by the number of an object's class
void Parser::finish_class_records() {
    SrcLoc loc{};
    for (; records_made_ < class_records_.size(); ++records_made_) make_class_record(ClassRecord(class_records_[records_made_]));
    auto as_record = [&](Expr* number) { return cast(cast(number, uint_type), long_type); };
    auto param = [&](Func* f, usize k) { return var_node(f->params[k], f->params[k]->ty, loc); };
    auto load = [&](Expr* record, i64 at, Type* t) {
        return un(ExprKind::Deref, t, cast(bin(ExprKind::Add, long_type, record, int_lit(at, long_type)), ptr(t)));
    };
    auto call_c = [&](const char* name, InitList<Expr*> args) {
        Func* f = rt(name);
        Vec<Expr*> to;
        for (Expr* a : args) to.push_back(cast(a, f->ty->params[to.size()]));
        return cast(call(f, std::move(to), loc), long_type);
    };
    auto returns = [&](Func* f, Expr* r) { f->body = block_of({return_of(r, loc)}, loc); };
    for (usize k = 0; k < dynamic_cast_offsets_.size(); ++k) {
        const DynamicCastOffset d = dynamic_cast_offsets_[k];
        if (d.f->body) continue;
        Override in_f(fn_, d.f);
        Expr* at = bin(ExprKind::Add, long_type, param(d.f, 1), int_lit(d.from->sd->cid_offset, long_type));
        if (!d.target) {
            returns(d.f, bin(ExprKind::Sub, long_type, call_c("__ftl_class_top", {as_record(param(d.f, 0)), at}), param(d.f, 1)));
            continue;
        }
        Var* to = new_temp(long_type, loc);
        Expr* found = call_c("__ftl_class_cast", {as_record(param(d.f, 0)), at, addr_of(var_ref(typeid_var(d.target, nullptr, loc), loc)),
                                                  int_lit(number_depth(d.from->sd), int_type)});
        returns(d.f, comma(assign(var_ref(to, loc), found),
                           cond_of({long_type, bin(ExprKind::Ne, int_type, var_ref(to, loc), int_lit(0, long_type)),
                                    bin(ExprKind::Sub, long_type, var_ref(to, loc), param(d.f, 1)), int_lit(LONG_MIN, long_type)}, loc)));
    }
    for (auto& [t, f] : dsize_funcs_)
        if (!f->body) returns(f, load(as_record(param(f, 0)), record_size, ulong_type));
    for (auto* tab : {&ddel_funcs_, &mdel_funcs_})
        for (auto& [t, f] : *tab) {
            if (f->body) continue;
            Override in_f(fn_, f);
            const bool destroy = tab == &ddel_funcs_;
            Var* own = new_temp(long_type, loc);
            Vec<Expr*> args{param(f, 1)};
            if (!destroy) args.push_back(param(f, 2));
            Type* fty = destroy ? func(void_type, {ptr(void_type)}, false) : func(void_type, {ptr(void_type), ulong_type}, false);
            Expr* r = call_dispatcher(dispatcher_for(fty, false), var_ref(own, loc), std::move(args), loc);
            returns(f, comma(assign(var_ref(own, loc), load(as_record(param(f, 0)), destroy ? record_destroy : record_release, long_type)),
                             cond_of({int_type, bin(ExprKind::Ne, int_type, var_ref(own, loc), int_lit(0, long_type)),
                                      comma(cast(r, void_type), int_lit(1, int_type)), int_lit(0, int_type)}, loc)));
        }
    if (dyn_typeid_ && !dyn_typeid_->body) returns(dyn_typeid_, load(as_record(param(dyn_typeid_, 0)), 0, dyn_typeid_->ty->base));

    // The virtual calls
    for (; dispatch_checked_ < dispatch_order_.size(); ++dispatch_checked_) {
        Func* f = dispatch_order_[dispatch_checked_];
        Func* d = dispatchers_[f];
        if (f->vslot < 0 || usize(f->vslot) >= f->cls->sd->vtable.size()) separate_impossible("a virtual function without a place in its class");
        Override in_d(fn_, d);
        d->strict_noexcept = f->is_noexcept;
        const u32 at = f->cls->sd->cid_offset;
        Var* self = d->params[f->hidden - 1];
        ThinVec<Type*> ps(f->ty->params.begin() + (f->hidden - 1), f->ty->params.end());
        Func* by = dispatcher_for(func(f->ty->base, std::move(ps), f->ty->variadic), false);
        const bool sret = f->ty->base->is_aggregate();
        Expr* c = mk(ExprKind::Call, sret ? void_type : f->ty->base, loc);
        c->fn = by;
        for (Var* p : d->params) {
            Expr* a = var_node(p, p->ty, loc);
            if (p == self && at) a = cast(bin(ExprKind::Add, long_type, cast(a, long_type), int_lit(at, long_type)), p->ty);
            c->args().push_back(a);
        }
        Expr* number = member(un(ExprKind::Deref, f->cls, var_node(self, self->ty, loc)), at, int_type);
        c->args().insert(c->args().begin() + by->fp_id, load(as_record(number), record_slots + 8 * f->vslot, long_type));
        if (sret || f->ty->base->kind == TypeKind::Void) d->body = block_of({expr_stmt(c, loc), return_of(nullptr, loc)}, loc);
        else d->body = block_of({return_of(c, loc)}, loc);
    }
}

// By what exc_type_ (`thrown`) or a handler knows a type: its number, or, if this is one of several pieces, an address
Expr* Parser::exc_type_number(Type* t, bool thrown, SrcLoc loc) {
    if (!separate) return int_lit(exc_type_id(t), int_type, loc);
    Var* g = nullptr;
    if (thrown) {
        const auto id = usize(exc_type_id(t));
        while (throw_records_.size() < id)
            throw_records_.push_back(new_global("__ftl_throw." + std::to_string(throw_records_.size()), array(long_type, 1)));
        g = throw_records_[id - 1];
    } else {
        g = typeid_var(Types::unqual(t), nullptr, loc);
    }
    auto [it, fresh] = exc_numbers_.try_emplace(g, u32(prog_.exc_numbers.size()));
    if (fresh) prog_.exc_numbers.push_back(g);
    Expr* e = int_lit(i64(Program::exc_number_base + it->second), int_type, loc);
    e->var = g;
    return e;
}

constexpr u32 throw_name = 8, throw_destroy = 16, throw_header = 24, throw_what = 32, throw_ways = 40;

// The record of a type that is thrown (rt/runtime/pieces.c) lists all types whose handlers catch it. Only the handlers know
// about pointers that catch a nullptr_t.
void Parser::make_throw_record(usize k) {
    Type* t = exc_types_[k];
    SrcLoc loc{};
    Vec<i64> words(throw_ways / 8, 0);
    Vec<Var::Reloc> relocs;
    Vec<Type*> listed;
    auto way = [&](Type* to, i64 how) {
        if (any_of(listed, [&](Type* x) { return type_key(x) == type_key(to); })) return;
        listed.push_back(to);
        relocs.push_back({u32(words.size() * 8), -1, typeid_var(to, nullptr, loc), 0});
        words.insert(words.end(), {0, how});
    };
    relocs.push_back({0, -1, typeid_var(t, nullptr, loc), 0});
    relocs.push_back({throw_name, i32(str_literal(exc_type_name(t), loc)->ival)});
    if (t->is_owning() || (t->is_struct() && full_dtor(t))) {
        Func* f = internal_func(interner().intern("__ftl_thrown_end." + std::to_string(k)), void_type, {ptr(void_type)});
        Override in_f(fn_, f);
        Override no_check(no_exc_check_, true);
        f->body = block_of({expr_stmt(destroy_any(deref(cast(var_node(f->params[0], f->params[0]->ty, loc), ptr(t)), loc)), loc)}, loc);
        use(f);
        words[throw_destroy / 8] = func_id(f, f->ty);
    }
    words[throw_header / 8] = exc_header_size(t);
    words[throw_what / 8] = -1;
    if (const Entry* we = hook_entry(HookId::lib_exc_what); we && we->kind == EntryKind::Func && t->is_struct()) {
        Type* xt = static_cast<Func*>(we->p)->ty->params[0]->base;
        if (u32 off = 0; t->sd == xt->sd || is_base_of(xt, t, &off)) words[throw_what / 8] = off;
    }

    way(t, 1);
    auto bases = [&](Type* c, auto each) {
        Vec<Type*> all;
        auto collect = [&](auto& self, const StructDef* of) -> void {
            for (const BaseSpec& b : of->bases) {
                if (none_of(all, [&](const Type* x) { return x->sd == b.ty->sd; })) all.push_back(b.ty);
                self(self, b.ty->sd);
            }
        };
        collect(collect, c->sd);
        for (Type* b : all)
            if (u32 off = 0; catchable_base(b, c) && is_base_of(b, c, &off)) each(b, off);
    };
    auto more = [&](Type* q, auto each) {           // the same type with more const and volatile
        for (u8 cv = 0; cv < 4; ++cv)
            if (!(q->cv & ~cv)) each(Types::qual(Types::unqual(q), cv));
    };
    static_assert((Type::cv_const | Type::cv_volatile) == 3);
    if (t->is_struct()) {
        bases(t, [&](Type* b, u32 off) { way(b, i64(off) + 1); });
    } else if (t->mem_of && !t->is_ptr()) {
        more(t->base, [&](Type* q) { way(member_ptr_type(t->mem_of, q), 1); });
    } else if (t->is_ptr() && !t->mem_of && !t->nullp) {
        Type* to = Types::pointee(t);
        if (to->kind == TypeKind::Func) {
            if (to->nx) way(ptr(func(to->base, to->params, to->variadic)), 1);
            if (to->fn_const || to->fn_vol || to->mref) separate_impossible("a thrown pointer to a member function's type");
        } else {
            if (to->is_ptr() && !to->mem_of && !to->nullp) {
                if (to->base->is_ptr()) separate_impossible("a thrown pointer to a pointer to a pointer");
                more(Types::pointee(to), [&](Type* in) {
                    more(Types::qual(ptr(in), to->cv), [&](Type* q) {
                        if (qual_converts(t, ptr(q))) way(ptr(q), 1);
                    });
                });
            } else {
                more(to, [&](Type* q) { way(ptr(q), 1); });
            }
            more(Types::qual(void_type, to->cv), [&](Type* q) { way(ptr(q), 1); });
            if (to->is_struct())
                bases(Types::unqual(to), [&](Type* b, u32 off) {
                    i64 how = i64(off) + 1;
                    u32 inner = 0;
                    if (const VBase* v = vbase_path(b, Types::unqual(to), &inner)) how = -1 - (i64(inner) << 32 | v->ptr_offset);
                    more(Types::qual(b, to->cv), [&](Type* q) { way(ptr(q), how); });
                });
        }
    }
    words.insert(words.end(), {0, 0});

    Var* g = throw_records_[k];
    g->ty = array(long_type, words.size());
    g->data().resize(words.size() * 8);
    std::memcpy(g->data().data(), words.data(), words.size() * 8);
    g->relocs() = std::move(relocs);
    g->has_init = g->is_const = g->const_init = g->ro_image = true;
}

Expr* Parser::record_at(Expr* record, i64 at, Type* t) {
    return un(ExprKind::Deref, t, cast(bin(ExprKind::Add, long_type, record, int_lit(at, long_type)), ptr(t)));
}
Expr* Parser::record_word(Expr* number, i64 at, Type* t) { return record_at(cast(cast(number, uint_type), long_type), at, t); }

// exc_isa_: how a handler catches what is thrown. exc_free_: the end of it
void Parser::separate_exc_bodies() {
    SrcLoc loc{};
    auto as_record = [&](Expr* number, Type* t) { return cast(cast(cast(number, uint_type), long_type), t); };
    auto not0 = [&](Expr* e) { return bin(ExprKind::Ne, int_type, e, int_lit(0, e->ty)); };
    {
        Override in_isa(fn_, exc_isa_);
        Func* f = rt("__ftl_exc_way");
        Expr* how = call(f, {as_record(var_ref(exc_isa_->params[0], loc), f->ty->params[0]), as_record(var_ref(exc_isa_->params[1], loc), f->ty->params[1])}, loc);
        exc_isa_->body = block_of({return_of(cond_of({long_type, not0(var_ref(exc_isa_->params[0], loc)), how, int_lit(0, long_type)}, loc), loc)}, loc);
    }
    Override in_free(fn_, exc_free_);
    Override no_check(no_exc_check_, true);
    Var* obj = exc_free_->params[0];
    Expr* type = var_ref(exc_free_->params[1], loc);
    Var* end = new_temp(long_type, loc);
    Expr* ends = call_dispatcher(dispatcher_for(func(void_type, {ptr(void_type)}, false), false), var_ref(end, loc), {cast(var_ref(obj, loc), ptr(void_type))}, loc);
    Expr* start = bin(ExprKind::Sub, long_type, var_ref(obj, loc), record_word(type, throw_header, long_type));
    exc_free_->body = block_of({expr_stmt(assign(var_ref(end, loc), record_word(type, throw_destroy, long_type)), loc),
                                expr_stmt(when(not0(var_ref(end, loc)), ends, loc), loc),
                                expr_stmt(rt_call("free", {cast(start, ptr(void_type))}, loc), loc)}, loc);
}

// What the exception is, for std::current_exception and for the message of one that nobody catches
void Parser::separate_exc_current() {
    SrcLoc loc{};
    auto is_any = [&](Var* obj, Var* type) {
        return bin(ExprKind::LogAnd, int_type, bin(ExprKind::Ne, int_type, cast(var_ref(obj, loc), long_type), int_lit(0, long_type)),
                   bin(ExprKind::Ne, int_type, var_ref(type, loc), int_lit(0, int_type)));
    };
    auto none = [&](Type* t) { return cast(int_lit(0, long_type, loc), t); };
    if (const Entry* te = std_entry(interner().intern("__ftl_exc_type_info")); te && te->kind == EntryKind::Func)
        if (Func* f = static_cast<Func*>(te->p); f->referenced && !f->body) {
            Override in_f(fn_, f);
            f->body = block_of({return_of(cond_of({f->ty->base, is_any(exc_hobj_, exc_htype_), record_word(var_ref(exc_htype_, loc), 0, f->ty->base),
                                                   none(f->ty->base)}, loc), loc)}, loc);
            drain_lazy();
        }
    const Entry* ce = hook_entry(HookId::lib_exc_current);
    const Entry* we = hook_entry(HookId::lib_exc_what);
    if (!ce || ce->kind != EntryKind::Func || !we || we->kind != EntryKind::Func) return;
    Func* f = static_cast<Func*>(ce->p);
    if (f->body || f->ty->params.size() != 1) return;
    if (f->params.empty()) {
        Var* v = new_var(0, f->ty->params[0]);
        f->params.push_back(v);
        f->locals.push_back(v);
    }
    Override in_f(fn_, f);
    Override no_check(no_exc_check_, true);
    Var* at = new_temp(long_type, loc);
    Type* xt = static_cast<Func*>(we->p)->ty->params[0]->base;
    Expr* e = cast(bin(ExprKind::Add, long_type, cast(var_ref(exc_obj_, loc), long_type), var_ref(at, loc)), ptr(xt));
    Stmt* s = mk_stmt(StmtKind::If, loc);
    s->expr = is_any(exc_obj_, exc_type_);
    s->body = block_of({expr_stmt(assign(var_ref(at, loc), record_word(var_ref(exc_type_, loc), throw_what, long_type)), loc),
                        expr_stmt(when(bin(ExprKind::Ge, int_type, var_ref(at, loc), int_lit(0, long_type)), exc_what(e, f->params[0]), loc), loc),
                        return_of(record_word(var_ref(exc_type_, loc), throw_name, f->ty->base), loc)}, loc);
    f->body = block_of({s, return_of(none(f->ty->base), loc)}, loc);
    drain_lazy();
}

// What the functions do whose code is not here. Those of the C library throw what a function throws that they call
void Parser::separate_may_throw() {
    for (Func* f : prog_.funcs) {
        if (f->body || f->link) continue;
        const bool calls = any_of(f->ty->params, [](const Type* t) { return t->is_ptr() && t->base->kind == TypeKind::Func; });
        if (f->runtime && !f->dispatcher && !calls) continue;
        f->exc_checks = true;
        f->may_throw = !f->is_noexcept;
    }
}

// The numbers in the image of a static object
void Parser::class_words(Var* g) {
    const auto& data = g->cdata();
    const auto n = u32(class_records_.size());
    auto number_at = [&](usize at) {
        u32 w = ~u32{0};
        if (at + 4 <= data.size()) std::memcpy(&w, data.data() + at, 4);
        return w - Program::class_number_base;
    };
    usize seen = 0;
    for (usize at = 0; at + 4 <= data.size(); at += 4) seen += number_at(at) < n;
    if (!seen) return;
    UnorderedSet<usize> found;
    auto word = [&](usize at) {
        if (const u32 k = number_at(at); k < n && found.insert(at).second)
            prog_.class_words.push_back({g, u32(at), class_records_[k].var});
    };
    auto walk = [&](auto& self, Type* t, usize at) -> void {
        if (t->kind == TypeKind::Array) {
            for (i64 k = 0; k < i64(t->count); ++k) self(self, t->base, at + usize(k) * t->base->size);
            return;
        }
        if (!t->is_struct() || !t->sd || t->sd->is_union) return;
        if (t->sd->polymorphic) {
            Vec<u32> words{t->sd->cid_offset};
            collect_cid_offsets(t, 0, words);
            for (const VBase& v : t->sd->vbases)
                if (v.ty->sd->polymorphic) {
                    words.push_back(v.offset + v.ty->sd->cid_offset);
                    collect_cid_offsets(v.ty, v.offset, words);
                }
            for (u32 w : words) word(at + w);
        }
        for (const BaseSpec& b : t->sd->bases)
            if (!b.is_virtual) self(self, b.ty, at + b.offset);
        for (const Field& f : t->sd->fields)
            if (!f.bit_width) self(self, f.ty, at + f.offset);
    };
    walk(walk, g->ty, 0);
    if (found.size() != seen) separate_impossible("a static object that has something like a class's number");
}

// What a std::function has as its id if it holds an object: the address of a record with two functions, one that calls the
// object and one that copies or destroys it. INT64_MIN tells it from a pointer to a function, 1 that the object is on the heap.
constexpr u32 callable_call = 0, callable_manage = 8;

Expr* Parser::callable_number(Type* cls, Type* fty, SrcLoc loc) {
    const usize k = callable_records_.size();
    auto [it, fresh] = callable_at_.try_emplace(std::to_string(reinterpret_cast<uptr>(cls->sd)) + wrap_key(fty), u32(k));
    if (fresh) callable_records_.push_back({cls, fty, new_global("__ftl_callable." + std::to_string(k), array(long_type, 2))});
    Expr* at = cast(addr_of(var_ref(callable_records_[it->second].var, loc)), long_type);
    return bin(ExprKind::Add, long_type, at, int_lit(INT64_MIN | !inline_callable(cls), long_type, loc));
}

bool Parser::make_callable_records() {
    SrcLoc loc{};
    bool changed = false;
    for (; callables_made_ < callable_records_.size(); ++callables_made_, changed = true) {
        const usize k = callables_made_;
        const CallableRecord r = callable_records_[k];
        Type* ret = r.fty->base;
        const bool sret = ret->is_aggregate();
        Vec<Type*> ps;
        if (sret) ps.push_back(ptr(ret));
        ps.push_back(ptr(void_type));
        ps.insert(ps.end(), r.fty->params.begin(), r.fty->params.end());
        Func* f = internal_func(interner().intern("__ftl_callable_call." + std::to_string(k)), ret, ps);
        f->hidden = sret;
        if (sret) f->params[0]->name = sym_ret_;
        {
            Override in_f(fn_, f);
            Override keep_ret(ret_slot_, ret_slot_);
            const usize temps = temps_.size();
            Vec<Expr*> args;
            for (usize i = usize(sret) + 1; i < f->params.size(); ++i) {
                Type* t = f->params[i]->ty;
                Expr* a = var_ref(f->params[i], loc);
                args.push_back(t->kind != TypeKind::Ref || t->copy_in || t->rref ? as_xvalue(a) : a);
            }
            f->body = mk_stmt(StmtKind::Block, loc);
            dispatched_return(f, ret, call_callable(r.cls, r.fty, var_ref(f->params[sret], loc), args, loc), temps, f->body);
        }
        Func*& m = callable_managers_[r.cls->sd];
        if (!m) {
            m = internal_func(interner().intern("__ftl_callable_manage." + std::to_string(k)), ptr(void_type), {ptr(void_type), int_type});
            Override in_m(fn_, m);
            m->body = block_of({return_of(callable_operation(r.cls, m->params[0], m->params[1], loc), loc)}, loc);
        }
        i64 words[2];
        for (auto [at, g] : {Pair<u32, Func*>{callable_call, f}, {callable_manage, m}}) use(g), words[at / 8] = func_id(g, g->ty);
        r.var->data().resize(sizeof words);
        std::memcpy(r.var->data().data(), words, sizeof words);
        r.var->has_init = r.var->is_const = r.var->const_init = r.var->ro_image = true;
    }

    auto through = [&](Expr* id, u32 at, Type* fty, Vec<Expr*> args) {      // calls the function that is at `at` in the record
        Func* by = dispatcher_for(fty, false);
        use(by);
        const bool sret = fty->base->is_aggregate();
        Expr* c = mk(ExprKind::Call, sret ? void_type : fty->base, loc);
        c->fn = by;
        if (at != ~0u) id = record_at(bin(ExprKind::BitAnd, long_type, id, int_lit(INT64_MAX - 1, long_type)), at, long_type);
        args.insert(args.begin() + by->fp_id, id);
        c->args() = std::move(args);
        return c;
    };
    Vec<Func*> calls;
    for (auto& [key, d] : fp_dispatchers_)
        if (d.wrapper && !d.fn->body) calls.push_back(d.fn), d.fn->body = mk_stmt(StmtKind::Block, loc);
    for (Func* d : calls) {
        Override in_d(fn_, d);
        const usize id = d->hidden, first = id + 2;
        const bool sret = d->hidden;
        Type* ret = d->ty->base;
        auto arg = [&](usize i) { return var_node(d->params[i], d->params[i]->ty, loc); };
        auto call_with = [&](bool object) {
            ThinVec<Type*> ps;
            Vec<Expr*> args;
            if (sret) args.push_back(arg(0));
            for (usize i = object ? id + 1 : first; i < d->params.size(); ++i) ps.push_back(d->params[i]->ty), args.push_back(arg(i));
            Expr* c = through(arg(id), object ? callable_call : ~0u, func(ret, std::move(ps), false), std::move(args));
            if (sret || ret->kind == TypeKind::Void) return block_of({expr_stmt(c, loc), return_of(nullptr, loc)}, loc);
            return block_of({return_of(c, loc)}, loc);
        };
        for (bool object : {true, false}) {
            Stmt* s = mk_stmt(StmtKind::If, loc);
            s->expr = bin(object ? ExprKind::Lt : ExprKind::Gt, int_type, arg(id), int_lit(0, long_type));
            s->body = call_with(object);
            d->body->list().push_back(s);
        }
        d->body->list().push_back(expr_stmt(cast(lib_call(HookId::lib_throw_bad_function_call, {}, loc), void_type), loc));
        if (!sret && ret->kind != TypeKind::Void)
            d->body->list().push_back(return_of(ret->kind == TypeKind::Ref ? int_lit(0, ptr(ret->base), loc) : cast(int_lit(0, int_type, loc), ret), loc));
        changed = true;
    }

    if (const u32 name = hook(HookId::rt_callable_manage); name && !pending(name))
        if (const Entry* e = std_entry(name); e && e->kind == EntryKind::Func)
            if (Func* d = static_cast<Func*>(e->p); d->referenced && !d->body) {
                if (d->params.size() != d->ty->params.size()) {
                    d->params.clear();
                    for (Type* t : d->ty->params) d->params.push_back(new_var(0, t));
                }
                d->locals = d->params;
                Override in_d(fn_, d);
                auto arg = [&](usize i) { return var_node(d->params[i], d->params[i]->ty, loc); };
                d->body = block_of({return_of(through(arg(0), callable_manage, func(ptr(void_type), {ptr(void_type), int_type}, false), {arg(1), arg(2)}), loc)}, loc);
                changed = true;
            }
    return changed;
}

}
