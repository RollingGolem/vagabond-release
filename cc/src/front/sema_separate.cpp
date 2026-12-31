// MIT License, see LICENSE
// Copyright (c) 2026 Rysana, Inc.
//
// A C++ file that is compiled by itself (support/separate.h): the names by which the pieces of the program find each other's
// functions and variables, and what each of them has a copy of. A name says where a thing is declared and what its parameters
// and template arguments are, and never holds a number that depends on what else the file includes.

#include "front/parser_impl.h"

namespace Ftl {

// Which file a place is in, as a number that is the same whenever the file is compiled (`separate_file_`: the file itself)
u64 Parser::file_at(SrcLoc loc, u32* line) {
    const char* file = nullptr;
    u32 in_file = 0;
    if (!loc.line || !diag_line_file(loc.line, &file, line ? line : &in_file) || !file) return 0;
    auto file_id = [](const char* f) {
        String path = real_path(f);
        return fnv1a(path.empty() ? StringView(f) : StringView(path));
    };
    if (!separate_file_) separate_file_ = file_id(separate.file.c_str());
    auto [it, fresh] = place_files_.try_emplace(String(file));
    if (fresh) it->second = file_id(file);
    return it->second;
}

// Whether other files may use what is `inline` or an instance of a template here: a header declares it, and only this file has the
// definition. That is an error in the program, but it goes well with other compilers most of the time.
bool Parser::only_defined_here(const Func* f) {
    if ((f->declared_inline && !f->inline_out_of_class) || !f->body || f->in_class || f->implicit || f->defaulted) return false;
    const Type* c = f->cls;
    while (c && c->sd->outer) c = c->sd->outer;
    if (c ? c->sd->is_closure || c->sd->local_fn : !f->inst_of) return false;
    const u32 declared = !c ? f->inst_of->pos : c->sd->tmpl ? c->sd->tmpl->pos : c->sd->def_pos;
    return declared && file_at(f->body->loc) == separate_file_ && file_at(toks_[declared].loc()) != separate_file_;
}

// A lambda, an unnamed class and what a function declares have no name that others could use. They are known by their place.
void Parser::link_place(SrcLoc loc, bool library, LinkName& n) {
    if (!loc.line) return n.at_least(LinkName::Unknown);
    char where[64];
    if (library) {      // the same text in every file
        std::snprintf(where, sizeof where, "@library:%u:%u", loc.line, loc.col);
        n.text += where;
        return;
    }
    u32 line = 0;
    const u64 file = file_at(loc, &line);
    if (!file) return n.at_least(LinkName::Unknown);
    if (file == separate_file_) n.at_least(LinkName::File);
    std::snprintf(where, sizeof where, "@%llx:%u:%u", static_cast<unsigned long long>(file), line, loc.col);
    n.text += where;
}

void Parser::link_namespace(u32 ns, LinkName& n) {
    if (!ns) return;
    link_namespace(nss_[ns].parent, n);
    StringView name = nss_[ns].sym ? interner().name(nss_[ns].sym) : StringView();
    if (name.empty() || name[0] == '(') n.at_least(LinkName::File), name = "(unnamed)";
    n.text += name, n.text += "::";
}

bool Parser::library_class(const Type* t) const {
    const StructDef* sd = t->sd;
    return t->is_vector() || t->is_string()
        || (sd->tmpl ? sd->tmpl->runtime : !sd->user_class && sd->def_pos && cxx_lib_pos(sd->def_pos));
}

void Parser::link_class(const Type* t, LinkName& n) {
    if (t->is_string()) return void(n.text += "std::string");
    if (t->is_vector()) {
        n.text += "std::vector<";
        link_type(t->base, n);
        n.text += '>';
        return;
    }
    const StructDef* sd = t->sd;
    if (sd->fn_wrapper) {
        n.text += move_only_wrappers_.contains(t->sd) ? "std::move_only_function<" : "std::function<";
        link_type(t->base, n);
        n.text += '>';
        return;
    }
    if (auto it = class_links_.find(sd); it != class_links_.end()) {
        n.text += it->second.text;
        return n.at_least(it->second.reach);
    }
    static const u32 unnamed = interner().intern("__anon_struct");
    LinkName c;
    const Func* in = sd->is_closure ? sd->closure_of : sd->local_fn;
    if (sd->outer) link_class(sd->outer, c), c.text += "::";
    else if (in && in != global_init_) link_func(in, c, true), c.text += "::";
    else link_namespace(sd->ns, c);
    const bool library = library_class(t);
    if (library && c.text.empty()) c.text += "std::";
    const u32 name = sd->tmpl ? sd->tmpl->name : sd->spec_of ? sd->spec_of->name : sd->linkage_name ? sd->linkage_name : sd->name;
    if (sd->is_closure) c.text += "{lambda}";
    else if (name == unnamed) c.text += "{class}";
    else c.text += interner().name(name);
    if (sd->is_closure || name == unnamed || (in && !sd->outer)) {
        auto it = entity_loc_.find(sd);
        link_place(it == entity_loc_.end() ? SrcLoc{} : it->second, library || (in && in->runtime), c);
    }
    if (const auto& args = !sd->primary_args.empty() ? sd->primary_args : sd->tmpl ? sd->bindings : no_bindings_; !args.empty() || sd->tmpl)
        link_targs(args, c);
    if (c.reach == LinkName::Program)
        if (auto [it, fresh] = link_classes_.try_emplace(c.text, sd); !fresh) separate_impossible("two classes with the name '" + c.text + "'");
    n.text += c.text;
    n.at_least(c.reach);
    class_links_.emplace(sd, std::move(c));
}

void Parser::link_type(const Type* t, LinkName& n) {
    if (!t) return n.at_least(LinkName::Unknown), void(n.text += '?');
    if (t->cv) {
        if (t->cv & Type::cv_const) n.text += "const ";
        if (t->cv & Type::cv_volatile) n.text += "volatile ";
        t = t->unq;
    }
    if (t->mem_of) {                    // a pointer to a member
        if (t->kind == TypeKind::Ptr && t->base->kind == TypeKind::Func) {
            const Type* f = t->base;
            link_type(f->base, n);
            n.text += '(', link_class(t->mem_of, n), n.text += "::*)(";
            for (usize i = 1; i < f->params.size(); ++i) link_type(f->params[i], n), n.text += ',';
            n.text += f->variadic ? "...)" : ")";
            if (t->pcv & Type::cv_const) n.text += "const";
            if (t->pcv & Type::cv_volatile) n.text += "volatile";
            n.text += t->mref == 1 ? "&" : t->mref == 2 ? "&&" : "";
            if (f->nx) n.text += "noexcept";
        } else {
            link_type(t->base, n);
            n.text += ' ', link_class(t->mem_of, n), n.text += "::*";
        }
        return;
    }
    if (t->is_enum) return link_enum(t, n);
    if (t->chr) return void(n.text += t->chr == 1 ? "char8_t" : t->chr == 2 ? "char16_t" : t->chr == 3 ? "char32_t" : "wchar_t");
    switch (t->vkind()) {
        case TypeKind::Void:
            if (!t->tmpl) return void(n.text += "void");
            return link_template(t->tmpl, n);
        case TypeKind::Bool: return void(n.text += "bool");
        case TypeKind::Char: return void(n.text += t->alt ? "signed char" : "char");
        case TypeKind::UChar: return void(n.text += "unsigned char");
        case TypeKind::Short: return void(n.text += "short");
        case TypeKind::UShort: return void(n.text += "unsigned short");
        case TypeKind::Int: return void(n.text += "int");
        case TypeKind::UInt: return void(n.text += "unsigned");
        case TypeKind::Long:
            if (!t->ntv) return void(n.text += t->alt ? "long long" : "long");
            if (t->nt_obj() || t->nt_fn()) {        // a value in a pack
                TArg a;
                a.set_obj(t->nt_obj());
                if (Func* f = t->nt_fn()) a.set_fn(f);
                a.ref = t->nt_ref != 0;
                return link_targ(a, n);
            }
            if (t->base) n.text += '(', link_type(t->base, n), n.text += ')';
            return void(n.text += std::to_string(t->count));
        case TypeKind::ULong: return void(n.text += t->alt ? "unsigned long long" : "unsigned long");
        case TypeKind::Float: return void(n.text += "float");
        case TypeKind::Double: return void(n.text += "double");
        case TypeKind::Ptr:
            if (t->nullp) return void(n.text += "nullptr_t");
            link_type(Types::pointee(const_cast<Type*>(t)), n);
            return void(n.text += '*');
        case TypeKind::Ref:
            if (t->copy_in) return link_type(Types::unqual(t->base), n);
            link_type(Types::pointee(const_cast<Type*>(t)), n);
            return void(n.text += t->rref ? "&&" : "&");
        case TypeKind::Array:
            link_type(t->base, n);
            n.text += '[';
            if (t->count != Type::unknown_count) n.text += std::to_string(t->count);
            if (t->vla()) n.at_least(LinkName::Unknown);
            return void(n.text += ']');
        case TypeKind::Func:
            link_type(t->base, n);
            link_params(t, 0, n);
            n.text += t->fn_const ? "const" : "", n.text += t->fn_vol ? "volatile" : "";
            n.text += t->mref == 1 ? "&" : t->mref == 2 ? "&&" : "";
            if (t->nx) n.text += "noexcept";
            return;
        case TypeKind::String:
        case TypeKind::Struct: return link_class(t, n);
        case TypeKind::TParam:
            if (t->pack && t->count == Type::unknown_count) {
                n.text += "{";
                for (const Type* e : t->params) link_type(e, n), n.text += ',';
                return void(n.text += '}');
            }
            [[fallthrough]];
        default: n.at_least(LinkName::Unknown), n.text += '?';
    }
}

void Parser::link_enum(const Type* t, LinkName& n) {
    if (int o = ordering_kind(t); o >= 0)
        return void(n.text += o == 0 ? "std::strong_ordering" : o == 1 ? "std::weak_ordering" : "std::partial_ordering");
    const EnumDef* d = enum_def(t);
    if (!d) return n.at_least(LinkName::Unknown), void(n.text += "{enum}");
    const usize from = n.text.size();
    if (d->cls) link_class(d->cls, n), n.text += "::";
    else if (d->in) link_func(d->in, n, true), n.text += "::";
    else link_namespace(d->ns, n);
    if (d->lib && from == n.text.size()) n.text += "std::";
    StringView key(d->key);
    const usize number = key.find('#');
    key = key.substr(0, number);
    if (usize c = key.rfind("::"); c != StringView::npos) key.remove_prefix(c + 2);
    n.text += key.empty() ? "{enum}" : key;
    if (d->in || d->anon || number != StringView::npos) link_place(d->loc, d->lib, n);
}

void Parser::link_params(const Type* fty, usize from, LinkName& n) {
    n.text += '(';
    for (usize i = from; i < fty->params.size(); ++i) {
        if (i > from) n.text += ',';
        link_type(Types::unqual(fty->params[i]), n);
    }
    n.text += fty->variadic ? "...)" : ")";
}

void Parser::link_template(const TemplateDef* td, LinkName& n) {
    if (td->owner) link_class(td->owner, n), n.text += "::";
    else link_namespace(td->ns, n);
    if (td->runtime && !td->owner && !td->ns) n.text += "std::";
    n.text += interner().name(td->name);
}

void Parser::link_targ(const TArg& a, LinkName& n) {
    if (const Var* o = a.obj()) {
        if (a.ref) {
            n.text += '&', link_var(o, n);
            if (a.value) n.text += '+', n.text += std::to_string(a.value);
            return;
        }
        link_type(o->ty, n);
        n.text += '{';
        for (u8 c : o->cdata()) n.text += "0123456789abcdef"[c >> 4], n.text += "0123456789abcdef"[c & 15];
        for (const Var::Reloc& r : o->crelocs()) {
            n.text += '&', n.text += std::to_string(r.offset), n.text += '=';
            if (r.target) link_var(r.target, n);
            else n.text += '"', n.text += lx_.strings[r.string_index], n.text += '"';
            n.text += '+', n.text += std::to_string(r.addend);
        }
        return void(n.text += '}');
    }
    if (const TemplateDef* t = a.tt()) return link_template(t, n);
    if (const Func* f = a.fn()) return n.text += '&', link_func(f, n);
    if (a.vty) n.text += '(', link_type(a.vty, n), n.text += ')';
    if (a.ty) link_type(a.ty, n);
    else n.text += std::to_string(a.value);
    if (a.vph) n.at_least(LinkName::Unknown);
}

void Parser::link_targs(const ThinVec<PlainPair<u32, TArg>>& args, LinkName& n) {
    n.text += '<';
    for (const auto& [sym, a] : args) link_targ(a, n), n.text += ',';
    n.text += '>';
}

// `scope`: only what tells the function from others, as the place of what it declares
void Parser::link_func(const Func* f, LinkName& n, bool scope) {
    if (const Func* v = f->dispatch_of()) return n.text += "virtual ", link_func(v, n, scope);
    if (generated_fns_.contains(f)) n.at_least(LinkName::Unknown);
    if ((f->attrs & FnAttr::Internal) || static_insts_.contains(f)) n.at_least(LinkName::File);
    if (!f->cls && !f->tmpl_inst && (f->extern_c || f->c_linkage == 1 || f->c_runtime || f == prog_.main)) {
        StringView name = interner().name(f->name);
        if (usize c = name.rfind("::"); c != StringView::npos) name.remove_prefix(c + 2);
        n.text += name;
        return;
    }
    StringView name = interner().name(f->method);
    if (f->cls) {
        link_class(f->cls, n), n.text += "::";
    } else {
        link_namespace(f->ns, n);
        if (f->runtime && !f->ns) n.text += "std::";
        name = f->tmpl_inst && f->inst_of ? interner().name(f->inst_of->name) : interner().name(f->name);
        if (f->ns && name.starts_with(ns_prefix(f->ns))) name.remove_prefix(ns_prefix(f->ns).size());
    }
    if (f->is_ctor) n.text += "{ctor}";
    else if (f->cls && f->method == S_dtor) n.text += "{dtor}";
    else if (conversion_fn(f)) n.text += "{to}", link_type(f->ty->base, n);
    else n.text += name;
    if (auto it = inst_args_.find(f); it != inst_args_.end()) {
        n.text += '<';
        for (const TArg& a : it->second) link_targ(a, n), n.text += ',';
        n.text += '>';
    } else if (f->tmpl_inst && !f->cls) {
        n.at_least(LinkName::Unknown);
    }
    link_params(f->ty, f->hidden, n);
    n.text += f->const_method ? "const" : "", n.text += f->vol_method ? "volatile" : "";
    n.text += f->ref_qual == 1 ? "&" : f->ref_qual == 2 ? "&&" : "";
    if (f->tmpl_inst && !scope && !f->is_ctor) n.text += "->", link_type(f->ty->base, n);
}

void Parser::link_var(const Var* g, LinkName& n) {
    auto it = var_home_.find(g);
    if (it == var_home_.end()) return n.at_least(LinkName::Unknown), void(n.text += interner().name(g->name));
    const VarHome& h = it->second;
    switch (h.kind) {
        case VarHome::Unknown: n.at_least(LinkName::Unknown); break;
        case VarHome::Namespace:
            if (h.internal) n.at_least(LinkName::File);
            if (!h.plain) link_namespace(h.ns, n);
            if (h.library && !h.ns) n.text += "std::";
            break;
        case VarHome::Member: link_class(h.cls, n), n.text += "::"; break;
        case VarHome::TypeId: n.text += "typeid ", link_type(h.cls, n); return;
        case VarHome::Local:
            link_func(h.fn, n, true), n.text += "::";
            n.text += interner().name(h.name);
            if (!h.fn->runtime) link_place(g->loc, false, n);
            return;
        case VarHome::Instance:
            if (h.internal) n.at_least(LinkName::File);
            link_template(h.tmpl, n);
            n.text += '<';
            for (const TArg& a : h.args) link_targ(a, n), n.text += ',';
            n.text += '>';
            return;
    }
    n.text += interner().name(h.name ? h.name : g->name);
}

// Whether every file that uses the function has it, too. The others are in one file, or this file made them for itself.
bool Parser::in_every_file(const Func* f) const {
    if (f->runtime || f->declared_inline || f->implicit || f->defaulted || f->constexpr_kind >= 2 || f->fp_thunk || f->dispatcher
        || f->dispatch_of() || generated_fns_.contains(f))
        return true;
    if (f->spec_declared || explicit_specs_.contains(f)) return false;
    if (f->in_class || f->tmpl_inst) return true;
    for (const Type* c = f->cls; c && c->is_struct(); c = c->sd->outer)
        if (c->sd->tmpl || c->sd->is_closure || c->sd->local_fn) return true;
    return false;
}

Parser::VarHome& Parser::var_home(const Var* g, VarHome::Kind kind, u32 name) {
    VarHome& h = var_home_[g];
    h.kind = kind, h.name = name;
    return h;
}

// A variable that the compiler makes, and that all files must have in common, wherever in the library this one began to need it
Parser::VarHome& Parser::one_for_all(Var* g, VarHome::Kind kind) {
    prog_.shared_vars.erase(g);
    return var_home(g, kind);
}

// Whether a function or variable template of a namespace is `static`, so that each file has its own. The position of a variable
// template is behind the first words of its declaration.
bool Parser::static_template(const TemplateDef* td) const {
    if (td->owner || td->is_class) return false;
    for (usize k = td->pos; k-- > 0;) {
        const Token& t = toks_[k];
        if (t.kind == Tok::KwStatic) return true;
        if (t.kind != Tok::KwConstexpr && t.kind != Tok::KwInline && !(t.kind == Tok::Ident && t.sym == S_constinit)) break;
    }
    for (usize k = td->pos;; ++k) {
        const Token& t = toks_[k];
        if (t.kind == Tok::KwStatic) return true;
        if (t.kind == Tok::Eof || t.kind == Tok::Semi || t.kind == Tok::LBrace || t.kind == Tok::Assign
            || (t.kind == Tok::Ident && (t.sym == td->name || t.sym == S_operator)))
            return false;
    }
}

// Every global variable that the file has comes by here. The places that know more about it tell var_home()
void Parser::separate_var(Var* g) {
    const bool library = in_runtime();
    if (library && (!cxx() || runtime_c_pos(pos_))) return void(prog_.shared_vars[g] = {.library = true, .defined = true});
    if (!cxx()) return;
    VarHome& h = var_home(g, VarHome::Unknown);
    h.library = library, h.fn = fn_;
}

void Parser::separate_name(const LinkName& n, const void* of) {
    if (auto [it, fresh] = link_owner_.try_emplace(n.text, of); !fresh && it->second != of)
        separate_impossible("two things with the name '" + n.text + "'");
}

// A variable that belongs to all files must be the same one in each, unless nobody can tell because it never changes
void Parser::finish_separate_vars() {
    Vec<Var*> all = prog_.globals;
    for (Var* g : all) {
        auto it = g && !prog_.shared_vars.contains(g) ? var_home_.find(g) : var_home_.end();
        if (it == var_home_.end()) continue;
        const VarHome& h = it->second;
        const bool local = h.kind == VarHome::Local || h.kind == VarHome::Unknown;
        const bool many = local ? h.fn && h.fn != global_init_ && in_every_file(h.fn) : h.library || h.is_inline || h.kind == VarHome::TypeId;
        if (g->alias || g->weak_undef) separate_impossible("a weak variable or an alias");
        const bool keep = explicit_vars_.contains(g);
        const bool constant = !g->tls && g->has_init && (g->is_const || g->ro_image || g->const_agg);
        // Each file can have its own, if no part of the program can see where it is
        const bool only_value = h.library || h.kind == VarHome::Unknown || (g->ty->is_scalar() && !g->addr_taken);
        if (many && !keep && constant && only_value && h.kind != VarHome::TypeId) continue;
        if (local && !many) continue;
        LinkName n;
        link_var(g, n);
        if (n.reach == LinkName::File || (!many && n.reach == LinkName::Unknown)) continue;
        Program::SharedVar& how = prog_.shared_vars[g];
        how = {.defined = !g->undefined, .many = many, .unnamed = n.reach == LinkName::Unknown, .keep = keep};
        if (how.unnamed) continue;
        separate_name(n, g);
        prog_.var_links[g] = std::move(n.text);
    }
    guard_shared_inits(global_init_);
    guard_shared_inits(tls_lazy_);
}

// What makes a variable that several files have runs in the first of them only
void Parser::guard_shared_inits(Func* in) {
    if (!in) return;
    UnorderedMap<const Var*, Pair<Var*, i64>> made;
    for (Stmt*& s : in->body->list()) {
        auto of = init_of_.find(s);
        if (of == init_of_.end() || s->kind == StmtKind::Empty) continue;
        const Var* g = of->second;
        auto how = prog_.shared_vars.find(g);
        if (how == prog_.shared_vars.end() || !how->second.many) continue;
        auto& [guard, step] = made[g];
        if (!guard) {
            guard = new_global(String(interner().name(g->name)) + ".made", int_type);
            guard->tls = g->tls;
            prog_.shared_vars[guard] = {.defined = true, .many = true, .unnamed = how->second.unnamed};
            prog_.var_links[guard] = prog_.var_links[g] + ".made";
        }
        Stmt* once = mk_stmt(StmtKind::If, s->loc);
        once->expr = bin(ExprKind::Eq, int_type, var_ref(guard, s->loc), int_lit(step, int_type, s->loc));
        once->body = block_of({expr_stmt(assign(var_ref(guard, s->loc), int_lit(++step, int_type, s->loc)), s->loc), s}, s->loc);
        s = once;
    }
}

// A thread-local variable is made when the thread first uses it, or another one of the same file. A file that only declares the
// variable calls a function of the file that has it before each use. Its name tells that of the variable.
Func* Parser::tls_ready(Var* v) {
    Func*& f = tls_ready_[v];
    if (!f) f = internal_func(interner().intern("__ftl_tls_ready." + String(interner().name(v->name))), void_type, {}), f->loc = v->loc;
    return f;
}

void Parser::finish_separate_tls() {
    if (!cxx() || separate.kind != SeparateUnit::File) return;
    for (usize k = 0; k < prog_.globals.size(); ++k) {
        Var* g = prog_.globals[k];
        if (!g || !g->tls || g == tls_flag_) continue;
        auto home = var_home_.find(g);
        if (home == var_home_.end() || home->second.library || home->second.kind == VarHome::Local) continue;
        if (auto how = prog_.shared_vars.find(g); how != prog_.shared_vars.end() && how->second.library) continue;
        auto asked = tls_ready_.find(g);
        const bool made_late = g->tls_dyn && tls_lazy_ && tls_lazy_->body->list().size() > 1;
        if (home->second.plain) {       // C cannot ask
            if (!g->undefined && made_late) separate_impossible("a thread-local variable with a C name that is made at run time");
            if (asked != tls_ready_.end()) asked->second->body = block_of({}, g->loc);
            continue;
        }
        if (g->undefined && asked == tls_ready_.end()) continue;
        LinkName n;
        link_var(g, n);
        if (n.reach == LinkName::Unknown) separate_impossible("a thread-local variable without a name");
        if (n.reach == LinkName::File && asked == tls_ready_.end()) continue;
        Func* f = tls_ready(g);
        if (!g->undefined) {
            Stmt* once = mk_stmt(StmtKind::If, g->loc);
            f->body = block_of({}, g->loc);
            if (made_late) {
                once->expr = bin(ExprKind::Eq, int_type, var_ref(tls_flag_, g->loc), int_lit(0, int_type, g->loc));
                once->body = expr_stmt(call(tls_lazy_, {}, g->loc), g->loc);
                f->body->list().push_back(once);
            }
        }
        if (n.reach == LinkName::File) continue;
        prog_.fn_links[f] = "{thread} " + n.text;
        if (g->undefined) continue;
        prog_.fixed_fns[f] |= Program::fixed_shared | (home->second.is_inline ? Program::fixed_inline : 0);
        prog_.roots.push_back(f);
    }
}

void Parser::note_init(const Func* in, const Var* g, usize from) {
    if (!g || !in) return;
    const Vec<Stmt*>& list = in->body->list();
    for (usize k = from; k < list.size(); ++k) init_of_.try_emplace(list[k], g);
}

// The end of a static object: a function that is called at exit, or when the thread ends, in the reverse order of the beginnings
Expr* Parser::separate_end(Var* g, SrcLoc loc) {
    Func* end = internal_func(interner().intern("__ftl_end." + String(interner().name(g->name))), void_type, {});
    end->loc = loc;
    static_ends_.push_back({g, end});
    return cast(call(rt(g->tls ? "__ftl_tls_at_end" : "atexit"), {func_address(end, loc)}, loc), void_type);
}

void Parser::finish_separate_ends() {
    for (usize k = 0; k < static_ends_.size(); ++k) {
        auto [g, end] = static_ends_[k];
        Override in_end(fn_, end);
        end->body = block_of({destroy_var(g)}, end->loc);
    }
    static_ends_.clear();
}

void Parser::finish_separate_cxx() {
    if (has_coro_) separate_impossible("a coroutine");
    if (!init_prio_code_.empty()) separate_impossible("an init_priority attribute");
    if (!class_records_.empty()) {
        for (const ClassRecord& r : class_records_) prog_.class_numbers.push_back(r.var);
        for (Var* g : prog_.globals)
            if (g && !g->cdata().empty()) class_words(g);
    }
    finish_separate_vars();
    for (Func* f : prog_.funcs) {
        if (f->dispatcher || f->link || f == global_init_ || generated_fns_.contains(f)) continue;
        const bool many = in_every_file(f), address = func_ids_.contains(f);
        if (f->runtime && (f->c_runtime || !address)) continue;     // a std::any knows what is in it by a function's address
        const bool instance = explicit_insts_.contains(f) || (many && only_defined_here(f));
        if (f->body ? many && !address && !instance : !f->referenced && !address) continue;
        LinkName n;
        link_func(f, n);
        if (n.reach != LinkName::Program) continue;
        if (f->body && !f->cls && !f->ns && n.text.starts_with("operator ") && (n.text.find(" new") != String::npos || n.text.find(" delete") != String::npos))
            separate_impossible("a definition of operator new or delete");
        separate_name(n, f);
        prog_.fn_links[f] = std::move(n.text);
        if (!f->body) continue;
        prog_.fixed_fns[f] |= Program::fixed_shared | (many ? Program::fixed_inline : 0);
        if (!many || instance) prog_.roots.push_back(f);
    }
    if (!prog_.weak_addrs.empty()) separate_impossible("the address of a weak function");
    for (Func* f : func_by_id_) {
        Var* at = new_global("__ftl_fn." + String(interner().name(f->name)), char_type);
        prog_.shared_vars.erase(at);
        prog_.fn_vars.push_back({f, at});
    }
    prog_.fn_numbers = u64(func_by_id_.size()) << Program::fn_number_shift;
    for (auto& [number, moved] : moved_fns_)
        prog_.fn_moves[(u64(number) - Program::fn_number_base) >> Program::fn_number_shift] = moved.second;
    if (global_init_ && !global_init_->body->list().empty()) {
        prog_.roots.push_back(prog_.unit_init = global_init_);
        prog_.fixed_fns[global_init_] |= Program::fixed_address;
    }
}

}
