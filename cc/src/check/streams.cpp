// Input, files, sockets, C++ streams, the environment, threads and signals. See exec.h

#include "check/natives.h"

namespace Ftl::Check {

using X = Exec;
using A = Args;

// ---- things that are opened and closed ------------------------------------------------------------------------------

u32 Exec::new_res(Resource::Kind kind, const char* how, const Expr* e) {
    Resource r;
    r.kind = kind, r.how = how, r.made = user_loc(e->loc), r.origin = epoch, r.tied = tied();
    res.push_back(r);
    return u32(res.size() - 1);
}

// The resource behind a FILE pointer, a file descriptor or a lock
Resource* Exec::res_of(const Val& v) {
    u32 id = v.k == VK::Ptr ? obj(v.obj).res : v.k == VK::Int ? v.res : 0;
    return id ? &res[id] : nullptr;
}

// Where what is read from a stream or a number comes from. unseen: when nobody has seen it being opened. The standard input has a number
Src Exec::read_from(const Val& v, Src unseen) {
    const Resource* r = res_of(v);
    return r ? r->from : v.cint() ? Src(FromInput) : unseen;
}

// Whether it is known how a text begins, or that it is from outside
bool Exec::known_from(const Val& p, u32 w) {
    i64 at;
    const Obj* o = target(p, &at);
    return text_from(p, w) & FromInput || (o && !o->opaque && at >= 0 && at < i64(o->s.size()) && o->s[usize(at)] == BKnown);
}

// A stream that is null, because the file could not be opened. fflush(nullptr) is for all of them
void Exec::no_stream(const Func* f, const Vec<Val>& args, const Expr* e) {
    static const u32 stream = interner().intern("__ftl_FILE"), flush = interner().intern("fflush");
    if (f->name == flush) return;
    const auto& params = f->ty->params;
    for (usize k = 0; k < params.size() && k < args.size() && halt == Halt::No; ++k) {
        if (!params[k]->is_ptr() || !params[k]->base->is_struct() || !params[k]->base->sd || params[k]->base->sd->name != stream) continue;
        StringView n = interner().name(f->name);
        usable(args[k], Acc::Read, e, n.starts_with("__ftl_") ? "fprintf" : String(n).c_str());
    }
}

// Something is done with a file that was closed before. Closing it twice is told where that is done
void Exec::after_close(const Func* f, const Vec<Val>& args, const Expr* e) {
    static const char* const numbers[] = {"read", "write", "pread", "pwrite", "lseek", "fstat", "fdopen", "ftruncate", "fsync", "dup", "dup2", "send", "sendto", "recv", "recvfrom",
                                          "listen", "accept", "bind", "connect", "ioctl", "fcntl", "fchmod", "mmap"};
    StringView n = interner().name(f->name);
    if (n.starts_with("__ftl_put_") || n == "fclose" || n == "pclose" || n == "close") return;
    for (const Val& v : args) {
        const Resource* r = res_of(v);
        if (!r || r->state != Resource::Closed || (r->kind != Resource::Stream && r->kind != Resource::Fd)) continue;
        if (v.k == VK::Int && std::none_of(std::begin(numbers), std::end(numbers), [&](const char* k) { return n == k; })) continue;
        report(672, user_loc(e->loc), String("'") + String(n.starts_with("__ftl_") ? "fprintf" : n) + "' uses a file that is closed already", {{r->gone, "it was closed here"}, {r->made, "it was opened here"}});
        return;
    }
}

Val open_file(X& x, A& a, const char* how) {
    u32 r = x.new_res(Resource::Stream, how, a.e), id = x.new_obj(OK::Stream, -1, x.user_loc(a.e->loc));
    Obj& o = x.obj(id);
    o.opaque = true, o.res = r, o.tied = x.tied();
    Val p = Val::ptr(id);
    p.nul = x.new_sym({0, 1}, Types::int_type, 0, true, x.user_loc(a.e->loc));
    x.syms[p.nul].isnull = true, x.syms[p.nul].from = FromSystem;
    x.obj(id).nul = p.nul;
    return p;
}

// What is written goes to memory that grows with it, and that somebody has to free in the end
static Val open_text(X& x, A& a, const char* how) {
    const Val text = x.heap(Val(), How::Malloc, a.e, false, false);
    x.store(a[0], Types::long_type, text, a.e);
    if (x.halt == Halt::No) x.store(a[1], Types::ulong_type, x.fresh(Types::ulong_type, 0, false, a.e->loc, 0, INT64_MAX), a.e);
    if (x.halt != Halt::No) return {};
    const Val f = open_file(x, a, how);
    x.obj(text.obj).nul = f.nul, x.syms[f.nul].nomem = true;  // both are there, or none, when there is no memory left
    return f;
}

// A file under a made-up name
static void temp_file(X& x, const Val& name, const Expr* e, const char* how, u32 fd, u32 nul) {
    i64 at;
    if (x.target(name, &at) && !x.lib()) x.temps.push_back({name.obj, at, how, x.user_loc(e->loc), fd, nul});
}

Val open_fd(X& x, A& a, const char* how, bool socket) {
    const int first = std::countr_zero(x.closed_std);
    Val v = x.fresh(Types::int_type, FromSystem, true, x.user_loc(a.e->loc), -1, first < 3 ? first : 1 << 20);
    x.closed_std &= u8(x.closed_std - 1);
    v.res = x.new_res(Resource::Fd, how, a.e);
    x.res[v.res].from = FromInput | (socket ? FromWire : FromFile);
    x.res[v.res].socket = socket, x.res[v.res].fd = v.sym;
    return v;
}

Val close_it(X& x, A& a, const char* what, Resource::Kind kind) {
    Val v = a[0];
    if (x.use(v, a.e)) return {};
    Resource* r = x.res_of(v);
    if (const Rng n = v.k == VK::Int ? x.range(v, Types::int_type) : Rng{3, 3}; n.lo >= 0 && n.hi < 3) x.closed_std |= u8(1 << int(n.hi));
    if (kind == Resource::Stream && !(r && v.k == VK::Int) && !x.usable(v, Acc::Read, a.e, what)) return {};
    if (r) {
        SrcLoc at = x.user_loc(a.e->loc);
        const char* needs = r->kind == Resource::Fd ? "close" : r->kind == Resource::Handle ? r->closer : "fclose";
        Resource* n = r->number ? &x.res[r->number] : nullptr;  // fclose closes the number that fdopen was given, too
        if (n && n->state == Resource::Closed && r->state != Resource::Closed) r = n;
        else if (n) n->state = Resource::Closed, n->gone = at;
        if (r->state == Resource::Closed && r->told && x.syms[r->told].r.hi < 0) {
            // when that did not work, who knows whether it is closed
        } else if (r->state == Resource::Closed) {
            x.report(675, at, String("'") + what + "' of a " + (r->kind == Resource::Handle ? "handle" : "file") + " that is closed already", {{r->gone, "it was closed here"}, {r->made, "it was opened here"}});
        } else if (r->kind == Resource::Handle || kind == Resource::Handle ? StringView(needs) != what : (r->kind == Resource::Fd) != (kind == Resource::Fd)) {
            x.report(404, at, String("'") + what + "' of what came from '" + r->how + "', which needs '" + needs + "'", {{r->made, "it was opened here"}});
        }
        r->state = Resource::Closed, r->gone = at;
        x.given_back.insert(Exec::place(r->made));
    }
    const Val done = x.fresh(Types::int_type, FromSystem, true, a.e->loc, -1, 0);
    if (r) r->told = done.sym;
    return done;
}

// ---- what happens between two calls ---------------------------------------------------------------------------------

// The program asks about a file by its name, and will use the name again
void Exec::looks(const Val& p, const Expr* e, const char* what) {
    if (Val q = p; use(q, e)) return;
    p.k == VK::Ptr ? void(length(p, 1, e, what)) : void(usable(p, Acc::Read, e, what));
    if (halt != Halt::No) return;
    i64 at;
    if (Obj* o = target(p, &at); o && !lib()) looked.push_back({p.obj, o->ver, at, user_loc(e->loc), what});
}

// The name of a temporary file is made up, but the file is not there yet
void Exec::invented(const Val& p, const Expr* e, const char* what) {
    if (p.k != VK::Ptr) return;
    obj(p.obj).made_up = what, obj(p.obj).made_up_at = user_loc(e->loc);
}

// A call that fails for sure
void Exec::fails(SrcLoc at, const Val& result, String text) {
    if (!lib()) pending.push_back({user_loc(at), result.sym, std::move(text)});
}

// errno is asked for: it says why a call failed. One that did not fail leaves it as it was
void Exec::new_error(const Var* v) {
    if (tried.empty()) return;
    const bool failed = any_of(tried, [&](u32 id) { return syms[id].isnull ? !syms[id].r.hi : syms[id].r.hi < 0; });
    if (!syms[tried.back()].nomem) store(Val::ptr(global_obj(v)), v->ty, fresh(v->ty, FromSystem, false, {}, failed, 133), nullptr);
    tried.clear();
}

// Text goes to the user
void Exec::shown(const Val& p, Src from, const Expr* e, const char* what, const Val* to) {
    // whoever reads it can remove the file that has this name
    for (TempFile& f : temps) f.removed |= p.k == VK::Ptr && f.obj == p.obj;
    if (lib()) return;
    if (from & FromEnv) hint(526, outside(e->loc), String("'") + what + "' shows what is in an environment variable to whoever sees the output");
    if (from & FromSecret) {
        bool screen = to && to->cint() && to->i == 3, file = to && to->k == VK::Ptr;  // stderr is (FILE*)3
        report(screen ? 535 : file ? 532 : 200, outside(e->loc), String("'") + what + "' writes a password " + (screen ? "to stderr, where others can see it" : file ? "into a file, where others can read it" : "where others can see it"));
    }
    if (p.k != VK::Ptr || !(from & FromInput)) return;
    if (logs_on < 0) logs_on = std::any_of(prog.funcs.begin(), prog.funcs.end(), [](const Func* f) { return StringView(interner().name(f->name)).starts_with("LogonUser"); });
    if (!logs_on) return;
    obj(p.obj).fill_from |= FromShown;
    std::erase_if(logons, [&](const Logon& l) { return l.obj == p.obj; });
}

// Text goes to the other end of a connection
void Exec::sent(const Val& sock, const Val& p, const Expr* e, const char* what) {
    if (Resource* r = res_of(sock); r && r->accepted) served[r->accepted] = true;
    if (p.k != VK::Ptr || lib()) return;
    if (text_from(p) & FromFile) hint(506, e->loc, String("'") + what + "' sends what is in a file over the network");
    static const char mail[] = "RCPT TO:";
    i64 at;
    Obj* o = target(p, &at);
    if (!o || o->opaque || o->scalar || at < 0) return;
    usize n = 0;
    while (n < 9 && state(*o, at + i64(n)) == BKnown && (n == 8 ? o->b[usize(at) + n] > ' ' : o->b[usize(at) + n] == u8(mail[n]))) ++n;
    if (n == 9) hint(506, e->loc, String("'") + what + "' sends mail to an address that is written in the program");
}

// ---- signals --------------------------------------------------------------------------------------------------------

// The function that a pointer points to
const Func* Exec::func_of(const Val& p) {
    if (const Func* f = own_func(p)) return f;
    if (by_id.empty())
        for (const Func* f : prog.funcs)
            if (f->body && f->id > 0) by_id.try_emplace(f->id, f);
    auto it = p.cint() ? by_id.find(p.i) : by_id.end();
    return it == by_id.end() ? nullptr : it->second;
}

// The function that the user wrote, for one that the compiler made of it. Null when a signal handler may call it
static const char* not_in_handler(const Expr* e) {
    static const char* const table[] = {
        "malloc", "calloc", "realloc", "free", "strdup", "strndup", "wcsdup", "asprintf", "exit", "atexit",
        "printf", "fprintf", "vprintf", "vfprintf", "sprintf", "snprintf", "vsnprintf", "vsprintf", "dprintf", "puts", "fputs", "putchar", "putc", "fputc", "perror",
        "wprintf", "fwprintf", "fopen", "fdopen", "freopen", "fclose", "fflush", "fread", "fwrite", "fgets", "gets", "getchar", "getc", "fgetc", "scanf", "fscanf", "sscanf",
        "fseek", "ftell", "popen", "pclose", "tmpfile", "syslog", "openlog", "localtime", "gmtime", "ctime", "asctime", "strftime", "mktime", "strtok", "strerror", "rand", "srand",
        "random", "getenv", "setenv", "putenv", "system", "qsort", "opendir", "readdir", "closedir", "gethostbyname", "getaddrinfo", "pthread_mutex_lock", "pthread_mutex_unlock",
        "pthread_create", "pthread_cond_signal", "pthread_cond_broadcast"};
    StringView n = interner().name(e->fn->name);
    if (n == "__ftl_alloc_raw") return e->ival == 2 || e->ival == 4 ? "new[]" : "new";
    if (n == "free" && e->ival >= 5 && e->ival <= 8) return e->ival == 5 || e->ival == 7 ? "delete" : "delete[]";
    if (n == "__ftl_printf" || n == "__ftl_osb_take" || n == "__ftl_out_begin" || n.starts_with("__ftl_put_")) return "printf";
    if (n.starts_with("__ftl_scan")) return "scanf";
    if (n.find("operator<<") != StringView::npos) return "<<";
    for (const char* t : table)
        if (n == t) return t;
    return nullptr;
}

// Signals that the program causes itself, by something that is wrong. It cannot go on after them anyway
static bool of_a_crash(i64 sig) {
    static const int all[] = {4, 5, 6, 7, 8, 11, 31};  // SIGILL, SIGTRAP, SIGABRT, SIGBUS, SIGFPE, SIGSEGV, SIGSYS
    return std::find(std::begin(all), std::end(all), sig) != std::end(all);
}

// A function that handles a signal calls one of the library's
void Exec::handler_calls(const Expr* e) {
    if (!e || e->kind != ExprKind::Call || !e->fn) return;
    const Func* g = e->fn;
    while (g->link) g = g->link;
    if (g->dispatcher || g->dispatch_of() || (g->body && !g->runtime)) return;
    if (const char* n = not_in_handler(e))
        report(479, e->loc, String("'") + n + "' in a function that handles a signal: the signal can come while '" + n + "' is at work already",
               {{handling->at, "the function is told to handle the signal here"}}, handling->crash);
}

// It looks at a global variable, or changes it
void Exec::handler_uses(const Val& p, const Val& n) {
    if (p.k != VK::Ptr || obj(p.obj).kind != OK::Global || !obj(p.obj).var) return;
    const Rng r = offset(p), size = range(n, Types::ulong_type);
    const Part q{obj(p.obj).var, i64(max<i128>(r.lo, 0)), i64(min<i128>(r.hi + (n.k == VK::Int ? size.hi : 1), INT64_MAX))};
    for (const Part& o : in_handler)
        if (o.var == q.var && o.lo <= q.lo && o.hi >= q.hi) return;
    in_handler.push_back(q);
}

void Exec::handler(const Val& sig, const Val& h, const Expr* e) {
    if (sig.cint()) std::erase_if(handlers, [&](const Handler& s) { return s.sig == sig.i; });
    else handlers.clear();
    const Func* f = func_of(h);
    if (!f || f->runtime) return;
    SrcLoc at = user_loc(e->loc);
    handlers.push_back({sig.cint() ? sig.i : -1, f, at});
    set_handler({f, at, sig.cint() && of_a_crash(sig.i)});
}

// The handlers that a function sets, without asking whether it ever comes to that
void Exec::handlers_of(const Func* f) {
    each_expr(f->body, [&](const Expr* e) {
        const Func* g = e->kind == ExprKind::Call ? e->fn : nullptr;
        while (g && g->link) g = g->link;
        if (!g || (g->body && !g->runtime) || interner().name(g->name) != "signal" || e->cargs().size() < 2) return;
        const Expr *sig = e->cargs()[0], *h = e->cargs()[1];
        while (h->kind == ExprKind::Cast || h->kind == ExprKind::AddrOf) h = h->a;
        // the function: by itself, by its number, or by the variable that stands for its address
        auto number = [](const Expr* x) { return x->kind == ExprKind::Int ? Val::num(x->ival) : Val(); };
        handler(number(sig), h->kind == ExprKind::FuncRef ? Val::num(h->fn->id) : h->kind == ExprKind::Var && h->var->global ? Val::ptr(global_obj(h->var)) : number(h), e);
    });
}

// A signal can come in the middle of what is done here. That is wrong if the function that handles it uses the same variable,
// which shows later
void Exec::written_under_handler(const Val& p, i64 size, const Expr* e) {
    if (p.k != VK::Ptr || lib() || far_fetched || doubtful(0, 0)) return;
    const Obj& o = obj(p.obj);
    if (o.kind != OK::Global || !o.var || (is_volatile(o.var) && (o.var->ty->is_scalar() || o.var->ty->vol))) return;
    if (e->a && e->a->ty && (e->a->ty->vol || e->a->ty->atomic)) return;
    for (const Frame& f : frames)
        for (const Handler& h : handlers)
            if (f.f == h.f) return;
    const Rng r = offset(p);
    const SrcLoc at = user_loc(e->loc);
    for (const Handler& h : handlers) {
        if (of_a_crash(h.sig)) continue;
        Race q{{}, h.f, {o.var, i64(max<i128>(r.lo, 0)), i64(min<i128>(r.hi + size, INT64_MAX))}};
        q.f.cwe = 364, q.f.at = at;
        if (!raced.insert(q.key()).second) continue;
        q.f.text = "a signal can come right before or after " + name(p) + " changes here, and '" + String(interner().name(h.f->name)) + "' uses it: turn the signal off, or make it "
                   + "a 'volatile sig_atomic_t'";
        q.f.notes.push_back({h.at, "the signal is turned on here"});
        races.push_back(std::move(q));
    }
}

// Looks at each function that handles a signal by itself. It can come at any time, and may only do little
void Exec::look_at_handlers() {
    for (usize k = 0; k < signals.size() && k < 100; ++k) {
        const Signal s = signals[k];
        handling = &s, in_handler.clear();
        run_entry(s.f);
        if (!exchange(facts.complete, true)) followed_partly({s.f});
        handling = nullptr;
        if (s.crash) continue;
        Vec<Pair<Part, usize>> said;  // which part of which variable, and where in `found`
        for (Race& r : races) {
            if (r.handler != s.f || std::none_of(in_handler.begin(), in_handler.end(), [&](const Part& p) { return p.meets(r.part); })) continue;
            auto it = std::find_if(said.begin(), said.end(), [&](const auto& p) { return p.first.meets(r.part); });
            if (it != said.end()) {
                if (Notes& n = found[it->second].notes; n.size() < 5) n.push_back({r.f.at, "it changes here, too"});
            } else if (told.insert(Finding::key(364, r.f.at)).second) {
                said.push_back({r.part, found.size()}), found.push_back(std::move(r.f));
            }
        }
    }
}

// A name of a file that comes from outside can name any file
void Exec::path(const Val& p, u32 w, const Expr* e, const char* what, bool opens) {
    Val q = p;
    if (use(q, e)) return;
    if (q.zero() || q.k == VK::Unk) usable(q, Acc::Read, e, what);
    if (halt != Halt::No) return;
    i64 where;
    if (Obj* o = target(q, &where); o && !lib()) {
        for (const Looked& l : looked)
            if (l.obj == q.obj && l.at == where && l.ver == o->ver) {
                hint(367, e->loc, String("'") + what + "' uses a name that '" + l.how + "' has asked about: in between, another file can have taken its place", {{l.loc, "it asks here"}});
                break;
            }
        if (opens && o->made_up)
            report(377, e->loc, String("'") + what + "' opens a file under a name that '" + o->made_up + "' made up: somebody else can put a file or a link there first. Use 'mkstemp', or O_EXCL",
                   {{o->made_up_at, "the name is made up here"}});
        for (TempFile& f : temps) f.removed |= !opens && f.obj == q.obj && f.at == where;
    }
    if (q.k == VK::Ptr) length(q, w, e, what);
    if (halt != Halt::No || !(text_from(q, w) & FromInput) || (text_from(q, w) & FromArgs)) return;
    i64 at;
    Obj* o = target(q, &at);
    bool fixed = o && !o->opaque && !o->scalar && state(*o, at) == BKnown && o->b[usize(at)];
    if (fixed)
        hint(23, e->loc, String("the end of the file name for '") + what + "' comes from outside: with '../' in it, it leaves the folder that it should stay in");
    else
        hint(36, e->loc, String("the file name for '") + what + "' comes from outside: it can name any file");
}

// A variable of the environment gets a value, or NAME=VALUE is there in one text
void Exec::sets_environment(const Val& name, const Val& value, u32 w, const Expr* e) {
    if (text_from(name, w) & FromInput || !known_from(name, w) || begins(name, "PATH") || begins(name, "LD_") || begins(name, "IFS")) misused(427, e->loc, "the environment that this sets comes from outside: a PATH from there makes later commands start other programs", text_from(value, w));
}

// What a shell runs
void Exec::command(const Val& p, u32 w, const Expr* e, const char* what) {
    Val q = p;
    if (use(q, e)) return;
    if (q.k == VK::Ptr) length(q, w, e, what);
    if (halt != Halt::No) return;
    if (text_from(q, w) & FromCode)
        return void(report(506, e->loc, String("'") + what + "' runs a command that stands in the program in a hidden form: whoever reads the program does not see what it does"));
    if (const Src from = text_from(q, w); from & FromInput)
        return void(misused(78, e->loc, String("the command that '") + what + "' runs comes from outside, at least in part: it can hold any other command as well", from));
    String s;
    if (q.k == VK::Ptr && constant_text(q, s, text_width(q, w))) {
        usize n = s.find(' ');
        String first = s.substr(0, n);
        if (!first.empty() && first.find('/') == String::npos)
            hint(426, e->loc, String("'") + what + "' looks for '" + first + "' in the folders of PATH, which can hold another program of that name: "
                                    + "give its whole path");
    }
}

static Val run_command(X& x, A& a, const char* what, u32 w = 1) {
    x.command(a[0], w, a.e, what);
    return {};
}

// execl and the others: the first argument is the program, then its arguments
Val replace_program(X& x, A& a, const char* what, bool list, bool search) {
    Val p = a[0];
    if (x.use(p, a.e)) return {};
    if (x.halt != Halt::No) return {};
    String prog;
    bool known = x.constant_text(p, prog, x.text_width(p, 1));
    bool shell = known && (prog.ends_with("sh") || prog.ends_with("cmd.exe"));
    Src from = x.text_from(p);
    Src tainted = 0;
    auto look = [&](const Val& v) {
        if (v.k == VK::Ptr) tainted |= x.text_from(v);
    };
    if (list) {
        for (usize k = 1; k + 1 < a.n(); ++k) look(a[k]);
        const Val& va = a[a.n() - 1];
        if (va.k == VK::Ptr)
            for (usize k = 0; k < 16; ++k) {
                Val v = x.vararg(va, k, nullptr, a.e, what);
                if (v.k != VK::Ptr) break;
                look(v);
            }
    } else if (a[1].k == VK::Ptr) {
        for (i64 k = 0; k < 16; ++k) {
            const Obj& o = x.obj(a[1].obj);
            if (o.size >= 0 && a[1].i + k * 8 + 8 > o.size) break;
            Val at = a[1];
            at.i += k * 8;
            Val v = x.load(at, Types::ulong_type, a.e);
            if (v.k != VK::Ptr) break;
            look(v);
        }
    }
    if (from & FromInput)
        x.hint(78, a.e->loc, String("the program that '") + what + "' starts is chosen from outside");
    else if (tainted & FromInput && shell)
        x.misused(78, a.e->loc, String("the command that '") + what + "' gives to the shell comes from outside: it can hold any other command as well", tainted);
    else if (tainted & FromInput)
        x.hint(78, a.e->loc, String("an argument of the program that '") + what + "' starts comes from outside");
    else if (known && search && !prog.empty() && prog.find('/') == String::npos)
        x.hint(426, a.e->loc, String("'") + what + "' looks for '" + prog + "' in the folders of PATH, which can hold another program of that name: give its whole path");
    return x.fresh(Types::int_type, FromSystem, false, a.e->loc, -1, 0);
}

// n bytes from outside go to p. Not more than what is there, and maybe fewer
Val input_bytes(X& x, A& a, const Val& p, const Val& n, const char* what, bool count, const Val& unit) {
    Val len = n, d = p;
    const Resource* source = x.res_of(a[count ? 3 : 0]);
    const Src from = x.read_from(a[count ? 3 : 0], !StringView(what).ends_with("read") ? FromInput | FromWire : count ? FromInput | FromSome : of_kernel);
    const bool kernel = from & FromKernel;
    if (source && source->accepted) x.served[source->accepted] = true;
    if (x.use(len, a.e) | x.use(d, a.e)) return x.fresh(Types::long_type, FromInput, false, a.e->loc, -1, INT64_MAX);
    ++x.reads;
    if (!x.region(d, len, Acc::Write, a.e, what) || x.halt != Halt::No) {
        if (d.k == VK::Ptr && x.halt == Halt::No && x.obj(d.obj).kind != OK::Text) x.blur_near(d, most_bytes, FromInput);
        return x.fresh(Types::long_type, Src(FromInput | FromSystem), false, a.e->loc, -1, INT32_MAX);
    }
    Rng r = x.range(len, Types::ulong_type);
    if (d.k == VK::Ptr) {
        i64 at;
        if (Obj* o = x.target(d, &at)) {
            x.blur_near(d, r.hi, from);
            if (o->scalar && at == 0 && r.hi >= o->size && o->ty && (o->ty->is_integer() || o->ty->is_float()))
                o->v = x.fresh(o->ty, from, !kernel, x.user_loc(a.e->loc));  // a number that can be anything
            else if (o->scalar && at == 0 && r.hi >= o->size && o->ty && o->ty->is_ptr())
                o->v = Val::unk(from), o->v.given = !kernel;
        } else x.blur_near(d, r.hi, from);
    }
    i128 u = max<i128>(unit.cint() ? unit.i : 1, 1);
    const Src told = kernel ? FromSystem : Src(FromInput | FromSystem);
    const Ends real{true, !len.sym || x.ends(len).hi};
    Val got = count ? x.fresh(Types::ulong_type, told, real, x.user_loc(a.e->loc), 0, r.hi / u)
                    : x.fresh(Types::long_type, told, real, x.user_loc(a.e->loc), -1, min<i128>(r.hi, INT64_MAX));
    if (u == 1 || count) x.at_most(got, u == 1 ? len : a[2]);
    return got;
}

static Val input_line(X& x, A& a, u32 w, const char* what) {
    Val p = a[0], n = a[1], len = n;
    if (x.use(p, a.e) | x.use(n, a.e)) return p;
    ++x.reads;
    if (w > 1) len = x.arith(ExprKind::Mul, n, Val::num(w), Types::long_type, a.e), len.neg = n.neg;
    if (n.k == VK::Int && x.range(n, Types::int_type).hi <= 0) return Val::num(0);
    bool ok = x.region(p, len, Acc::Write, a.e, what);
    if (x.halt != Halt::No) return {};
    if (p.k != VK::Ptr) return Val::unk(FromInput);
    i64 all = x.obj(p.obj).size < 0 ? most_bytes : x.obj(p.obj).size;
    const Src from = x.read_from(a[2], FromInput | FromSome);
    const bool kernel = from & FromKernel;
    const i64 most = ok ? i64(min<i128>(x.range(len, Types::long_type).hi, all)) : all;
    if (kernel) x.blur_near(p, most, from);
    else x.input_text(p, most, w, from);
    p.nul = x.new_sym({0, 1}, Types::int_type, kernel ? of_kernel : FromSystem, !kernel, x.user_loc(a.e->loc));
    x.syms[p.nul].isnull = true;
    return p;
}

// A text from outside that can have any length
Val Exec::outside_text(const Expr* e, bool may_be_null, Src from) {
    u32 id = new_obj(OK::Other, -1, user_loc(e->loc));
    Obj& o = obj(id);
    o.fill = from & FromInput ? BInputZ : BUnk, o.opaque = o.fill == BUnk, o.endless = true, o.fill_from = from;
    Val p = Val::ptr(id);
    p.from = from;
    if (may_be_null) {
        p.nul = new_sym({0, 1}, Types::int_type, FromSystem, true, user_loc(e->loc));
        syms[p.nul].isnull = true, syms[p.nul].from = FromSystem;
    }
    return p;
}

// It stays the same until the program changes it
Val from_environment(X& x, A& a) {
    String name;
    bool known = x.constant_text(a[0], name);
    if (known)
        for (const auto& v : x.environment)
            if (v.first == name) return v.second;
    Val p = x.outside_text(a.e, true, Src(FromInput | FromEnv));
    if (known) x.environment.push_back({name, p});
    return p;
}

static Val put_number(X& x, A& a, const Type* t) {
    ++x.reads;
    x.scan_count++;
    x.store(a[a.n() - 1], t, x.fresh(t, FromInput, true, x.user_loc(a.e->loc)), a.e);
    return {};
}

// ---- threads ------------------------------------------------------------------------------------------------------

// The thread runs where it is started, to its end or until it waits for others
static void run_thread(X& x, const Val& f, const Val& arg, const Expr* e) {
    if (!f.cint() && !x.own_func(f)) return;
    Vec<Val> args{arg};
    u32 outer = exchange(x.thread, ++x.threads);
    long began = exchange(x.thread_began, x.steps);
    usize depth = x.frames.size(), mark = x.env.size(), base = x.env_base;
    x.unjoined.push_back(x.thread), x.started.push_back(x.func_of(f));
    for (X::Touch& t : x.touches)
        if (t.thread == outer || t.seen & X::bit(outer)) t.seen |= X::bit(x.thread);
    x.call_pointed(f, args, e);
    if (x.halt == Halt::Thread) {
        x.halt = Halt::No;
        while (x.frames.size() > depth) x.frames.pop_back();
        x.env.resize(mark), x.env_base = base;
    }
    x.thread = outer, x.thread_began = began;
    if (x.alone && x.halt == Halt::No) x.cut = true, x.end_way();
}

// pthread_create
static Val start_thread(X& x, A& a) {
    Val h = x.fresh(Types::ulong_type, FromSystem, false, a.e->loc, 1, INT64_MAX);
    x.handles.push_back({0, h.sym, x.threads + 1, a[0].k != VK::Ptr});
    x.store(a[0], Types::ulong_type, h, a.e);
    run_thread(x, a[2], a[3], a.e);
    return Val::num(0);
}

// What all others are built on: the function, what it is given, the size of the stack, and where to put the handle
static Val create_thread(X& x, A& a) {
    u32 id = x.new_obj(OK::Other, -1, x.user_loc(a.e->loc));
    x.obj(id).opaque = true;
    x.handles.push_back({id, 0, x.threads + 1, false});
    if (a[3].k == VK::Ptr) x.store(a[3], Types::ulong_type, Val::ptr(id), a.e);
    run_thread(x, a[0], a[1], a.e);
    return Val::ptr(id);
}

static Val join_thread(X& x, A& a) {
    bool found = false;
    for (const X::Handle& h : x.handles)
        if (a[0].k == VK::Ptr ? h.obj == a[0].obj : a[0].k == VK::Int && a[0].sym && h.sym == a[0].sym)
            std::erase(x.unjoined, h.thread), found = true;
    if (!found) x.unjoined.clear();
    x.forget_ended();
    x.wake_up();
    if (a[1].k == VK::Ptr) x.store(a[1], Types::ulong_type, Val(), a.e);
    return Val::num(0);
}

// Whether threads can meet at p: a lock of the library's own says nothing about what the program does
bool Exec::meeting(const Val& p) const { return threads && p.k == VK::Ptr && !p.sym && !lib_own(p); }

bool Exec::lib_own(const Val& p) const {
    if (p.k != VK::Ptr) return false;
    const Obj& o = obj(p.obj);
    return o.kind == OK::Global && o.var && (!o.var->loc.line || StringView(interner().name(o.var->name)).starts_with("__ftl_"));
}

void Exec::hands_on(const Val& p) {
    if (!meeting(p)) return;
    for (Handed& h : handed)
        if (h.obj == p.obj && h.at == p.i && h.thread == thread) return void(h.touches = touches.size());
    handed.push_back({p.obj, p.i, thread, touches.size()});
}

void Exec::takes_over(const Val& p) {
    if (!meeting(p)) return;
    wake_up();
    for (const Handed& h : handed)
        if (h.obj == p.obj && h.at == p.i && h.thread != thread)
            for (usize k = 0; k < min(h.touches, touches.size()); ++k)
                if (touches[k].thread == h.thread || touches[k].seen & bit(h.thread)) touches[k].seen |= bit(thread);
}

// What threads share can be different from now on, first of all this
void Exec::others_work(const Val& what) {
    others = thread ? All : max(others, Started);
    Vec<u32> seen;
    for (const auto& g : order)
        if (g.first->loc.line && others_change(g.first)) seen.push_back(g.second);
    for (u32 id : seen) havoc(Val::ptr(id));
    havoc(what), wild(nullptr);
}

// The thread waits until somebody changes this. Whoever started it goes on in the meantime. What the thread does later is
// looked at on a way of its own, because nobody knows what the others have done until then
void Exec::waits_for_others(const Val& what, const Expr* e) {
    ++watches;
    if (thread) {
        bool later = fork(e);
        if (halt != Halt::No) return;
        if (!later) {
            asleep = true, slept_on = what;
            return end_way(Halt::Thread);
        }
        alone = true;
    }
    others_work(what);
}

// The threads that wait may have gone on
void Exec::wake_up() {
    if (!asleep || thread) return;
    others_work(slept_on);
}

// The mutex at p. It is open while it is locked
u32 Exec::lock_at(const Val& p, const Expr* e) {
    if (p.k != VK::Ptr || p.sym) return 0;
    for (const LockAt& l : locks)
        if (l.obj == p.obj && l.at == p.i && l.began == obj(p.obj).began) return l.res;
    if (!e) return 0;
    u32 r = new_res(Resource::Lock, "pthread_mutex_lock", e);
    res[r].state = Resource::Closed;
    locks.push_back({p.obj, p.i, obj(p.obj).began, r});
    return r;
}

// Whether a mutex is taken is also in its first four bytes, where the functions that are not known here look for it
static void set_word(X& x, const Val& p, i64 value, const Expr* e) {
    bool was = exchange(x.atomic, true);
    x.store(p, Types::int_type, Val::num(value), e);
    x.atomic = was;
}

static Val wait_for_others(X& x, A& a) {
    u32 r = x.lock_at(a[1], nullptr);
    if (r) x.res[r].state = Resource::Closed;
    x.hands_on(a[1]);
    x.waits_for_others(a[0], a.e);
    if (x.halt != Halt::No) return Val();
    if (r) x.res[r].state = Resource::Open, x.res[r].holder = x.thread;
    if (a[1].k == VK::Ptr) set_word(x, a[1], 1, a.e);
    x.takes_over(a[1]);
    return a[2].cint() && a[2].i < 0 ? Val::num(0) : x.fresh(Types::long_type, FromSystem, true, a.e->loc, -110, 0);
}

static Val lock(X& x, A& a, bool on) {
    Val p = a[0];
    bool c = StringView(interner().name(a.f->name)).starts_with("pthread");  // and not the inside of a mutex
    if (!x.usable(p, Acc::Write, a.e, c ? on ? "pthread_mutex_lock" : "pthread_mutex_unlock" : nullptr) || p.k != VK::Ptr || p.sym)
        return x.locks_held += on ? 1 : x.locks_held ? -1 : 0, Val::num(0);
    bool first = !x.lock_at(p, nullptr);
    u32 id = x.lock_at(p, a.e);
    if (first && c)
        if (Val k = x.arith(ExprKind::Add, p, Val::num(4), Types::long_type, a.e); x.state(x.obj(p.obj), k.i) == BKnown)
            if (Val kind = x.load(k, Types::int_type, a.e); kind.cint()) x.res[id].kind_of_lock = u8(kind.i & 3);
    on ? x.takes_over(p) : x.hands_on(p);
    SrcLoc at = x.outside(a.e->loc);
    Resource& r = x.res[id];
    // when it was never locked before, that rests on every guess so far
    X::On rests(x, r.since, r.since || x.made.empty() ? r.tied : X::several);
    if (on) {
        if (r.state == Resource::Open && r.holder == x.thread) {
            if (r.kind_of_lock == 1) return ++r.depth, Val::num(0);
            if (r.kind_of_lock == 2) return Val::num(35);
            x.report(764, at, "this locks what is locked already, which waits forever", {{r.made, "it was locked here"}});
        }
        r.state = Resource::Open, r.made = at, r.holder = x.thread;
    } else {
        // a function that nothing in the program calls may be there to unlock what somebody else has locked
        if (r.state == Resource::Open) {
            if (r.depth) return --r.depth, Val::num(0);
            x.let_go.insert(X::place(r.made));
        } else if (r.kind_of_lock == 2) return Val::num(1);
        else if (r.gone.line) x.report(832, at, "this unlocks what is not locked", {{r.gone, "it was unlocked here"}});
        else if (x.entry == x.start) x.report(832, at, "this unlocks what is not locked");
        r.state = Resource::Closed, r.gone = at;
    }
    r.since = x.epoch, r.tied = x.tied();
    set_word(x, p, on, a.e);
    return Val::num(0);
}

// It is locked afterwards, or it was locked by somebody else
static Val try_lock(X& x, A& a) {
    Val p = a[0];
    bool c = StringView(interner().name(a.f->name)).starts_with("pthread");
    i64 yes = !c, no = c ? 16 : 0;
    u32 r = x.lock_at(p, nullptr);
    if (r && x.res[r].state == Resource::Open && x.res[r].holder == x.thread && x.res[r].kind_of_lock != 1) return Val::num(no);
    if (p.k != VK::Ptr || p.sym) return x.fresh(Types::int_type, FromSystem, true, a.e->loc, min(yes, no), max(yes, no));
    bool got = x.fork(a.e);
    if (x.halt != Halt::No) return Val();
    if (got) lock(x, a, true);
    return Val::num(got ? yes : no);
}

static Val init_mutex(X& x, A& a) {
    Val p = a[0], kind = a[1].k == VK::Ptr ? x.load(a[1], Types::int_type, a.e) : Val::num(0);
    if (p.k != VK::Ptr) return Val::num(0);
    set_word(x, p, 0, a.e);
    i64 k = kind.cint() && (kind.i & 3) != 3 ? kind.i & 3 : 0;
    set_word(x, x.arith(ExprKind::Add, p, Val::num(4), Types::long_type, a.e), k, a.e);
    if (u32 r = x.lock_at(p, nullptr)) x.res[r].state = Resource::Closed, x.res[r].depth = 0, x.res[r].kind_of_lock = u8(k);
    return Val::num(0);
}

// What a thread did that has ended can meet nothing any more
void Exec::forget_ended() {
    if (asleep) return;
    Vec<usize> at(touches.size() + 1);
    usize n = 0;
    for (usize k = 0; k < touches.size(); ++k) {
        at[k] = n;
        if (std::find(unjoined.begin(), unjoined.end(), touches[k].thread) != unjoined.end()) touches[n++] = touches[k];
    }
    at[touches.size()] = n;
    touches.resize(n);
    for (Handed& h : handed) h.touches = at[min(h.touches, at.size() - 1)];
    for (usize& k : building) k = at[min(k, at.size() - 1)];
}

// Another thread, or main, touches something that all of them see
void Exec::touch(const Val& p, u32 size, Acc how, const Expr* e) {
    u32 id = p.obj;
    const Obj& o = obj(id);
    i64 lo = p.sym ? 0 : p.i, hi = p.sym ? INT64_MAX : p.i + size;
    // what a thread made for itself is its own
    if (o.kind == OK::Text || o.kind == OK::Stream || lib() || !frames.size() || atomic || alone || (o.var && o.var->tls) || (e && is_volatile(e))) return;
    if (o.kind != OK::Global && (thread ? o.began >= thread_began : unjoined.empty())) return;
    u8 locked = locks_held > 0 ? 2 : 0;
    u32 lock_in = 0;
    for (const LockAt& l : locks)
        if (res[l.res].state == Resource::Open && res[l.res].holder == thread) locked |= 1, lock_in = l.obj;
    for (Touch& t : touches) {
        if (t.obj != id || t.thread == thread || t.hi <= lo || hi <= t.lo || (how == Acc::Read && !t.write) || t.seen & bit(thread)) continue;
        if (locked && t.locked && (locked | t.locked) & 2) continue;  // that can be the same mutex
        // did the other one come to an end before this one began?
        bool runs = false;
        for (u32 u : unjoined) runs |= u == t.thread;
        if (!thread)
            for (const Handle& h : handles) runs &= h.thread != t.thread || !(h.away || (h.obj && obj(h.obj).loose));
        if (!runs) continue;
        u32 why = rather(t.tied, rests_on(p));  // that both mean the same place
        // each of them has a lock of its own in the same array: that may well go with what each of them does
        if (lock_in && lock_in == t.lock_in) why = rather(why, rather(t.open, tied()));
        On on(*this, p.origin, why);
        report(366, e ? e->loc : SrcLoc{}, "two threads use " + name(Val::ptr(id)) + " at the same time, and nothing keeps them apart", {{t.at, "the other one uses it here"}});
        return;
    }
    if (thread && touches.size() < 200) touches.push_back({id, thread, lo, hi, how == Acc::Write, locked, lock_in, rests_on(p), tied(), 0, e ? user_loc(e->loc) : SrcLoc{}});
}

// ---- C++ streams ----------------------------------------------------------------------------------------------------

static Val same_stream(X&, A& a) {
    Val p = a[0];
    p.nul = 0;
    return p;
}

static const Type* pointee(const Func* f, usize k) {
    const Type* t = k < f->ty->params.size() ? f->ty->params[k] : nullptr;
    return t && (t->is_ptr() || t->kind == TypeKind::Ref) ? t->base : nullptr;
}

// Where what can be read from a stream comes from
static Src source_of(X& x, const Val& stream) {
    return stream.k == VK::Ptr && x.obj(stream.obj).text_stream ? Src(x.obj(stream.obj).fill_from & (of_text | FromInput)) : Src(FromInput);
}

// >> into a number, an array of characters, or a string
static Val stream_in(X& x, A& a) {
    ++x.reads;
    const Src from = source_of(x, a[0]);
    usize k = a.n() - 1;
    const Type* t = pointee(a.f, k);
    Val p = a[k];
    if (t && t->kind == TypeKind::Array) {
        if (a[0].k == VK::Ptr && !exchange(x.obj(a[0].obj).width_set, false) && !x.lib())
            x.hint(676, a.e->loc, "'>>' reads a word of any length into " + x.name(p) + " where the library is older than C++20: set the width of the stream before");
        x.input_text(p, t->size, t->base->size, from);
    } else if (t && t->is_scalar()) {
        if (t->size == 1 && a.f->ty->params[k]->kind != TypeKind::Ref && p.k == VK::Ptr) {
            // a pointer to characters: any number of them
            if (x.usable(p, Acc::Write, a.e, ">>") && x.obj(p.obj).size >= 0)
                x.report(past_end(x.obj(p.obj)), a.e->loc, "'>>' puts a word of any length into " + x.name(p) + ": set the width of the stream");
            x.input_text(p, x.obj(p.obj).size < 0 ? most_bytes : x.obj(p.obj).size, 1, from);
        } else {
            x.store(p, t, x.fresh(t, from, from != 0, x.user_loc(a.e->loc)), a.e);
        }
    } else {
        x.havoc(p);
        if (p.k == VK::Ptr) x.obj(p.obj).fill_from |= from;
    }
    return same_stream(x, a);
}

// << of a text reads it to its end
static Val stream_out(X& x, A& a) {
    usize k = a.n() - 1;
    const Type* t = pointee(a.f, k);
    Val p = a[k];
    x.use(p, a.e);
    if (t && p.k == VK::Ptr && (t->size == 1 || t->size == 4) && t->is_integer() && a.f->ty->params[k]->kind != TypeKind::Ref) {
        Src from = x.text_from(p, t->size);
        x.shown(p, from, a.e, "<<");
        if (a[0].k == VK::Ptr) x.obj(a[0].obj).fill_from |= from;
        x.length(p, t->size, a.e, "<<");
    } else if (a[0].k == VK::Ptr && x.obj(a[0].obj).kind == OK::Global) {
        x.whole_random(p, "<<");
    }
    return same_stream(x, a);
}

// Asks a file where it is, or tells it where to go. A pipe or a terminal has no places, but what worked once works again
static Val in_file(X& x, A& a, const Type* t, i128 most) {
    const Val& f = a[0];
    const bool can = std::any_of(x.places.begin(), x.places.end(), [&](const X::Asked& q) {
        return q.file.k == f.k && q.file.obj == f.obj && q.file.sym == f.sym && q.file.nul == f.nul && q.file.res == f.res && q.file.i == f.i && x.syms[q.answer].r.lo >= 0;
    });
    const Val v = x.fresh(t, FromSystem, true, a.e->loc, can ? 0 : -1, most);
    if (!can && v.sym) x.places.push_back({f, v.sym});
    return v;
}
static Val file_place(X& x, A& a) { return in_file(x, a, Types::long_type, i128{1} << 50); }  // far from the end of what a long can hold
static Val go_there(X& x, A& a) { return in_file(x, a, Types::int_type, 0); }

// The whole name of a file or a folder goes to p, or to new memory when that is null. There is room for size bytes. Returns
// a null pointer when there is no such file. Whoever does not look at that knows that there is one
static Val whole_path(X& x, A& a, Val p, const Val& size, Src from, const char* what) {
    const i64 n = size.zero() ? 4096 : i64(min<i128>(x.range(size, Types::ulong_type).hi, 4096));
    if (!p.zero() && !x.region(p, size, Acc::Write, a.e, what)) return p;
    const bool there = x.halt == Halt::No && n > 1 && x.fork(a.e);
    if (x.halt != Halt::No || (!there && p.zero())) return Val::num(0);
    if (p.zero()) p = x.heap(Val::num(n), How::Malloc, a.e, false, false);
    if (p.k != VK::Ptr) return there ? p : Val::num(0);
    x.printed(p, n, 1, from, true), x.store(p, Types::char_type, Val::num('/'), a.e);
    return x.known_length(p, 1, x.fresh(Types::int_type, 0, false, a.e->loc, 1, max<i64>(n - 1, 1))), there ? p : Val::num(0);
}

// The text in a stream, or where it has got to
static Val stream_value(X& x, A& a) {
    const Type* t = a.f->ty->base;
    if (t->is_integer()) return t->size == 8 ? file_place(x, a) : x.fresh(t, FromSystem, true, a.e->loc);
    if (!t->is_aggregate()) return {};
    x.havoc(a[0]);
    if (a.n() > 1 && a[0].k == VK::Ptr && a[1].k == VK::Ptr) x.obj(a[0].obj).fill_from |= x.obj(a[1].obj).fill_from;
    return a[0];
}

// The text that a stream is made of or opened with, and the size of its characters, or 0 when there is none
static u32 stream_text(X& x, A& a, Val& p) {
    for (usize k = 1; k < a.n(); ++k) {
        // a pointer, an array, a reference to a pointer, or a string. What a pointer to a struct leads to is no text
        const Type* t = pointee(a.f, k);
        p = a[k];
        if (!t || (t->is_struct() && a.f->ty->params[k]->is_ptr())) continue;
        if (t->kind == TypeKind::Array) t = t->base;
        else if (t->is_ptr() || t->is_struct()) p = x.load(p, Types::char_type->is_integer() ? a.f->ty->params[k] : nullptr, a.e), t = t->is_ptr() ? t->base : Types::char_type;
        if (t->is_integer()) return t->size;
    }
    return 0;
}

static Val stream_open(X& x, A& a) {
    Val p;
    if (u32 w = stream_text(x, a, p)) x.path(p, w, a.e, "open");
    return {};
}

static void new_stream(X& x, A& a) {
    // when the file is compiled by itself, an object that is deleted is asked for its class
    if (const Type* t = pointee(a.f, 0); t && !x.prog.class_numbers.empty() && a[0].k == VK::Ptr) x.blur(a[0].obj, a[0].i, t->size, 0);
}

static Val stream_made(X& x, A& a) { return new_stream(x, a), stream_open(x, a); }

static Val text_stream_made(X& x, A& a) {
    new_stream(x, a);
    Val p;
    Src from = 0;
    // a program has little reason to take a text apart that is its own
    if (u32 w = stream_text(x, a, p)) from = p.k == VK::Ptr ? x.text_from(p, w) : Src(p.from | FromInput);
    if (a[0].k == VK::Ptr) x.obj(a[0].obj).text_stream = true, x.obj(a[0].obj).fill_from |= from;
    return {};
}

static Val stream_get(X& x, A& a) {
    ++x.reads;
    const Src from = source_of(x, a[0]);
    if (a.n() >= 3 && a[1].k == VK::Ptr) {
        const Type* t = pointee(a.f, 1);
        u32 w = t ? t->size : 1;
        Val len = w == 1 ? a[2] : x.arith(ExprKind::Mul, a[2], Val::num(w), Types::long_type, a.e);
        if (x.region(a[1], len, Acc::Write, a.e, "getline")) x.input_text(a[1], i64(min<i128>(x.range(len, Types::long_type).hi, most_bytes)), w, from);
        return same_stream(x, a);
    }
    if (a.n() == 2 && a[1].k == VK::Ptr) return stream_in(x, a);
    return x.fresh(Types::int_type, from, from != 0, x.user_loc(a.e->loc), -1, 255);
}

Native Exec::stream_native(const Func* f, StringView name) const {
    static const char* const classes[] = {"basic_istream", "basic_ostream", "basic_iostream", "basic_ios", "ios_base", "basic_ifstream", "basic_ofstream", "basic_fstream",
        "basic_streambuf", "basic_filebuf", "basic_stringbuf", "basic_stringstream", "basic_istringstream", "basic_ostringstream", "locale", "Init"};
    auto is_stream = [&](StringView n) {
        for (const char* c : classes)
            if (StringView w = c; n.starts_with(w) && (n.size() == w.size() || n[w.size()] == '<' || n[w.size()] == ':')) return true;
        return false;
    };
    // the name of a method starts with that of its class
    usize depth = 0, cut = StringView::npos;
    for (usize k = 0; k + 1 < name.size(); ++k) {
        if (name[k] == '<' && !(k >= 8 && name.substr(k - 8, 8) == "operator")) ++depth;
        else if (name[k] == '>' && depth) --depth;
        else if (!depth && name[k] == ':' && name[k + 1] == ':') cut = k;
    }
    StringView method = cut == StringView::npos ? name : name.substr(cut + 2);
    auto called = [&](StringView w) { return method.starts_with(w) && (method.size() == w.size() || method[w.size()] == '<'); };
    if (cut != StringView::npos) {
        if (!is_stream(name.substr(0, cut))) return nullptr;
        if (method.starts_with("operator<<")) return stream_out;
        if (method.starts_with("operator>>")) return stream_in;
        if (called("open")) return stream_open;
        if (called("get") || called("getline") || called("read")) return stream_get;
        if (called("width")) return [](X& x, A& a) {
            // the part that all streams have is found through a pointer in the stream
            const Expr* s = a.e->args().empty() ? nullptr : a.e->args()[0];
            while (s && (s->kind == ExprKind::Cast || (s->kind == ExprKind::Member && s->a->kind == ExprKind::Deref))) s = s->kind == ExprKind::Cast ? s->a : s->a->a;
            if (Val p = s && a.n() > 1 ? x.eval(s) : Val(); p.k == VK::Ptr) x.obj(p.obj).width_set = true;
            return x.fresh(Types::long_type, FromSystem, false, a.e->loc, 0, INT32_MAX);
        };
        if (called("put") || called("write") || called("flush") || called("ignore") || called("seekg") || called("seekp")) return same_stream;
        if (name.starts_with("locale")) return [](X& x, A& a) {
            for (usize k = 1; k < a.n(); ++k) x.escapes(a[k]);  // it takes the facets that it gets
            if (a.n() && a[0].k == VK::Ptr) x.blur(a[0].obj, 0, most_bytes, 0);
            return Val();
        };
        if (is_stream(method)) return method.find("string") != StringView::npos ? text_stream_made : stream_made;
        if (method.starts_with("~")) return [](X&, A&) { return Val(); };
        return stream_value;
    }
    const Type* t = pointee(f, 0);
    if (!t || !t->is_struct() || !t->sd || !is_stream(interner().name(t->sd->name))) return nullptr;
    if (method.starts_with("operator<<")) return stream_out;
    if (method.starts_with("operator>>") || called("getline")) return [](X& x, A& a) {
        if (a.n() > 2) {
            ++x.reads, x.havoc(a[1]);
            return same_stream(x, a);
        }
        return stream_in(x, a);
    };
    if (called("endl") || called("ends") || called("flush") || called("ws")) return same_stream;
    return nullptr;
}

// ---- the tables -----------------------------------------------------------------------------------------------------

Val quiet_ok(X& x, A& a) { return x.fresh(Types::int_type, FromSystem, true, a.e->loc, -1, 0); }
static Val nothing(X&, A&) { return {}; }
Val bytes_out(X& x, A& a, const char* what) {
    Val n = a[2];
    if (const Resource* r = x.res_of(a[0]); r && r->socket) x.sent(a[0], a[1], a.e, what);
    if (x.use(n, a.e)) return quiet_ok(x, a);
    x.region(a[1], n, Acc::Read, a.e, what);
    const Val done = x.fresh(Types::long_type, FromSystem, {true, !n.sym || x.ends(n).hi}, a.e->loc, -1, min<i128>(x.range(n, Types::ulong_type).hi, INT64_MAX));
    return x.at_most(done, n), done;
}

// What the system says about a file. Its size is not negative, and far from the end of what a long can hold
static void about_file(X& x, const Val& p, const Expr* arg) {
    x.havoc(p);
    while (arg && arg->kind == ExprKind::Cast) arg = arg->a;
    const Type* t = arg && arg->ty->is_ptr() ? arg->ty->base : nullptr;
    if (!t || !t->is_struct() || !t->sd || p.k != VK::Ptr || p.sym) return;
    static const u32 size = interner().intern("st_size");
    for (const Field& f : t->sd->fields)
        if (f.name == size && f.ty->is_integer()) {
            Val at = p;
            at.i += f.offset, at.blo = at.bhi = 0;
            x.store(at, f.ty, x.fresh(f.ty, 0, false, arg->loc, 0, i128{1} << 50), nullptr);
        }
}

// Some functions of the C library go through a whole file or a whole text. Following them there would take the time that is meant for
// what comes after the call, so the four functions here know what they give back.
// Another computer, a user or a group, or null when the system knows none. The members at these places are texts
static Val looked_up(X& x, A& a, i64 size, std::initializer_list<i64> texts, Src from) {
    u32 id = x.new_obj(OK::Other, size, x.user_loc(a.e->loc));
    x.obj(id).fill = BUnk;
    for (i64 at : texts) x.write(id, at, Types::ulong_type, x.outside_text(a.e, false, from));
    Val p = Val::ptr(id);
    p.nul = x.new_sym({0, 1}, Types::int_type, FromSystem, true, x.user_loc(a.e->loc));
    x.syms[p.nul].isnull = true, x.syms[p.nul].from = FromSystem;
    return p;
}

// getpwnam_r and the like: into memory of the program, and a pointer to it, or null
static Val looked_up_into(X& x, A& a, const char* what) {
    x.store(a[4], Types::ulong_type, Val::num(0), a.e);
    if (x.halt != Halt::No || !x.fork(a.e)) return x.fresh(Types::int_type, FromSystem, true, a.e->loc, 0, 34);
    if (x.region(a[2], a[3], Acc::Write, a.e, what)) x.havoc(a[2]);
    x.havoc(a[1]);
    x.store(a[4], Types::ulong_type, a[1], a.e);
    return Val::num(0);
}

// A text that has to have a certain form. False when it has not. One that is written in the program has it
static bool well_formed(X& x, A& a, const Val& text, const char* what) {
    String s;
    x.length(text, 1, a.e, what);
    return x.halt == Halt::No && (x.constant_text(text, s) || x.fork(a.e));
}

// The address of a computer that stands in a text
static Val address(X& x, A& a, const Val& text, const Val& to, i64 size, const char* what) {
    if (!well_formed(x, a, text, what)) return Val::num(0);
    if (x.region(to, Val::num(size), Acc::Write, a.e, what)) x.blur_near(to, size, 0);
    return Val::num(1);
}

// A byte, or EOF
static Val next_byte(X& x, A& a) {
    ++x.reads;
    Val v = x.fresh(Types::int_type, FromInput, true, x.user_loc(a.e->loc), -1, 255);
    x.syms[v.sym].op = SOp::Byte;
    return v;
}

// A line of any length goes to memory that a[0] points to, and that is made larger for it. a[1] says how much there is. Without another
// line, both stay as they are
static Val whole_line(X& x, A& a) {
    const Val stream = a[a.n() - 1];
    const Src from = x.read_from(stream, FromInput | FromSome);
    ++x.reads;
    if (!x.fork(a.e) || x.halt != Halt::No) return Val::num(-1);
    x.escapes(x.load(a[0], Types::ulong_type, a.e));
    const Val size = x.fresh(Types::ulong_type, 0, false, a.e->loc, 2, INT64_MAX), n = x.fresh(Types::long_type, from, {true, false}, a.e->loc, 1, INT64_MAX - 1);
    const Val p = x.heap(size, How::Malloc, a.e, false, false);
    x.at_most(n, size, 1), x.obj(p.obj).shared = true, x.obj(p.obj).endless = true;
    x.input_text(p, most_bytes, 1, from), x.text_is(p, 1, n, X::Len::Exactly);
    x.store(a[0], Types::ulong_type, p, a.e), x.store(a[1], Types::ulong_type, size, a.e);
    return n;
}

static const NativeEntry input_table[] = {
    {"fgets", [](X& x, A& a) { return input_line(x, a, 1, "fgets"); }},
    {"fgetws", [](X& x, A& a) { return input_line(x, a, 4, "fgetws"); }},
    {"gets", [](X& x, A& a) {
        x.report(242, a.e->loc, "'gets' cannot know how much room there is: use 'fgets'");
        if (a[0].k == VK::Ptr) x.input_text(a[0], x.obj(a[0].obj).size < 0 ? most_bytes : x.obj(a[0].obj).size, 1, FromInput);
        return a[0];
    }},
    {"getchar", next_byte},
    {"getc", next_byte},
    {"fgetc", next_byte},
    {"getwchar", [](X& x, A& a) { return ++x.reads, x.fresh(Types::int_type, FromInput, true, x.user_loc(a.e->loc), -1, 0x10ffff); }},
    {"getwc", [](X& x, A& a) { return ++x.reads, x.fresh(Types::int_type, FromInput, true, x.user_loc(a.e->loc), -1, 0x10ffff); }},
    {"fgetwc", [](X& x, A& a) { return ++x.reads, x.fresh(Types::int_type, FromInput, true, x.user_loc(a.e->loc), -1, 0x10ffff); }},
    {"scanf", [](X& x, A& a) { return x.scanned(a[0], a[1], 1, FromInput, a.e, "scanf"); }},
    {"__ftl_scanf", [](X& x, A& a) { return x.scanned(a[0], a[1], 1, FromInput, a.e, "scanf"); }},
    {"vscanf", [](X& x, A& a) { return x.scanned(a[0], a[1], 1, FromInput, a.e, "vscanf"); }},
    {"wscanf", [](X& x, A& a) { return x.scanned(a[0], a[1], 4, FromInput, a.e, "wscanf"); }},
    {"fscanf", [](X& x, A& a) { return x.scanned(a[1], a[2], 1, x.read_from(a[0], FromInput | FromSome), a.e, "fscanf"); }},
    {"vfscanf", [](X& x, A& a) { return x.scanned(a[1], a[2], 1, x.read_from(a[0], FromInput | FromSome), a.e, "vfscanf"); }},
    {"fwscanf", [](X& x, A& a) { return x.scanned(a[1], a[2], 4, x.read_from(a[0], FromInput | FromSome), a.e, "fwscanf"); }},
    {"sscanf", [](X& x, A& a) { Val p = a[0]; x.use(p, a.e); return x.scanned(a[1], a[2], 1, x.text_from(p), a.e, "sscanf", &p); }},
    {"vsscanf", [](X& x, A& a) { Val p = a[0]; x.use(p, a.e); return x.scanned(a[1], a[2], 1, x.text_from(p), a.e, "vsscanf", &p); }},
    {"swscanf", [](X& x, A& a) { Val p = a[0]; x.use(p, a.e); return x.scanned(a[1], a[2], 4, x.text_from(p, 4), a.e, "swscanf", &p); }},
    // scanf with a constant format, taken apart by the compiler
    {"__ftl_scan_begin", [](X& x, A&) { return x.scan_count = 0, Val::num(0); }},
    {"__ftl_scan_end", [](X& x, A& a) { return x.fresh(Types::int_type, FromSystem, true, a.e->loc, -1, x.scan_count); }},
    {"__ftl_scan_ws", nothing}, {"__ftl_scan_lit", nothing},
    {"__ftl_scan_i32", [](X& x, A& a) { return put_number(x, a, Types::int_type); }},
    {"__ftl_scan_i64", [](X& x, A& a) { return put_number(x, a, Types::long_type); }},
    {"__ftl_scan_f64", [](X& x, A& a) { return put_number(x, a, Types::double_type); }},
    {"__ftl_scan_char", [](X& x, A& a) { return put_number(x, a, Types::char_type); }},
    {"__ftl_scan_word", [](X& x, A& a) {
        Val p = a[a.n() - 1];
        ++x.reads, ++x.scan_count;
        if (p.k != VK::Ptr) return Val();
        if (x.usable(p, Acc::Write, a.e, "scanf") && x.obj(p.obj).size >= 0)
            x.report(past_end(x.obj(p.obj)), a.e->loc, "'scanf' with %s puts a word of any length into " + x.name(p) + ": give it a width");
        x.input_text(p, x.obj(p.obj).size < 0 ? most_bytes : x.obj(p.obj).size, 1, FromInput);
        return Val();
    }},
    {"fread", [](X& x, A& a) {
        Val m = a[1], n = a[2];
        if (x.use(m, a.e) | x.use(n, a.e)) return Val();
        Val len = x.arith(ExprKind::Mul, m, n, Types::ulong_type, a.e);
        len.neg = m.neg | n.neg;
        return input_bytes(x, a, a[0], len, "fread", true, m);
    }},
    {"read", [](X& x, A& a) { return input_bytes(x, a, a[1], a[2], "read", false, Val()); }},
    {"pread", [](X& x, A& a) { return input_bytes(x, a, a[1], a[2], "pread", false, Val()); }},
    {"recv", [](X& x, A& a) { return input_bytes(x, a, a[1], a[2], "recv", false, Val()); }},
    {"recvfrom", [](X& x, A& a) {
        x.havoc(a[4]), x.havoc(a[5]);
        return input_bytes(x, a, a[1], a[2], "recvfrom", false, Val());
    }},
    {"getenv", from_environment}, {"secure_getenv", from_environment},
    {"dlerror", [](X& x, A& a) {  // null when nothing went wrong, and the program may well know that something did
        Val p = Val::unk();
        p.nul = x.new_sym({0, 1}, Types::int_type, 0, false, a.e->loc), x.syms[p.nul].isnull = true;
        return p;
    }},
    {"getline", whole_line}, {"getdelim", whole_line},
    {"feof", [](X& x, A& a) { return x.fresh(Types::int_type, FromSystem, true, a.e->loc, 0, 1); }},
    {"ferror", [](X& x, A& a) { return x.fresh(Types::int_type, FromSystem, true, a.e->loc, 0, 1); }},
};

// What is in the file that has this name
static Src contents_of(X& x, const Val& path, u32 w) {
    if (x.text_from(path, w) & FromKernel || x.begins(path, "/proc/") || x.begins(path, "/sys/") || (x.begins(path, "/dev/") && !x.begins(path, "/dev/std") && !x.begins(path, "/dev/fd") && !x.begins(path, "/dev/tty"))) return of_kernel;
    return FromInput | FromFile | (x.known_from(path, w) ? 0 : FromSome);
}

Val open_by_name(X& x, A& a, const char* what, u32 w) {
    String mode;
    bool fresh = x.constant_text(a[1], mode, w) && mode.find('x') != String::npos;
    x.path(a[0], w, a.e, what, !fresh);
    if (x.halt != Halt::No) return {};
    Val p = open_file(x, a, what);
    x.res[x.obj(p.obj).res].from = contents_of(x, a[0], w);
    if (a[0].k == VK::Ptr && x.obj(a[0].obj).made_up && mode.find('r') == String::npos) temp_file(x, a[0], a.e, what, 0, p.nul);
    return p;
}

Val open_number(X& x, A& a, const char* what, u32 w) {
    bool fresh = a[1].cint() && a[1].i & 0200;  // O_EXCL
    x.path(a[0], w, a.e, what, !fresh);
    if (x.halt != Halt::No) return {};
    Val v = open_fd(x, a, what);
    x.res[v.res].from = contents_of(x, a[0], w);
    if (a[0].k == VK::Ptr && x.obj(a[0].obj).made_up && !(a[1].cint() && !(a[1].i & 0100))) temp_file(x, a[0], a.e, what, v.sym, 0);  // O_CREAT
    return v;
}

// A number for something that the program shares with the kernel or with itself
static Val own_number(X& x, A& a) {
    const Val v = open_fd(x, a, "pipe");
    return x.res[v.res].from = of_kernel, x.res[v.res].escaped = true, v;
}
static Val both_ends(X& x, A& a) {
    for (Val to = a[a.n() > 2 ? 3 : 0]; Val n : {own_number(x, a), own_number(x, a)}) x.limit(n, Types::int_type, 0, INT32_MAX), x.store(to, Types::int_type, n, a.e), to = x.arith(ExprKind::Add, to, Val::num(4), Types::long_type, a.e);
    return quiet_ok(x, a);
}

static const NativeEntry system_table[] = {
    {"fopen", [](X& x, A& a) { return open_by_name(x, a, "fopen", 1); }},
    {"fdopen", [](X& x, A& a) {
        Val p = open_file(x, a, "fdopen");
        for (TempFile& f : x.temps)
            if (f.fd && f.fd == a[0].sym) f.nul = p.nul;
        x.res[x.obj(p.obj).res].from = x.read_from(a[0], FromInput | FromSome);
        if (a[0].k == VK::Int && a[0].res) x.syms[p.nul].revive_res = a[0].res, x.syms[p.nul].escapes = exchange(x.res[a[0].res].escaped, true), x.res[x.obj(p.obj).res].number = a[0].res;
        return p;
    }},
    {"freopen", [](X& x, A& a) {
        x.path(a[0], 1, a.e, "freopen");
        Val p = a[2].k == VK::Ptr ? a[2] : open_file(x, a, "freopen");
        if (Resource* r = x.res_of(p)) r->from = contents_of(x, a[0], 1), r->escaped |= a[2].k != VK::Ptr;  // stdout and the like stay open
        if (a[2].k != VK::Ptr) return p;
        p.nul = x.new_sym({0, 1}, Types::int_type, FromSystem, true, x.user_loc(a.e->loc));
        return x.syms[p.nul].isnull = true, p;
    }},
    {"tmpfile", [](X& x, A& a) { return open_file(x, a, "tmpfile"); }},
    {"fmemopen", [](X& x, A& a) { return open_file(x, a, "fmemopen"); }},
    {"open_memstream", [](X& x, A& a) { return open_text(x, a, "open_memstream"); }},
    {"open_wmemstream", [](X& x, A& a) { return open_text(x, a, "open_wmemstream"); }},
    {"popen", [](X& x, A& a) { return x.command(a[0], 1, a.e, "popen"), open_file(x, a, "popen"); }},
    {"open", [](X& x, A& a) { return open_number(x, a, "open", 1); }},
    {"creat", [](X& x, A& a) { return x.path(a[0], 1, a.e, "creat", true), open_fd(x, a, "creat"); }},
    {"openat", [](X& x, A& a) { return x.path(a[1], 1, a.e, "openat"), open_fd(x, a, "openat"); }},
    {"dup", [](X& x, A& a) {
        const Val v = open_fd(x, a, "dup");
        return x.res[v.res].from = x.read_from(a[0], FromInput | FromSome), v;
    }},
    {"mkstemp", [](X& x, A& a) {
        Val v = open_fd(x, a, "mkstemp");
        return temp_file(x, a[0], a.e, "mkstemp", v.sym, 0), v;
    }},
    {"mktemp", [](X& x, A& a) {
        Val p = a[0];
        if (!x.use(p, a.e)) x.invented(p, a.e, "mktemp");
        return p;
    }},
    {"tmpnam", [](X& x, A& a) {
        Val p = a[0];
        if (p.k == VK::Ptr) x.input_text(p, 20, 1, FromSystem);
        else p = x.outside_text(a.e, true, FromSystem);
        return x.invented(p, a.e, "tmpnam"), p;
    }},
    {"tempnam", [](X& x, A& a) {
        Val p = x.heap(Val(), How::Malloc, a.e, false, true);
        return x.obj(p.obj).fill_from = FromSystem, x.invented(p, a.e, "tempnam"), p;
    }},
    {"inotify_init", own_number}, {"inotify_init1", own_number}, {"eventfd", own_number}, {"timerfd_create", own_number}, {"signalfd", own_number}, {"epoll_create", own_number}, {"epoll_create1", own_number},
    {"pipe", both_ends}, {"pipe2", both_ends}, {"socketpair", both_ends},
    {"socket", [](X& x, A& a) {
        Val v = open_fd(x, a, "socket", true);
        if (v.res && a[1].cint()) x.res[v.res].kind_of_socket = a[1].i & 15;
        if (v.res && a[0].cint() && a[0].i == 16) x.res[v.res].from = of_kernel;  // AF_NETLINK
        return v;
    }},
    {"accept", [](X& x, A& a) {
        if (Resource* r = x.res_of(a[0]); r && r->socket && !r->listening)
            x.report(666, a.e->loc, String("'accept' needs a socket that listens: call '") + (r->bound ? "" : "bind' and '") + "listen' before it", {{r->made, "the socket is made here"}});
        if (a[1].k == VK::Ptr) x.havoc(a[1]);
        Val v = open_fd(x, a, "accept", true);
        if (!x.lib()) x.res[v.res].accepted = a.e, x.served.emplace(a.e, false);
        return v;
    }},
    {"bind", [](X& x, A& a) {
        if (Resource* r = x.res_of(a[0]); r && r->socket) {
            if (r->reuse) x.hint(605, a.e->loc, "with SO_REUSEADDR another program can take over the port that this socket is bound to", {{r->reuse_at, "it is set here"}});
            if (a[1].k == VK::Ptr && !x.lib() && x.load(a[1], Types::ushort_type, a.e).i == 2) {  // AF_INET: the port, and the address
                Val to = a[1];
                to.i += 2;
                Val port = x.load(to, Types::ushort_type, a.e);
                to.i += 2;
                Val ip = x.load(to, Types::uint_type, a.e);
                r->port = port.cint() && ip.cint() ? port.i : 0, r->ip = ip.i;
                for (const Resource& o : x.res)
                    if (&o != r && r->port && o.port == r->port && o.state == Resource::Open && o.kind_of_socket == r->kind_of_socket && (o.ip == r->ip || !o.ip || !r->ip)) {
                        x.report(605, a.e->loc, String("port ") + std::to_string((r->port & 0xff) << 8 | r->port >> 8) + " belongs to another socket already", {{o.bound_at, "it was bound here"}});
                        break;
                    }
            }
            r->bound = true, r->bound_at = x.user_loc(a.e->loc);
        }
        return quiet_ok(x, a);
    }},
    {"listen", [](X& x, A& a) {
        if (Resource* r = x.res_of(a[0]); r && r->socket) {
            if (!r->bound) x.hint(666, a.e->loc, "'listen' on a socket that is not bound to an address: the system chooses one. Call 'bind' before it", {{r->made, "the socket is made here"}});
            r->listening = true;
        }
        return quiet_ok(x, a);
    }},
    {"connect", [](X& x, A& a) {
        if (Resource* r = x.res_of(a[0])) r->connected = true;
        // struct sockaddr_in: the family, the port, and the address
        const Type* half = Types::ushort_type;
        if (a[1].k == VK::Ptr && !x.lib() && x.load(a[1], half, a.e).i == 2) {
            Val to = a[1];
            to.i += 4;
            Val ip = x.load(to, Types::uint_type, a.e);
            if (ip.k == VK::Int && (ip.cint() ? ip.i & 0xff && (ip.i & 0xff) != 127 : (ip.from & FromNet) != 0))
                x.hint(510, a.e->loc, "this connects to an address that is written in the program: whoever has that computer can talk to everyone who runs the program");
        }
        return quiet_ok(x, a);
    }},
    {"setsockopt", [](X& x, A& a) {
        if (Resource* r = x.res_of(a[0]); r && r->socket && a[1].cint() && a[1].i == 1 && a[2].cint() && a[2].i == 2) {
            Val v = a[3].k == VK::Ptr ? x.load(a[3], Types::int_type, a.e) : Val();
            if (!v.zero()) r->reuse = true, r->reuse_at = x.user_loc(a.e->loc);
        }
        return quiet_ok(x, a);
    }},
    {"shutdown", quiet_ok},
    {"send", [](X& x, A& a) { return bytes_out(x, a, "send"); }},
    {"sendto", [](X& x, A& a) { return bytes_out(x, a, "sendto"); }},
    {"write", [](X& x, A& a) { return bytes_out(x, a, "write"); }},
    {"fwrite", [](X& x, A& a) {
        Val m = a[1], n = a[2];
        if (x.use(m, a.e) | x.use(n, a.e)) return Val();
        x.region(a[0], x.arith(ExprKind::Mul, m, n, Types::ulong_type, a.e), Acc::Read, a.e, "fwrite");
        const Val done = x.fresh(Types::ulong_type, FromSystem, {true, !n.sym || x.ends(n).hi}, a.e->loc, 0, n.k == VK::Int ? x.range(n, Types::ulong_type).hi : i128(INT64_MAX));
        return x.at_most(done, n), done;
    }},
    {"fclose", [](X& x, A& a) { return close_it(x, a, "fclose", Resource::Stream); }},
    {"pclose", [](X& x, A& a) { return close_it(x, a, "pclose", Resource::Stream); }},
    {"close", [](X& x, A& a) { return close_it(x, a, "close", Resource::Fd); }},
    {"remove", [](X& x, A& a) { return x.path(a[0], 1, a.e, "remove"), quiet_ok(x, a); }},
    {"unlink", [](X& x, A& a) { return x.path(a[0], 1, a.e, "unlink"), quiet_ok(x, a); }},
    {"rename", [](X& x, A& a) { return x.path(a[0], 1, a.e, "rename"), x.path(a[1], 1, a.e, "rename"), quiet_ok(x, a); }},
    {"mkdir", [](X& x, A& a) { return x.path(a[0], 1, a.e, "mkdir"), quiet_ok(x, a); }},
    {"rmdir", [](X& x, A& a) { return x.path(a[0], 1, a.e, "rmdir"), quiet_ok(x, a); }},
    {"chmod", [](X& x, A& a) { return x.path(a[0], 1, a.e, "chmod"), quiet_ok(x, a); }},
    {"access", [](X& x, A& a) { return x.looks(a[0], a.e, "access"), quiet_ok(x, a); }},
    {"stat", [](X& x, A& a) { return about_file(x, a[1], a.e->args()[1]), x.looks(a[0], a.e, "stat"), quiet_ok(x, a); }},
    {"lstat", [](X& x, A& a) { return about_file(x, a[1], a.e->args()[1]), x.looks(a[0], a.e, "lstat"), quiet_ok(x, a); }},
    {"fstat", [](X& x, A& a) { return about_file(x, a[1], a.e->args()[1]), quiet_ok(x, a); }},
    {"system", [](X& x, A& a) { return run_command(x, a, "system"); }},
    {"execl", [](X& x, A& a) { return replace_program(x, a, "execl", true, false); }},
    {"execlp", [](X& x, A& a) { return replace_program(x, a, "execlp", true, true); }},
    {"execle", [](X& x, A& a) { return replace_program(x, a, "execle", true, false); }},
    {"execv", [](X& x, A& a) { return replace_program(x, a, "execv", false, false); }},
    {"execvp", [](X& x, A& a) { return replace_program(x, a, "execvp", false, true); }},
    {"execve", [](X& x, A& a) { return replace_program(x, a, "execve", false, false); }},
    {"putenv", [](X& x, A& a) {
        Val p = a[0];
        x.environment.clear();
        if (x.use(p, a.e)) return Val();
        x.sets_environment(p, p, 1, a.e);
        return quiet_ok(x, a);
    }},
    {"unsetenv", [](X& x, A& a) { return x.environment.clear(), quiet_ok(x, a); }},
    {"clearenv", [](X& x, A& a) { return x.environment.clear(), quiet_ok(x, a); }},
    {"setenv", [](X& x, A& a) {
        x.environment.clear(), x.sets_environment(a[0], a[1], 1, a.e);
        return quiet_ok(x, a);
    }},
    {"inet_addr", [](X& x, A& a) {
        String s;
        bool written = x.constant_text(a[0], s) && s != "0.0.0.0" && !s.starts_with("127.") && s.find('.') != String::npos;
        return x.fresh(Types::uint_type, written ? FromNet : 0, false, a.e->loc);
    }},
    {"gethostbyaddr", [](X& x, A& a) { return looked_up(x, a, 32, {0}, FromInput | FromHost | FromDns); }},
    {"gethostbyname", [](X& x, A& a) {
        if (a[0].k == VK::Ptr) x.length(a[0], 1, a.e, "gethostbyname");
        static const u32 error = interner().intern("h_errno");
        for (const Var* v : x.prog.globals)
            if (v->name == error && x.halt == Halt::No) x.store(Val::ptr(x.global_obj(v)), v->ty, x.fresh(v->ty, FromSystem, true, a.e->loc, 0, 4), nullptr);
        return x.halt == Halt::No ? looked_up(x, a, 32, {0}, FromInput) : Val();
    }},
    {"getpwnam", [](X& x, A& a) { return x.length(a[0], 1, a.e, "getpwnam"), looked_up(x, a, 48, {0, 8, 24, 32, 40}, FromSystem); }},
    {"getpwuid", [](X& x, A& a) { return looked_up(x, a, 48, {0, 8, 24, 32, 40}, FromSystem); }},
    {"getgrnam", [](X& x, A& a) { return x.length(a[0], 1, a.e, "getgrnam"), looked_up(x, a, 32, {0, 8}, FromSystem); }},
    {"getgrgid", [](X& x, A& a) { return looked_up(x, a, 32, {0, 8}, FromSystem); }},
    {"getpwnam_r", [](X& x, A& a) { return x.length(a[0], 1, a.e, "getpwnam_r"), looked_up_into(x, a, "getpwnam_r"); }},
    {"getpwuid_r", [](X& x, A& a) { return looked_up_into(x, a, "getpwuid_r"); }},
    {"getgrnam_r", [](X& x, A& a) { return x.length(a[0], 1, a.e, "getgrnam_r"), looked_up_into(x, a, "getgrnam_r"); }},
    {"getgrgid_r", [](X& x, A& a) { return looked_up_into(x, a, "getgrgid_r"); }},
    {"inet_pton", [](X& x, A& a) {
        const Val r = address(x, a, a[1], a[2], a[0].cint() && a[0].i == 10 ? 16 : 4, "inet_pton");
        return a[0].cint() || r.i ? r : x.fresh(Types::int_type, FromSystem, true, a.e->loc, -1, 0);
    }},
    {"inet_aton", [](X& x, A& a) { return address(x, a, a[0], a[1], 4, "inet_aton"); }},
    {"strptime", [](X& x, A& a) {
        x.length(a[1], 1, a.e, "strptime");
        if (x.halt != Halt::No || !well_formed(x, a, a[0], "strptime")) return Val::num(0);
        x.havoc(a[2]);
        const Val n = x.length(a[0], 1, a.e, "strptime");
        if (a[0].k == VK::Ptr && n.k == VK::Int)
            return x.arith(ExprKind::Add, a[0], x.fresh(Types::long_type, 0, false, a.e->loc, 0, x.range(n, Types::ulong_type).hi), Types::long_type, a.e);
        Val rest = Val::unk();
        rest.nul = x.new_sym({1, 1}, Types::int_type, 0, false, {}), x.syms[rest.nul].isnull = true;
        return rest;
    }},
    // the first member of a regex_t leads to memory that regfree gives back
    {"regcomp", [](X& x, A& a) {
        if (!well_formed(x, a, a[1], "regcomp")) return x.fresh(Types::int_type, FromSystem, true, a.e->loc, 2, 16);
        if (x.region(a[0], Val::num(64), Acc::Write, a.e, "regcomp")) x.blur_near(a[0], 64, 0);
        x.store(a[0], Types::ulong_type, x.heap(Val(), How::Malloc, a.e, false, false), a.e);
        return Val::num(0);
    }},
    {"regexec", [](X& x, A& a) {
        x.usable(x.load(a[0], Types::ulong_type, a.e), Acc::Read, a.e, "regexec");
        if (x.halt == Halt::No && !(a[4].cint() && a[4].i & 4)) x.length(a[1], 1, a.e, "regexec");
        if (x.halt != Halt::No || !x.fork(a.e)) return x.fresh(Types::int_type, FromSystem, true, a.e->loc, 1, 12);
        const Val size = x.arith(ExprKind::Mul, a[2], Val::num(8), Types::ulong_type, a.e);
        if (!(size.cint() && !size.i) && x.region(a[3], size, Acc::Write, a.e, "regexec")) x.havoc(a[3]);
        return Val::num(0);
    }},
    {"regfree", [](X& x, A& a) {
        x.release(x.load(a[0], Types::ulong_type, a.e), How::Malloc, a.e);
        if (x.halt == Halt::No) x.store(a[0], Types::ulong_type, Val::num(0), a.e);
        return Val();
    }},
    {"inet_ntoa", [](X& x, A& a) { return x.outside_text(a.e, false, Src(FromInput | FromHost)); }},
    {"inet_ntop", [](X& x, A& a) {
        if (a[2].k != VK::Ptr) return Val();
        if (x.region(a[2], a[3], Acc::Write, a.e, "inet_ntop") && a[3].cint()) x.input_text(a[2], a[3].i, 1, Src(FromInput | FromHost));
        return a[2];
    }},
    // nothing is said about the list of addresses, but that it is there and has to be given back
    {"getaddrinfo", [](X& x, A& a) {
        for (usize k : {0, 1})
            if (a[k].k == VK::Ptr && (!a[k].nul || x.syms[a[k].nul].r.lo)) x.length(a[k], 1, a.e, "getaddrinfo");
        if (x.halt != Halt::No) return Val();
        if (!x.fork(a.e)) return x.fresh(Types::int_type, FromSystem, true, a.e->loc, -12, -1);
        Val list = Val::unk();
        list.nul = x.new_sym({1, 1}, Types::int_type, 0, false, {}), x.syms[list.nul].isnull = true;
        if (a[3].k == VK::Ptr) x.store(a[3], Types::ulong_type, list, a.e);
        return Val::num(0);
    }},
    {"freeaddrinfo", [](X& x, A& a) { return x.release(a[0], How::Malloc, a.e), Val(); }},
    {"getnameinfo", [](X& x, A& a) {
        for (usize k : {2, 4})
            if (a[k].k == VK::Ptr && x.region(a[k], a[k + 1], Acc::Write, a.e, "getnameinfo") && a[k + 1].cint()) x.input_text(a[k], a[k + 1].i, 1, Src(FromInput | FromHost));
        return x.fresh(Types::int_type, FromSystem, true, a.e->loc, -12, 0);
    }},
    {"sleep", [](X& x, A& a) { return x.waits(a[0], a.e, "sleep"), Val::num(0); }},
    {"usleep", [](X& x, A& a) { return x.waits(a[0], a.e, "usleep"), quiet_ok(x, a); }},
    {"nanosleep", quiet_ok}, {"gethostname", [](X& x, A& a) {
        if (a[0].k == VK::Ptr && x.region(a[0], a[1], Acc::Write, a.e, "gethostname") && a[1].cint()) x.input_text(a[0], a[1].i, 1, FromSystem);
        return quiet_ok(x, a);
    }},
    {"pthread_create", start_thread}, {"__ftl_thread_create", create_thread},
    {"pthread_join", join_thread}, {"__ftl_thread_join", [](X& x, A& a) { return join_thread(x, a), Val(); }},
    {"__ftl_thread_detach", [](X&, A&) { return Val(); }},
    {"__ftl_thread_exit", [](X& x, A&) { return x.end_way(x.thread ? Halt::Thread : Halt::Ended), Val(); }},
    {"__ftl_cond_wait_ns", wait_for_others}, {"__ftl_pcond_wait_ns", wait_for_others}, {"__ftl_pthread_cond_wait_ns", wait_for_others},
    {"__ftl_atomic_wait", [](X& x, A& a) { return x.waits_for_others(a[0], a.e), Val(); }},
    {"__ftl_futex_wait", [](X& x, A& a) { return x.waits_for_others(a[0], a.e), Val(); }},
    {"__ftl_futex_wait_ns", [](X& x, A& a) { return x.waits_for_others(a[0], a.e), Val(); }},
    {"__ftl_mutex_lock", [](X& x, A& a) { return lock(x, a, true); }},
    {"__ftl_mutex_unlock", [](X& x, A& a) { return lock(x, a, false); }},
    {"__ftl_mutex_trylock", try_lock},
    {"__ftl_self_tp", [](X& x, A&) { return Val::num(4096 * (i64(x.thread) + 1)); }},
    {"__ftl_gettid", [](X& x, A&) { return Val::num(1000 + i64(x.thread)); }},
    // Around what gives a static variable of a function its value. Whoever comes later finds that done
    {"__ftl_guard_acquire", [](X& x, A& a) {
        Val g = x.load(a[0], Types::long_type, a.e);
        if (g.cint() && g.i > 0) return Val::num(0);
        x.building.push_back(x.touches.size());
        return Val::num(1);
    }},
    {"__ftl_guard_release", [](X& x, A& a) {
        Val n = x.arith(ExprKind::Add, x.load(a[1], Types::long_type, a.e), Val::num(1), Types::long_type, a.e);
        x.store(a[1], Types::long_type, n, a.e), x.store(a[0], Types::long_type, n, a.e);
        if (x.building.empty()) return Val();
        for (usize k = x.building.back(); k < x.touches.size(); ++k)
            if (x.touches[k].thread == x.thread) x.touches[k].seen = ~u64{0};
        x.building.pop_back();
        return Val();
    }},
    {"__ftl_guard_abort", [](X& x, A& a) {
        x.store(a[0], Types::long_type, Val::num(0), a.e);
        if (!x.building.empty()) x.building.pop_back();
        return Val();
    }},
    {"pthread_detach", [](X&, A&) { return Val::num(0); }},
    {"pthread_exit", [](X& x, A&) { return x.end_way(x.thread ? Halt::Thread : Halt::Ended), Val(); }},
    {"pthread_mutex_init", init_mutex},
    {"pthread_mutex_destroy", [](X&, A&) { return Val::num(0); }},
    {"pthread_mutex_lock", [](X& x, A& a) { return lock(x, a, true); }},
    {"pthread_mutex_unlock", [](X& x, A& a) { return lock(x, a, false); }},
    {"pthread_mutex_trylock", try_lock}, {"pthread_mutex_clocklock", try_lock}, {"pthread_mutex_timedlock", try_lock},
    {"signal", [](X& x, A& a) { return x.handler(a[0], a[1], a.e), Val::num(0); }},
    {"sigaction", [](X& x, A& a) {
        if (a[1].k == VK::Ptr) x.handler(a[0], x.load(a[1], Types::ulong_type, a.e), a.e);
        return x.havoc(a[2]), Val::num(0);
    }},
    {"lseek", file_place}, {"ftell", file_place}, {"fseek", go_there},
    {"realpath", [](X& x, A& a) {
        Val p = a[0], to = a[1];
        if (x.use(p, a.e) | x.use(to, a.e)) return Val();
        x.length(p, 1, a.e, "realpath");
        return x.halt == Halt::No ? whole_path(x, a, to, Val::num(4096), x.text_from(p), "realpath") : Val();
    }},
    {"getcwd", [](X& x, A& a) {
        Val to = a[0], n = a[1];
        return x.use(to, a.e) | x.use(n, a.e) ? Val() : whole_path(x, a, to, n, FromSystem, "getcwd");
    }},
    {"pthread_setspecific", [](X& x, A& a) { return x.escapes(a[1]), quiet_ok(x, a); }},  // the thread has it from now on
};

// How long a program sleeps is not for others to say
void Exec::waits(const Val& n, const Expr* e, const char* what) {
    Val v = n;
    if (use(v, e) || v.k != VK::Int || !v.sym) return;
    Rng r = range(v, Types::uint_type);
    if ((v.from & (FromInput | FromRand)) && ends(v).hi && r.hi >= INT32_MAX)
        hint(400, e->loc, String("'") + what + "' waits for as long as the input says: give it a limit", {{syms[v.sym].loc, "the number comes from here"}});
}

NativeTables Exec::stream_tables() { return {input_table, std::size(input_table), system_table, std::size(system_table)}; }

}
