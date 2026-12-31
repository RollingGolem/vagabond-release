// What the functions of Windows do, for programs that are checked with its headers. The compiler cannot make programs of
// them. Passwords and what is done with them are here, too. See exec.h

#include "check/natives.h"

namespace Ftl::Check {

using X = Exec;
using A = Args;

static Val truth_value(X& x, A& a) { return x.fresh(Types::int_type, FromSystem, true, a.e->loc, 0, 1); }
static Val error_code(X& x, A& a) { return x.fresh(Types::int_type, FromSystem, true, a.e->loc, 0, 0xffff); }
static Val no_error(X&, A&) { return Val::num(0); }

// ---- handles --------------------------------------------------------------------------------------------------------

// A HANDLE is a number, although its type is a pointer. none: what the function returns when it fails, which is NULL for
// some and INVALID_HANDLE_VALUE for others
static Val open_handle(X& x, A& a, const char* how, const char* closer, i64 none) {
    Val v = x.fresh(Types::long_type, FromSystem, true, x.user_loc(a.e->loc), none, 1 << 20);
    if (none < 0) x.exclude(v, Types::long_type, 0);
    v.res = x.new_res(Resource::Handle, how, a.e);
    x.res[v.res].fd = v.sym, x.res[v.res].none = none, x.res[v.res].closer = closer;
    return v;
}

// The program does something with a handle
static void handle(X& x, const Val& v, const Expr* e, const char* what) {
    const Resource* r = x.res_of(v);
    if (!r || r->kind != Resource::Handle || x.lib()) return;
    if (r->state == Resource::Closed)
        x.report(672, e->loc, String("'") + what + "' uses a handle that is closed already", {{r->gone, "it was closed here"}, {r->made, "it was opened here"}});
    else if (v.sym && x.syms[v.sym].r.has(r->none)) {
        x.hint(252, e->loc, String("nobody has looked whether '") + r->how + "' worked: it returns " + (r->none ? "INVALID_HANDLE_VALUE" : "NULL") + " when it fails",
               {{r->made, "it is called here"}});
        x.narrow(v.sym, r->none + 1, INT32_MAX);
    }
}

// if (handle == NULL), where a call that failed gave INVALID_HANDLE_VALUE
void Exec::asks_handle(const Val& v, const Val& c, const Expr* e) {
    const Resource* r = v.k == VK::Int && v.res && c.cint() ? &res[v.res] : nullptr;
    if (!r || r->kind != Resource::Handle || lib() || c.i == r->none || (c.i && c.i != -1)) return;
    hint(253, e->loc, String("this does not see that '") + r->how + "' failed: it returns " + (r->none ? "INVALID_HANDLE_VALUE, not NULL" : "NULL, not INVALID_HANDLE_VALUE"),
         {{r->made, "it is called here"}});
}

static Val close_handle(X& x, A& a, const char* what) {
    if (const Resource* r = x.res_of(a[0]); r && r->state == Resource::Open) handle(x, a[0], a.e, what);
    close_it(x, a, what, Resource::Handle);
    return truth_value(x, a);
}

// ---- passwords ------------------------------------------------------------------------------------------------------

// Somebody logs in with the password at p, or gets it as a new one
void Exec::password(const Val& p, u32 w, const Expr* e, const char* what) {
    Val q = p;
    if (use(q, e) || q.k != VK::Ptr || lib()) return;
    w = text_width(q, w);
    if (length(q, w, e, what); halt != Halt::No) return;
    Src from = text_from(q, w);
    String s;
    if (constant_text(q, s, w)) {
        if (!s.empty()) report(259, e->loc, String("the password for '") + what + "' is written in the program: everybody who has the program has it, too"), facts.passwords.push_back(s);
    } else if (from & FromWire && !(from & FromCipher)) {
        report(319, e->loc, String("the password for '") + what + "' came over the network as it is: whoever listens there knows it, too");
    } else if (from & FromFile && !(from & FromCipher)) {
        report(256, e->loc, String("the password for '") + what + "' is in a file as it is: whoever can read the file knows it, too");
    }
    Obj& o = obj(q.obj);
    if (o.kind != OK::Heap && o.kind != OK::Local && o.kind != OK::Stack) return;
    if (!o.locked) hint(591, e->loc, "the password can end up in the swap file: keep it in memory that is locked with 'VirtualLock' or 'mlock'");
    o.fill_from |= FromSecret, o.secret_at = user_loc(e->loc);
}

// Memory is given back that a password was in
void Exec::left_behind(u32 id, int cwe, SrcLoc at, const char* how) {
    Obj& o = obj(id);
    if (!(o.fill_from & FromSecret) || !o.secret_at.line || lib() || o.opaque || o.scalar || (state(o, 0) == BKnown && !o.b[0])) return;
    hint(cwe, at.line ? at : o.secret_at, String("the password is still in this memory ") + how + ": clear it before that, with 'SecureZeroMemory' or 'explicit_bzero'",
         {{o.secret_at, "it was used here"}});
}

static Val log_on(X& x, A& a, u32 w) {
    x.password(a[2], w, a.e, "LogonUser");
    Val name = a[0];
    if (x.halt != Halt::No || x.use(name, a.e)) return {};
    if (Src from = x.text_from(name, w); from & FromInput && !x.lib()) {
        if (from & FromCut)
            x.report(222, a.e->loc, "only the beginning of the name that came from outside is used here: another user can have a name that begins like that");
        else if (name.k == VK::Ptr && !(from & FromShown))
            x.logons.push_back({x.user_loc(a.e->loc), name.obj});
    }
    // The token has to be closed when it worked
    Val ok = truth_value(x, a);
    if (a[5].k == VK::Ptr) {
        Val token = open_handle(x, a, "LogonUser", "CloseHandle", 0);
        x.res[token.res].fd = ok.sym;
        x.narrow(token.sym, 1, INT32_MAX);
        x.store(a[5], Types::long_type, token, a.e);
    }
    return ok;
}

// ---- files, pipes, processes ----------------------------------------------------------------------------------------

constexpr i64 generic_all = 0x10000000, file_all = 0x1f01ff, key_all = 0xf003f;

static void all_rights(X& x, const Val& v, i64 all, const Expr* e, const char* what) {
    if (v.cint() && (v.i & generic_all || (v.i & all) == all) && !x.lib())
        x.hint(284, e->loc, String("'") + what + "' asks for all rights that there are: ask for those that the program needs, as GENERIC_READ");
}

static Val create_file(X& x, A& a, u32 w) {
    x.path(a[0], w, a.e, "CreateFile", a[4].cint() && (a[4].i == 2 || a[4].i == 4));  // CREATE_ALWAYS, OPEN_ALWAYS
    if (x.halt != Halt::No) return {};
    all_rights(x, a[1], file_all, a.e, "CreateFile");
    Val v = open_handle(x, a, "CreateFile", "CloseHandle", -1);
    return v;
}

static Val create_pipe(X& x, A& a, u32) {
    if (a[1].cint() && !(a[1].i & 0x80000) && !x.lib())  // FILE_FLAG_FIRST_PIPE_INSTANCE
        x.hint(284, a.e->loc, "another program can have made a pipe of this name before, and gets what is meant for this one: use FILE_FLAG_FIRST_PIPE_INSTANCE");
    return open_handle(x, a, "CreateNamedPipe", "CloseHandle", -1);
}

// "C:\Program Files\Tool -v": Windows tries C:\Program.exe first
static bool unquoted(const String& s) {
    usize n = s.find(' ');
    if (s.empty() || s[0] == '"' || n == String::npos || s.substr(0, n).find('\\') == String::npos) return false;
    if (n > 4 && s[n - 4] == '.') return false;
    usize m = s.find('\\', n), next = n + 1;
    return m != String::npos && next < s.size() && s[next] != '"' && s[next] != '-' && s[next] != '/' && s[next] != '\\' && !(next + 1 < s.size() && s[next + 1] == ':');
}

static Val create_process(X& x, A& a, usize k, u32 w, const char* what) {
    Val prog = a[k], line = a[k + 1];
    if (x.use(prog, a.e) | x.use(line, a.e)) return {};
    x.misused(78, a.e->loc, String("the command that '") + what + "' runs comes from outside, at least in part", x.text_from(prog, w) | x.text_from(line, w));
    String s;
    if (prog.zero() && x.constant_text(line, s, x.text_width(line, w)) && unquoted(s) && !x.lib())
        x.report(428, a.e->loc, String("'") + what + "' tries '" + s.substr(0, s.find(' ')) + ".exe' first, which can be somebody else's program, with all rights that this one has: "
                                    + "put the program's path in quotes");
    if (a[a.n() - 1].k == VK::Ptr) x.havoc(a[a.n() - 1]);
    return truth_value(x, a);
}

static Val spawn(X& x, A& a, const char* what, bool list, bool search) {
    Vec<Val> rest(a.v.begin() + 1, a.v.end());
    A b{a.e, a.f, rest};
    replace_program(x, b, what, list, search);
    return x.fresh(Types::long_type, FromSystem, true, a.e->loc, -1, INT32_MAX);
}

static Val load_library(X& x, A& a, u32 w) {
    Val p = a[0];
    if (x.use(p, a.e)) return {};
    if (p.k == VK::Ptr) x.length(p, w, a.e, "LoadLibrary");
    if (x.halt != Halt::No) return {};
    String s;
    const char* f = "LoadLibrary";
    if (const Src from = x.text_from(p, w); from & FromInput)
        x.misused(114, a.e->loc, String("which library '") + f + "' loads comes from outside: its code runs with all rights that this program has", from);
    else if (x.constant_text(p, s, x.text_width(p, w)) && !s.empty() && s.find('\\') == String::npos && s.find('/') == String::npos)
        x.hint(114, a.e->loc, String("'") + f + "' looks for '" + s + "' in several folders, which can hold another library of that name: give its whole path");
    return x.fresh(Types::long_type, FromSystem, true, a.e->loc, 0, 1 << 20);
}

// A name for a temporary file. When unique is 0, the file is made, but then it is closed again
static Val temp_name(X& x, A& a, u32 w) {
    x.max_path(a[3], w, a.e, "GetTempFileName");
    if (a[3].k == VK::Ptr) x.input_text(a[3], 260 * w, w, FromSystem), x.invented(a[3], a.e, "GetTempFileName");
    return error_code(x, a);
}

// Some functions write a path of any length, and cannot know how much room there is
void Exec::max_path(const Val& p, u32 w, const Expr* e, const char* what, i64 most) {
    i64 at;
    const Obj* o = target(p, &at);
    if (!o || o->size < 0 || o->size - at >= most * w || lib()) return;
    report(785, e->loc, String("'") + what + "' needs room for " + num_text(most) + " characters, the longest path that there is, and " + name(p) + " has only " + size_text(o->size - at));
}

static Val append_path(X& x, A& a, u32 w) {
    Val p = a[0], q = a[1];
    if (x.use(p, a.e) | x.use(q, a.e)) return {};
    x.max_path(p, w, a.e, "PathAppend");
    x.path(q, w, a.e, "PathAppend");
    if (x.halt == Halt::No && p.k == VK::Ptr) x.input_text(p, 260 * w, w, (x.text_from(p, w) | x.text_from(q, w) | FromSystem));
    return truth_value(x, a);
}

static Val text_out(X& x, A& a, usize to, usize n, u32 w, const char* what) {
    if (a[to].k == VK::Ptr && x.region(a[to], w == 1 ? a[n] : x.arith(ExprKind::Mul, a[n], Val::num(w), Types::long_type, a.e), Acc::Write, a.e, what) && a[n].cint())
        x.input_text(a[to], a[n].i * w, w, FromSystem);
    return x.fresh(Types::uint_type, FromSystem, true, a.e->loc, 0, 32767);
}

// One character can become up to four bytes
static Val narrowed(X& x, A& a) {
    Val s = a[2], n = a[3], room = a[5];
    if (x.use(s, a.e) | x.use(n, a.e) | x.use(room, a.e)) return {};
    Val len = n.cint() && n.i < 0 ? x.length(s, 4, a.e, "WideCharToMultiByte") : n;
    if (x.halt != Halt::No) return {};
    if (n.cint() && n.i < 0 && len.k == VK::Int) len = x.arith(ExprKind::Add, len, Val::num(1), Types::long_type, a.e);
    String text;
    bool plain = x.constant_text(s, text, 4);
    Rng r = len.k == VK::Int ? x.range(len, Types::long_type) : Rng{0, INT32_MAX / 4};
    Val need = plain && len.cint() ? len : x.fresh(Types::int_type, FromSystem, true, a.e->loc, 0, min<i128>(r.hi * 4, INT32_MAX));
    if (room.zero()) return need;
    if (a[4].k == VK::Ptr && x.region(a[4], room, Acc::Write, a.e, "WideCharToMultiByte") && x.halt == Halt::No)
        x.input_text(a[4], i64(min<i128>(x.range(room, Types::int_type).hi, most_bytes)), 1, x.text_from(s, 4) | FromSystem);
    return need;
}

// ---- the registry ---------------------------------------------------------------------------------------------------

static void whole_machine(X& x, const Expr* e, const char* what) {
    if (!x.lib()) x.hint(272, e->loc, String("'") + what + "' of a key in HKEY_LOCAL_MACHINE needs the rights of an administrator: HKEY_CURRENT_USER does not");
}
// HKEY_LOCAL_MACHINE is (HKEY)(ULONG_PTR)((LONG)0x80000002), with its sign or without
static bool local_machine(const Val& v) { return v.cint() && u32(v.i) == 0x80000002u; }
static bool changes_keys(const Val& sam) { return !sam.cint() || sam.i & 0x10000006 || sam.i & 0x40000000; }  // KEY_SET_VALUE, KEY_CREATE_SUB_KEY, GENERIC_WRITE

static Val open_key(X& x, A& a, usize result) {
    if (a[result].k == VK::Ptr) x.store(a[result], Types::long_type, x.fresh(Types::long_type, FromSystem, true, a.e->loc, 1, 1 << 20), a.e);
    return error_code(x, a);
}

// ---- cryptography ---------------------------------------------------------------------------------------------------

static Exec::Cipher* cipher(X& x, const Val& v) {
    if (v.k == VK::Int && v.sym)
        for (X::Cipher& c : x.ciphers)
            if (c.sym == v.sym) return &c;
    return nullptr;
}

static Val new_cipher(X& x, A& a, const Val& to, bool key, i64 alg) {
    Val v = x.fresh(Types::long_type, FromSystem, true, a.e->loc, 1, 1 << 20);
    x.ciphers.push_back({v.sym, key, alg});
    if (to.k == VK::Ptr) x.store(to, Types::long_type, v, a.e);
    Val ok = truth_value(x, a);
    x.ciphers.back().made = ok.sym, x.ciphers.back().at = x.user_loc(a.e->loc);
    return ok;
}

static void broken_cipher(X& x, const Val& alg, const Expr* e, const char* what) {
    if (!alg.cint() || x.lib()) return;
    const char* n = nullptr;
    switch (alg.i) {
        case 0x6601: n = "DES"; break;
        case 0x6602: n = "RC2"; break;
        case 0x6603: case 0x6609: n = "Triple DES"; break;
        case 0x6604: n = "DESX"; break;
        case 0x6801: n = "RC4"; break;
        case 0x660d: n = "RC5"; break;
        default: return;
    }
    x.report(327, e->loc, String("'") + what + "' makes a key for " + n + ", which is broken: use AES, as CALG_AES_256");
}

static void missing_step(X& x, const Expr* e, String text, SrcLoc at = {}) {
    if (!x.lib()) x.report(325, e->loc, std::move(text), at.line ? X::Notes{{at, "it is made here"}} : X::Notes{});
}

static Val create_hash(X& x, A& a) {
    if (a[1].cint() && !x.lib()) {
        const char* n = a[1].i == 0x8001 ? "MD2" : a[1].i == 0x8002 ? "MD4" : a[1].i == 0x8003 ? "MD5" : a[1].i == 0x8004 ? "SHA-1" : nullptr;
        if (n) x.report(328, a.e->loc, String("for ") + n + " it is possible to find another text that has the same hash: use SHA-256 or SHA-512");
    }
    return new_cipher(x, a, a[4], false, 0);
}

static Val hash_data(X& x, A& a) {
    Val p = a[1], n = a[2];
    if (x.use(p, a.e) | x.use(n, a.e)) return {};
    if (!x.region(p, n, Acc::Read, a.e, "CryptHashData") || x.halt != Halt::No) return {};
    if (a[0].zero()) missing_step(x, a.e, "there is no hash that this could go into: 'CryptCreateHash' has to come first");
    if (X::Cipher* c = cipher(x, a[0])) {
        String s;
        u32 w = x.text_width(p, 1);
        bool fixed = n.cint() && n.i > 0 && x.constant_text(p, s, w) && !s.empty() && i64(s.size() * w) >= n.i;
        c->fixed = fixed && (!c->fed || c->fixed), c->fed = true;
    }
    return truth_value(x, a);
}

static Val derive_key(X& x, A& a) {
    broken_cipher(x, a[1], a.e, "CryptDeriveKey");
    if (a[2].zero()) missing_step(x, a.e, "there is no hash that a key could be made from: 'CryptCreateHash' has to come first");
    if (const X::Cipher* c = cipher(x, a[2])) {
        if (!c->fed) missing_step(x, a.e, "nothing went into the hash that this key is made from, so everybody can make the same key: 'CryptHashData' is missing", c->at);
        else if (c->fixed && !x.lib()) x.report(321, a.e->loc, "this key is made from something that is written in the program: everybody who has the program can make the same key", {{c->at, "through the hash that begins here"}});
    }
    return new_cipher(x, a, a[4], true, a[1].cint() ? a[1].i : 0);
}

// Whether all n bytes at p are written in the program
static bool in_program(X& x, const Val& p, const Val& n) {
    i64 at;
    Obj* o = x.target(p, &at);
    if (!o || at < 0 || o->opaque || o->scalar || !n.cint()) return false;
    for (i64 k = at; k < at + n.i; ++k)
        if (x.state(*o, k) != BKnown) return false;
    return n.i > 0;
}

static Val run_cipher(X& x, A& a, bool encrypts, const char* what) {
    Val key = a[0], p = a[4], len = a[5].k == VK::Ptr ? x.load(a[5], Types::uint_type, a.e) : Val();
    if (x.use(key, a.e) | x.use(p, a.e) | x.use(len, a.e) || x.halt != Halt::No) return {};
    if (key.zero()) missing_step(x, a.e, String("there is no key for '") + what + "', so nothing is " + (encrypts ? "encrypted" : "decrypted") + ": 'CryptDeriveKey' has to come first");
    if (X::Cipher* c = cipher(x, key)) {
        x.keys_used.insert(X::place(c->at));
        // CALG_RSA_KEYX, CALG_RSA_SIGN, and CRYPT_OAEP
        if (encrypts && (c->alg == 0xa400 || c->alg == 0x2400) && a[3].cint() && !(a[3].i & 0x40) && !x.lib())
            x.report(780, a.e->loc, "RSA without OAEP gives a listener too much to work with: use the flag CRYPT_OAEP", {{c->at, "the key is made here"}});
    }
    if (!x.region(p, len, Acc::Read, a.e, what) || x.halt != Halt::No) return {};
    Val room = encrypts ? a[6] : len;
    bool fixed = in_program(x, p, len);
    if (encrypts && !x.region(p, room, Acc::Write, a.e, what)) return {};
    if (i64 at; Obj* o = x.target(p, &at)) {
        x.blur(p.obj, at, i64(min<i128>(x.range(room, Types::uint_type).hi, o->size < 0 ? most_bytes : o->size - at)), 0);
        o->fill_from = FromSystem | FromCipher | (fixed && !encrypts ? FromCode : 0);
    }
    if (a[5].k == VK::Ptr) x.store(a[5], Types::uint_type, x.fresh(Types::uint_type, FromSystem, false, a.e->loc, 0, x.range(room, Types::uint_type).hi), a.e);
    return truth_value(x, a);
}

// Base64 and the like
static Val decode(X& x, A& a, u32 w) {
    Val s = a[0];
    if (x.use(s, a.e)) return {};
    String text;
    Src from = x.constant_text(s, text, x.text_width(s, w)) ? Src(FromCode) : x.text_from(s, w);
    if (i64 at; Obj* o = x.target(a[3], &at)) x.blur(a[3].obj, at, o->size < 0 ? most_bytes : o->size - at, from | FromSystem);
    if (a[4].k == VK::Ptr) x.store(a[4], Types::uint_type, x.fresh(Types::uint_type, FromSystem, false, a.e->loc, 0, 1 << 24), a.e);
    return truth_value(x, a);
}

// ---- what malicious code does ---------------------------------------------------------------------------------------

static Val file_time(X& x, A& a) {
    for (usize k : {1, 2, 3})
        if (Val p = a[k]; p.k == VK::Ptr)
            for (int n = 0; n < 2; ++n, p.i += 4) x.store(p, Types::uint_type, x.fresh(Types::uint_type, FromStamp | FromSystem, false, a.e->loc), a.e);
    return truth_value(x, a);
}

static Val set_file_time(X& x, A& a) {
    for (usize k : {1, 2, 3}) {
        if (a[k].k != VK::Ptr || x.lib()) continue;
        Val v = x.load(a[k], Types::uint_type, a.e);
        if (!(v.from & FromStamp) || (v.sym && x.syms[v.sym].op == SOp::None && v.mul == 1 && !v.i)) continue;
        x.hint(506, a.e->loc, String("this gives a file another time than it had: that is how a program hides when it ") + (k == 1 ? "made" : k == 2 ? "read" : "changed") + " it");
        break;
    }
    return truth_value(x, a);
}

static Val screen(X& x, A& a) {
    bool all = !a.n() || a[0].zero() || a[0].from & FromScreen;
    return x.fresh(Types::long_type, Src(FromSystem | (all ? FromScreen : 0)), true, a.e->loc, 0, 1 << 20);
}

// ---- the table ------------------------------------------------------------------------------------------------------

// Most functions with text come in two kinds, for char and for wchar_t
#define TWO(name, ...) {name "A", [](X& x, A& a) { constexpr u32 w = 1; (void)w; __VA_ARGS__ }}, {name "W", [](X& x, A& a) { constexpr u32 w = 4; (void)w; __VA_ARGS__ }}

static const NativeEntry windows_table[] = {
    TWO("CreateFile", return create_file(x, a, w);),
    TWO("CreateNamedPipe", return create_pipe(x, a, w);),
    TWO("CreateMutex", return open_handle(x, a, "CreateMutex", "CloseHandle", 0);),
    TWO("CreateSemaphore", return open_handle(x, a, "CreateSemaphore", "CloseHandle", 0);),
    TWO("CreateEvent", return open_handle(x, a, "CreateEvent", "CloseHandle", 0);),
    TWO("CreateDesktop", all_rights(x, a[4], INT64_MAX, a.e, "CreateDesktop"); return open_handle(x, a, "CreateDesktop", "CloseDesktop", 0);),
    TWO("CreateWindowStation", all_rights(x, a[2], INT64_MAX, a.e, "CreateWindowStation"); return open_handle(x, a, "CreateWindowStation", "CloseWindowStation", 0);),
    {"CloseHandle", [](X& x, A& a) { return close_handle(x, a, "CloseHandle"); }},
    {"CloseDesktop", [](X& x, A& a) { return close_handle(x, a, "CloseDesktop"); }},
    {"CloseWindowStation", [](X& x, A& a) { return close_handle(x, a, "CloseWindowStation"); }},
    {"ConnectNamedPipe", [](X& x, A& a) { return handle(x, a[0], a.e, "ConnectNamedPipe"), truth_value(x, a); }},
    {"ImpersonateNamedPipeClient", [](X& x, A& a) { return handle(x, a[0], a.e, "ImpersonateNamedPipeClient"), truth_value(x, a); }},
    {"WaitForSingleObject", [](X& x, A& a) { return handle(x, a[0], a.e, "WaitForSingleObject"), error_code(x, a); }},
    {"ReadFile", [](X& x, A& a) {
        handle(x, a[0], a.e, "ReadFile");
        Val n = input_bytes(x, a, a[1], a[2], "ReadFile", false, Val());
        if (x.halt == Halt::No && a[3].k == VK::Ptr) x.store(a[3], Types::uint_type, x.convert(n, Types::long_type, Types::uint_type, a.e), a.e);
        return truth_value(x, a);
    }},
    {"WriteFile", [](X& x, A& a) {
        handle(x, a[0], a.e, "WriteFile");
        Val n = a[2];
        if (!x.use(n, a.e)) x.region(a[1], n, Acc::Read, a.e, "WriteFile");
        if (x.halt == Halt::No && a[3].k == VK::Ptr) x.store(a[3], Types::uint_type, x.fresh(Types::uint_type, FromSystem, false, a.e->loc, 0, x.range(n, Types::uint_type).hi), a.e);
        return truth_value(x, a);
    }},
    {"ImpersonateSelf", truth_value}, {"ImpersonateLoggedOnUser", truth_value}, {"RevertToSelf", truth_value}, {"RpcImpersonateClient", error_code}, {"RpcRevertToSelf", error_code},
    {"GetLastError", [](X& x, A& a) { return x.fresh(Types::uint_type, FromSystem, true, a.e->loc, 0, INT32_MAX); }}, {"SetLastError", no_error},
    TWO("DeleteFile", x.path(a[0], w, a.e, "DeleteFile"); return truth_value(x, a);),
    TWO("RemoveDirectory", x.path(a[0], w, a.e, "RemoveDirectory"); return truth_value(x, a);),
    TWO("CreateDirectory", x.path(a[0], w, a.e, "CreateDirectory"); return truth_value(x, a);),
    TWO("GetTempFileName", return temp_name(x, a, w);),
    TWO("GetCurrentDirectory", return text_out(x, a, 1, 0, w, "GetCurrentDirectory");),
    TWO("GetTempPath", return text_out(x, a, 1, 0, w, "GetTempPath");),
    TWO("GetModuleFileName", return text_out(x, a, 1, 2, w, "GetModuleFileName");),
    TWO("PathAppend", return append_path(x, a, w);),
    TWO("PathAddBackslash", x.max_path(a[0], w, a.e, "PathAddBackslash"); return Val();),
    TWO("PathAddExtension", x.max_path(a[0], w, a.e, "PathAddExtension"); return truth_value(x, a);),
    TWO("PathCanonicalize", x.max_path(a[0], w, a.e, "PathCanonicalize"); if (a[0].k == VK::Ptr) x.input_text(a[0], 260 * w, w, x.text_from(a[1], w)); return truth_value(x, a);),
    TWO("CreateProcess", return create_process(x, a, 0, w, "CreateProcess");),
    TWO("CreateProcessAsUser", return create_process(x, a, 1, w, "CreateProcessAsUser");),
    TWO("ShellExecute", x.command(a[2], w, a.e, "ShellExecute"); return x.fresh(Types::long_type, FromSystem, true, a.e->loc, 0, 1 << 20);),
    {"WinExec", [](X& x, A& a) { return x.command(a[0], 1, a.e, "WinExec"), error_code(x, a); }},
    TWO("LoadLibrary", return load_library(x, a, w);),
    TWO("LoadLibraryEx", return load_library(x, a, w);),
    {"dlopen", [](X& x, A& a) {
        x.misused(114, a.e->loc, "which library 'dlopen' loads comes from outside: its code runs with all rights that this program has", x.text_from(a[0]));
        return x.fresh(Types::long_type, FromSystem, true, a.e->loc, 0, 1 << 20);
    }},
    {"FreeLibrary", truth_value},
    TWO("SetComputerName",
        x.misused(15, a.e->loc, "the new name of this computer comes from outside: whoever gives it can make others take the computer for another one", x.text_from(a[0], w));
        return truth_value(x, a);),
    TWO("SetEnvironmentVariable",
        x.environment.clear(), x.sets_environment(a[0], a[1], w, a.e);
        return truth_value(x, a);),
    {"WideCharToMultiByte", narrowed},
    {"VirtualLock", [](X& x, A& a) { if (a[0].k == VK::Ptr) x.obj(a[0].obj).locked = true; return truth_value(x, a); }},
    {"mlock", [](X& x, A& a) { if (a[0].k == VK::Ptr) x.obj(a[0].obj).locked = true; return quiet_ok(x, a); }},
    {"VirtualUnlock", truth_value},
    // what SecureZeroMemory comes down to
    {"__stosb", [](X& x, A& a) { return x.fill_bytes(a[0], a[1], a[2], 1, a.e, "SecureZeroMemory"), Val(); }},

    TWO("LogonUser", return log_on(x, a, w);),
    {"NetUserSetInfo", [](X& x, A& a) {
        if (a[2].cint() && a[2].i == 1003 && !x.lib())
            x.hint(620, a.e->loc, "this sets a new password without asking for the old one: 'NetUserChangePassword' checks it");
        return error_code(x, a);
    }},
    {"NetUserChangePassword", [](X& x, A& a) {
        for (usize k : {2, 3})
            if (x.halt == Halt::No) x.password(a[k], 4, a.e, "NetUserChangePassword");
        return error_code(x, a);
    }},
    {"crypt", [](X& x, A& a) { return x.password(a[0], 1, a.e, "crypt"), x.halt == Halt::No ? x.outside_text(a.e, true, FromSystem) : Val(); }},

    TWO("RegCreateKey", if (local_machine(a[0])) whole_machine(x, a.e, "RegCreateKey"); return open_key(x, a, 2);),
    TWO("RegCreateKeyEx",
        if (local_machine(a[0]) && changes_keys(a[5])) whole_machine(x, a.e, "RegCreateKeyEx");
        all_rights(x, a[5], key_all, a.e, "RegCreateKeyEx");
        return open_key(x, a, 7);),
    TWO("RegOpenKeyEx",
        if (local_machine(a[0]) && changes_keys(a[3])) whole_machine(x, a.e, "RegOpenKeyEx");
        all_rights(x, a[3], key_all, a.e, "RegOpenKeyEx");
        return open_key(x, a, 4);),
    TWO("SHRegCreateUSKey",
        if (a[4].cint() && a[4].i & 12) whole_machine(x, a.e, "SHRegCreateUSKey");  // SHREGSET_HKLM, SHREGSET_FORCE_HKLM
        all_rights(x, a[1], key_all, a.e, "SHRegCreateUSKey");
        return open_key(x, a, 3);),
    TWO("SHRegOpenUSKey",
        if (a[4].cint() && a[4].i && changes_keys(a[1])) whole_machine(x, a.e, "SHRegOpenUSKey");
        all_rights(x, a[1], key_all, a.e, "SHRegOpenUSKey");
        return open_key(x, a, 3);),
    {"RegCloseKey", error_code}, {"SHRegCloseUSKey", error_code},

    TWO("CryptAcquireContext", return new_cipher(x, a, a[0], false, 0);),
    {"CryptCreateHash", create_hash}, {"CryptHashData", hash_data}, {"CryptDeriveKey", derive_key},
    {"CryptGenKey", [](X& x, A& a) { return broken_cipher(x, a[1], a.e, "CryptGenKey"), new_cipher(x, a, a[3], true, a[1].cint() ? a[1].i : 0); }},
    {"CryptEncrypt", [](X& x, A& a) { return run_cipher(x, a, true, "CryptEncrypt"); }},
    {"CryptDecrypt", [](X& x, A& a) { return run_cipher(x, a, false, "CryptDecrypt"); }},
    {"CryptGetHashParam", [](X& x, A& a) {
        Val n = a[3].k == VK::Ptr ? x.load(a[3], Types::uint_type, a.e) : Val();
        if (a[2].k == VK::Ptr && !x.use(n, a.e) && x.region(a[2], n, Acc::Write, a.e, "CryptGetHashParam") && x.halt == Halt::No)
            x.blur(a[2].obj, a[2].i, i64(min<i128>(x.range(n, Types::uint_type).hi, most_bytes)), FromSystem);
        return truth_value(x, a);
    }},
    {"CryptGenRandom", [](X& x, A& a) {
        if (Val n = a[1]; !x.use(n, a.e) && x.region(a[2], n, Acc::Write, a.e, "CryptGenRandom") && x.halt == Halt::No && a[2].k == VK::Ptr)
            x.blur(a[2].obj, a[2].i, i64(min<i128>(x.range(n, Types::uint_type).hi, most_bytes)), FromSystem);
        return truth_value(x, a);
    }},
    {"CryptDestroyKey", [](X& x, A& a) { return truth_value(x, a); }}, {"CryptDestroyHash", truth_value}, {"CryptReleaseContext", truth_value},
    TWO("CryptStringToBinary", return decode(x, a, w);),

#define FILTER(name, k) TWO(name, return x.filter(a[k - 2], a[k], w, a.e, name), error_code(x, a);), {name, [](X& x, A& a) { return x.filter(a[k - 2], a[k], 1, a.e, name), error_code(x, a); }}
    FILTER("ldap_search", 3), FILTER("ldap_search_s", 3), FILTER("ldap_search_ext", 3), FILTER("ldap_search_ext_s", 3), FILTER("ldap_search_st", 3),
    TWO("ldap_init", return x.fresh(Types::long_type, FromSystem, true, a.e->loc, 0, 1 << 20);), {"ldap_connect", error_code}, {"ldap_unbind", error_code}, {"ldap_msgfree", error_code},

    {"WSAStartup", error_code}, {"WSACleanup", quiet_ok}, {"WSAGetLastError", error_code},
    {"closesocket", [](X& x, A& a) { return close_it(x, a, "closesocket", Resource::Fd); }},

    {"GetFileTime", file_time}, {"SetFileTime", set_file_time},
    {"GetDesktopWindow", screen}, {"GetDC", screen}, {"GetWindowDC", screen},
    {"BitBlt", [](X& x, A& a) {
        if (a[5].from & FromScreen) x.hint(506, a.e->loc, "this copies all that is on the screen, whatever program shows it");
        return truth_value(x, a);
    }},
    {"GetSystemTime", [](X& x, A& a) { return x.havoc(a[0]), Val(); }},

    // the C library's functions under the names that they have only there
    {"_spawnl", [](X& x, A& a) { return spawn(x, a, "_spawnl", true, false); }}, {"_wspawnl", [](X& x, A& a) { return spawn(x, a, "_wspawnl", true, false); }},
    {"_spawnlp", [](X& x, A& a) { return spawn(x, a, "_spawnlp", true, true); }}, {"_wspawnlp", [](X& x, A& a) { return spawn(x, a, "_wspawnlp", true, true); }},
    {"_spawnv", [](X& x, A& a) { return spawn(x, a, "_spawnv", false, false); }}, {"_wspawnv", [](X& x, A& a) { return spawn(x, a, "_wspawnv", false, false); }},
    {"_spawnvp", [](X& x, A& a) { return spawn(x, a, "_spawnvp", false, true); }}, {"_wspawnvp", [](X& x, A& a) { return spawn(x, a, "_wspawnvp", false, true); }},
    {"_execl", [](X& x, A& a) { return replace_program(x, a, "_execl", true, false); }}, {"_wexecl", [](X& x, A& a) { return replace_program(x, a, "_wexecl", true, false); }},
    {"_execlp", [](X& x, A& a) { return replace_program(x, a, "_execlp", true, true); }}, {"_wexeclp", [](X& x, A& a) { return replace_program(x, a, "_wexeclp", true, true); }},
    {"_execv", [](X& x, A& a) { return replace_program(x, a, "_execv", false, false); }}, {"_wexecv", [](X& x, A& a) { return replace_program(x, a, "_wexecv", false, false); }},
    {"_execvp", [](X& x, A& a) { return replace_program(x, a, "_execvp", false, true); }}, {"_wexecvp", [](X& x, A& a) { return replace_program(x, a, "_wexecvp", false, true); }},
    {"_wsystem", [](X& x, A& a) { return x.command(a[0], 4, a.e, "_wsystem"), quiet_ok(x, a); }},
    {"_popen", [](X& x, A& a) { return x.command(a[0], 1, a.e, "_popen"), open_file(x, a, "_popen"); }},
    {"_wpopen", [](X& x, A& a) { return x.command(a[0], 4, a.e, "_wpopen"), open_file(x, a, "_wpopen"); }},
    {"_pclose", [](X& x, A& a) { return close_it(x, a, "_pclose", Resource::Stream); }},
    {"_close", [](X& x, A& a) { return close_it(x, a, "_close", Resource::Fd); }},
    {"_wfopen", [](X& x, A& a) { return open_by_name(x, a, "_wfopen", 4); }},
    {"_wfreopen", [](X& x, A& a) { return x.path(a[0], 4, a.e, "_wfreopen"), open_file(x, a, "_wfreopen"); }},
    {"_open", [](X& x, A& a) { return open_number(x, a, "_open", 1); }}, {"_wopen", [](X& x, A& a) { return open_number(x, a, "_wopen", 4); }},
    {"_read", [](X& x, A& a) { return input_bytes(x, a, a[1], a[2], "_read", false, Val()); }},
    {"_write", [](X& x, A& a) { return bytes_out(x, a, "_write"); }},
    {"_wgetenv", from_environment},
    {"_wputenv", [](X& x, A& a) {
        x.environment.clear(), x.sets_environment(a[0], a[0], 4, a.e);
        return quiet_ok(x, a);
    }},
    {"_wremove", [](X& x, A& a) { return x.path(a[0], 4, a.e, "_wremove"), quiet_ok(x, a); }},
    {"_wunlink", [](X& x, A& a) { return x.path(a[0], 4, a.e, "_wunlink"), quiet_ok(x, a); }},
    {"_snprintf", [](X& x, A& a) { return x.formatted(a[2], a[3], 1, a.e, &a[0], &a[1], "_snprintf"); }},
    {"_vsnprintf", [](X& x, A& a) { return x.formatted(a[2], a[3], 1, a.e, &a[0], &a[1], "_vsnprintf"); }},
    {"_snwprintf", [](X& x, A& a) { return x.formatted(a[2], a[3], 4, a.e, &a[0], &a[1], "_snwprintf"); }},
    {"_vsnwprintf", [](X& x, A& a) { return x.formatted(a[2], a[3], 4, a.e, &a[0], &a[1], "_vsnwprintf"); }},
};

// Names that mean the same as one of the C library's functions
static const struct { const char *name, *as; } other_names[] = {
    {"_strdup", "strdup"}, {"_wcsdup", "wcsdup"}, {"_stricmp", "strcasecmp"}, {"_strnicmp", "strncasecmp"}, {"_wcsicmp", "wcscasecmp"}, {"_wcsnicmp", "wcsncasecmp"},
    {"_unlink", "unlink"}, {"_rmdir", "rmdir"}, {"_fdopen", "fdopen"}, {"_putenv", "putenv"}, {"_mktemp", "mktemp"}, {"_tempnam", "tempnam"}, {"_putws", "puts"},
    {"lstrcpyA", "strcpy"}, {"lstrcpyW", "wcscpy"}, {"lstrcatA", "strcat"}, {"lstrcatW", "wcscat"}, {"lstrlenA", "strlen"}, {"lstrlenW", "wcslen"},
    {"lstrcmpA", "strcmp"}, {"lstrcmpW", "wcscmp"}, {"lstrcmpiA", "strcasecmp"}, {"lstrcmpiW", "wcscasecmp"}, {"wsprintfA", "sprintf"},
};

StringView Exec::usual_name(StringView name) {
    static const UnorderedMap<StringView, const char*> all = [] {
        UnorderedMap<StringView, const char*> m;
        for (const auto& s : other_names) m.emplace(s.name, s.as);
        return m;
    }();
    auto it = all.find(name);
    return it == all.end() ? StringView() : StringView(it->second);
}

// What is looked for in a directory of people. filter is written in a language of its own, such as (&(cn=Doe)(ou=Sales))
void Exec::filter(const Val& base, const Val& p, u32 w, const Expr* e, const char* what) {
    Val q = p;
    if (use(q, e) || lib()) return;
    if (const Src from = text_from(q, w); from & FromInput)
        misused(90, e->loc, String("the filter for '") + what + "' comes from outside, at least in part: with ')' and '*' in it, it finds other entries than those that were meant", from);
    else
        misused(90, e->loc, String("where '") + what + "' looks comes from outside", text_from(base, w));
}

NativeTable Exec::windows_natives() { return {windows_table, std::size(windows_table)}; }

}
