// The checker of -fchecked. It runs the program while it is compiled: not with real input, but with symbols that stand
// for all that the input can be, and once for every way that the program can take. Whatever would go wrong on such a way
// is reported as a warning with a CWE number.
//
//   exec.cpp     expressions, statements and calls
//   memory.cpp   objects, bytes, strings, and what may be done with a pointer
//   numbers.cpp  arithmetic with symbols, and what a condition says about them
//   library.cpp  what the functions of the C library do
//   streams.cpp  C++ streams, files, sockets, threads and signals
//   windows.cpp  what the functions of Windows do, and what is done with passwords
//   shape.cpp    bugs that show in the text of the program without running it
//   check.cpp    the way through the program, and the reports
//   roots.cpp    where the checker starts, and how several processes share the work
//   separate.cpp what is different in a file that is compiled by itself
//
// The checker knows nothing about how a program was written to test it: no file name, function name or macro of the
// user's code plays a role.

#pragma once
#include "check/copy.h"
#include "check/state.h"

namespace Ftl::Check {

enum class Halt : u8 {
    No,
    Thrown,  // an exception is on its way
    Ended,   // the program ends here, or the rest of this way is not worth following
    Library, // a library function takes too long to follow
    Thread,  // the thread ends here
};
enum class Flow : u8 { Next, Break, Continue, Return, Goto };
enum class Acc : u8 { Read, Write };

struct Finding {
    int cwe = 0;
    enum Sort : u8 { Bug, Nomem, Style } sort = Bug;  // Nomem: when there is no memory left. Style: need not go wrong
    SrcLoc at;
    String text;
    Vec<Pair<SrcLoc, String>> notes;

    // The same bug at the same place is only reported once
    static u64 key(int cwe, SrcLoc at, bool nomem = false) { return (u64(at.line) << 32 | (at.col & 0xffff) << 16) ^ u64(cwe) ^ u64(nomem) << 15; }
    u64 key() const { return key(cwe, at, sort == Nomem); }
};

// A value that the user's code stores somewhere. It keeps its number wherever it is copied to, and until somebody looks
// at it nobody has
struct Def {
    enum Kind : u8 { Stored, Passed, Initial } kind = Stored;
    bool used = false, over = false;
    const Func* f = nullptr;    // that stores it
    const Var* var = nullptr;   // that it is stored in
    SrcLoc at, over_at;         // where it is stored, and where something else is stored over it
    String name;
};

// What the ways through the program showed
struct Facts {
    UnorderedMap<const Stmt*, u8> conds;  // what a condition was: 1 false, 2 true, 4 not known
    Vec<Def> defs;
    UnorderedSet<const Var*> apart;       // globals that a function reads which was only looked at on its own
    Vec<String> passwords;                // that are written in the program
    bool complete = true;                 // every way from the root was followed
    // Known when all roots are done: what may be called from those where that is not so, and the global variables that are
    // named there
    UnorderedSet<const Func*> partly;
    UnorderedSet<const Var*> touched;
};

// A file, a socket, a lock: something that is opened, used and closed
struct Resource {
    enum Kind : u8 { Fd, Stream, Lock, Dir, Pipe, Handle } kind = Fd;
    enum State : u8 { Open, Closed } state = Open;
    bool escaped = false;
    bool bound = false, listening = false, connected = false, socket = false, reuse = false;
    u32 fd = 0;  // the symbol of its number
    u32 number = 0;  // of a stream that fdopen made: the resource that is its number
    i64 kind_of_socket = -1, port = 0, ip = 0;  // what it is bound to, when that is known
    SrcLoc made, gone, reuse_at, bound_at;
    const char* how = "";
    const char* closer = "";              // Handle: the function that closes it
    i64 none = -1;                        // and what stands for none
    Src from = FromInput;                 // where what can be read there comes from
    u32 origin = 0, tied = 0;             // see Val
    u32 since = 0;                        // when it was closed, or locked
    u32 told = 0;                         // the symbol that says whether closing it worked
    const Expr* accepted = nullptr;       // the call that waited for this connection
    u32 holder = 0, depth = 0;            // the thread that has locked it, and how often more than once
    u8 kind_of_lock = 0;                  // 1: one that a thread can lock again, 2: one that says that it is locked
};

// All expressions in there
template <class F> void each_expr(const Stmt* s, F&& fn);
template <class F> void each_expr(const Expr* e, F&& fn) {
    if (!e) return;
    fn(e);
    each_expr(e->a, fn), each_expr(e->b, fn), each_expr(e->third(), fn);
    for (const Expr* x : e->cargs()) each_expr(x, fn);
    if (e->body_stmt()) each_expr(e->body_stmt(), fn);
}
template <class F> void each_expr(const Stmt* s, F&& fn) {
    if (!s) return;
    each_expr(s->init, fn), each_expr(s->expr, fn), each_expr(s->step_expr(), fn), each_expr(s->body, fn), each_expr(s->else_stmt(), fn);
    if (s->kind != StmtKind::Switch)
        for (const Stmt* c : s->clist()) each_expr(c, fn);
}

// The number for writing past the end of something
inline int past_end(const Obj& o) { return o.kind == OK::Heap ? 122 : o.kind == OK::Global ? 787 : 121; }

// A temporary file that the program made, and has to remove
struct TempFile {
    u32 obj;  // its name is there
    i64 at;
    const char* how;
    SrcLoc made;
    u32 fd = 0, nul = 0;  // the symbols that say whether it was made: the number of the file, and whether the stream is null
    bool removed = false;       // or its name was written somewhere
};

// A decision about a value that the checker does not know. Two of them can belong together: when the first is yes, the
// second always is, too, and a way with a yes and a no does not exist. A guess is open as long as its answer is the only
// one that leads here: in the branch that it chose, or until the function ends when the other branch returns. A finding
// is in doubt when a guess that is no longer open had a say in it, and another one was made since then
struct Guess {
    u32 at;       // the time
    usize frame;  // the function that was at work
    bool goes_on = false;  // it decided whether a loop goes on
};

// What the way that was not taken would have changed
struct Change {
    const Var* var;
    enum What : u8 { Itself, Behind, Open, Kept } what;  // the variable, what it points to, whether what it stands for is open, or whether somebody has what it points to
};

struct Exec;
struct Args {
    const Expr* e;
    const Func* f;
    Vec<Val>& v;
    usize n() const { return v.size(); }
    const Val& operator[](usize i) const {
        static const Val none;
        return i < v.size() ? v[i] : none;
    }
};
using Native = Val (*)(Exec&, Args&);
struct NativeEntry {
    const char* name;
    Native fn;
    bool carries = false;  // moves memory around, but does not look at it
};
struct NativeTable {
    const NativeEntry* all;
    usize n;
};
struct NativeTables {
    const NativeEntry* input;
    usize inputs;
    const NativeEntry* system;
    usize systems;
};

// What belongs to one way through the program
struct OneWay {
    u32 nobj = 1;  // object 0 is none
    u32 result = 0;  // what the entry returns or constructs, when that is an object
    Vec<Sym> syms;
    struct Slot { const Var* v; u32 obj; };
    Vec<Slot> env;
    usize env_base = 0;
    UnorderedMap<const Var*, u32> globals;
    UnorderedMap<const Var*, u32> unmet;  // the guesses that decided that others were not changed
    Vec<Pair<const Var*, u32>> order;  // the same, sorted
    UnorderedMap<i64, u32> texts;
    struct Frame {
        const Func* f;
        const Expr* call;
        usize env_base;
        u32 id;
        bool lib;
        u32 obj0;       // the first object made in it
        long began, asked;
        u32 forks;
        u32 epoch;      // when it began
        usize open;     // the guesses that were open then
        u64 chain;      // stands for all the calls that led here
        u32 syms;       // how many there were
    };
    Vec<Frame> frames;
    u32 frame_ids = 0;
    long asked = 0;  // how many conditions there were so far
    struct UndefAt { const Expr* e; u32 obj; bool told; const Func* no_return; i64 at = 0, n = 0; };
    Vec<UndefAt> undefs;
    Vec<Resource> res;
    // The text from the byte `at` on has v characters, or at least so many that are not zero, or at most so many
    struct Len {
        u32 obj, ver, width;
        Val at, v;
        enum How : u8 { Exactly, Least, Most } how = Exactly;
    };
    Vec<Len> lens;
    // What was read or stored at a place that is only known up to a symbol, like a[i]
    struct Spot { u32 obj, ver; Val at; const Type* t; Val v; };
    Vec<Spot> spots;
    struct Old { Val v; bool answer = false; };
    Vec<Old> olds;  // see Sym::was. The first is none. answer: a function that is not known has answered that when it was asked the same before
    // sym is the character with the number at in a text, or the zero behind them, which is at len. ends: the text has no other zero before.
    // With wanted: sym says whether this character is somewhere from byte pos on
    struct CharAt { u32 obj = 0, ver = 0, width = 0, sym = 0; Val pos, at, len; bool ends = false; i64 wanted = -1; };
    Vec<CharAt> chars;  // the first is none
    // What strchr and the like have answered: the same question gets the same answer for as long as the text stays the same.
    // And what functions did that are not known, which may well do that, too
    struct Answer { const Func* f; Vec<Val> args; Vec<u32> vers{}; Val v{}; };
    Vec<Answer> answers;
    // The text at p was compared with a constant one. When they are the same, it begins with these bytes, or that is all of it
    struct Lesson { Val p; u32 ver; u32 w; bool whole; String bytes; Val n{}; };  // with n: strncmp looked at so many, and they are not more than bytes has
    Vec<Lesson> lessons;
    Vec<Pair<String, Val>> environment;  // the variables that were asked for
    Halt halt = Halt::No;
    bool none_left = false;  // the exception comes from where memory is handed out, or from elsewhere in the library
    bool refused = false;    // there was no memory left on this way
    usize threw = 0;         // the innermost function that had to guess before it came to the exception
    const Stmt* seek = nullptr;  // the case or label that is jumped to
    i64 goto_label = 0;
    Val ret;
    SrcLoc ret_at{};
    bool stack_objs = false;     // some memory came from alloca
    Vec<u8> turns;               // the decisions taken so far
    UnorderedMap<u64, Array<u8, 2>> here;  // how often each side was taken on this way
    long lib_steps = 0;
    bool in_loop_test = false;
    bool entering = false;       // it is the first test of the loop
    bool has_to_end() const { return in_loop_test && !entering; }
    const Expr* loop_test = nullptr;  // the last one
    const Stmt* tested = nullptr;     // the loop that it belongs to
    i128 to_go = -1;             // when both sides of it were known: how far they were from each other
    u64 questions = 0;           // stands for what was compared so far, see last_turn
    void question(u64 v) { questions = (questions ^ v) * 0x9e3779b97f4a7c15ull, questions ^= questions >> 32; }
    bool counting = false;       // the loop around this place comes closer to its end with each turn, whatever happens in it
    const Expr* reached = nullptr;  // the pointer that something is read or written through next, not only computed
    // What a file has answered that was asked where it is, or told to go somewhere. When that worked once, it always does
    struct Asked { Val file; u32 answer; };
    Vec<Asked> places;
    Vec<u32> tried;              // the symbols of what calls gave that may have failed, since somebody has asked for errno
    bool sure = false;           // the last decision went by a known value, or by one from outside that can go both ways
    Src chosen = 0;              // where that is from
    u32 forks = 0;               // how many decisions were left open so far
    u32 epoch = 1;               // a time that moves on with every guess and every call
    Vec<Guess> guesses;          // the open ones
    u32 rests = 0;               // a guess that had a say in the values that the last decision went by
    struct Under { u32 on, began; };
    Vec<Under> under;            // the same for the decisions that led into the statements that are at work. began: when the function that decided was called
    u32 loop_rests = 0;          // the same for the decisions so far whether this loop goes on
    u32 call_rests = 0;          // and for where this function returned
    struct Made {
        u32 at, closed;          // closed: when that was, or 0
        const void* site;
        u32 frame;               // the call of the function that was at work
        bool idle = false;       // that a loop is not entered at all. A loop has to ask, so that does not say that it happens
        u32 heard = 0;           // see Sym::heard
        SrcLoc loc{};            // where the question is
        bool null = false;       // whether a pointer is null
        bool macro = false;      // and it is a macro that asks: whoever uses that may well know the answer
        bool changed = false;    // somebody that the checker does not follow would have to have changed what the program knew
        bool aside = false;      // although he was not given it
        u32 against = 0;         // the guess that had a say in what it knew
    };
    Vec<Made> made;              // all of them, in order
    void in_macro(usize from, SrcLoc at) {
        if (from < made.size() && at.line && macro_start_at(at))
            for (; from < made.size(); ++from) made[from].macro = true;
    }
    // What is called without the checker knowing what it does may never come back, as a handler for errors that is reached
    // through a pointer. After a branch with such a call, whatever was so before the call may be the reason for it, and only
    // counts when it shows without the call, too
    u32 stranger = 0;            // when the last such call was
    u32 came_back = 0;           // when the last branch with one ended
    u32 since = 0;               // how long what the last decisions went by is so
    bool far_fetched = false;    // a number that nothing is known about had to be so large that a sum with it wraps around, or a loop to go on so long
    u32 last_open = 0;           // when a decision was left open that nobody outside makes
    u32 pinned = 0;              // how often such a number had to be a single one
    bool two = false;            // two pointers are compared: when one is null just then, nobody has said that the other can be
    Vec<Array<u32, 2>> nulled;   // the guesses so far that a pointer is null: its Val::nul, and the comparison if there was one
    u32 deduced = 0;             // the guess that had a say in the condition that was answered just now, and so in what follows from the answer
    u32 never_null = 0;          // the symbol of all pointers that are not known, but not null
    // The objects whose address went somewhere that the checker does not follow, as far as they hold a number or a pointer
    // that is known. What is stored through a pointer that nothing is known about may be stored there
    Vec<u32> known_loose[2];
    Vec<u32> known_unseen[2];    // the same for the objects behind such pointers. They can also be any other whose address went there
    Vec<Relation> relations;     // what is known about several symbols at once: n + m <= 4096. The first is none
    Vec<u32> answers_used;       // the answers of comparisons that something was computed with, as in 9 + (n > 999999999)
    // The symbols that were made of others, by what they were made of: when the same is computed again, it is the same number
    Array<u32, 512> made_of{};
    Vec<u32> settled;            // those of them that something was found out about
    u32 recalls = 0;             // how often something was read from memory that nobody has seen, see behind
    u32 reads = 0;               // how often the outside was asked
    i64 heap_live = 0;
    i64 scan_count = 0;
    u32 thread = 0, threads = 0; // 0 is main
    long thread_began = 0;
    bool alone = false;          // the thread went on after it had waited for others: this way is only about what it does then
    bool asleep = false;         // some thread waits, and can go on at any time
    Val slept_on;                // when this changes
    Vec<u32> unjoined;
    // away: it went where the checker does not look, so it does not see either who waits there for the thread
    struct Handle { u32 obj, sym, thread; bool away; };
    Vec<Handle> handles;         // the values that stand for threads
    // What threads did to memory that others can see. seen: which threads know that it is done. A thread knows what another
    // one did before it unlocked a mutex or wrote an atomic variable, when it locks that mutex or reads that variable later
    // locked: 1 with a mutex locked, 2 with one that the checker cannot tell apart from others
    // lock_in: the object that a mutex that is locked is in
    struct Touch { u32 obj, thread; i64 lo, hi; bool write; u8 locked; u32 lock_in, tied, open; u64 seen; SrcLoc at; };
    Vec<Touch> touches;
    struct Handed { u32 obj; i64 at; u32 thread; usize touches; };
    Vec<Handed> handed;
    static u64 bit(u32 thread) { return u64{1} << min<u32>(thread, 63); }
    Vec<usize> building;         // how many touches there were when the static variables that get their values now began with that
    bool atomic = false;         // what is read or written now is
    enum Others : u8 { None, Started, All };
    Others others = None;        // which other threads were at work in the meantime: those that main started, or also those that started this one
    Vec<const Func*> started;    // the functions of the threads so far. Null: one that the checker does not know
    u32 watches = 0;             // how often something was read that others can change at any time, or was waited for them
    Val watched;                 // the last one of these
    int locks_held = 0;          // of those that the checker cannot tell apart
    struct LockAt { u32 obj; i64 at; long began; u32 res; };
    Vec<LockAt> locks;
    u8 closed_std = 0;           // which of stdin, stdout and stderr the program has closed: the next file gets the number of the first
    struct Handler { i64 sig; const Func* f; SrcLoc at; };
    Vec<Handler> handlers;       // of signals
    static inline const Expr nowhere{};  // for what the checker computes by itself
    struct Looked { u32 obj, ver; i64 at; SrcLoc loc; const char* how; };
    Vec<Looked> looked;          // names of files that were asked about
    struct Pending { SrcLoc at; u32 sym; String text; };
    Vec<Pending> pending;
    Vec<TempFile> temps;        // calls that failed, and nobody has asked for errno yet
    // A hash or a key. fed: something went into the hash. fixed: all of that is written in the program. alg: which kind of key
    struct Cipher { u32 sym; bool key; i64 alg; bool fed = false, fixed = false; u32 made = 0; SrcLoc at{}; };
    Vec<Cipher> ciphers;
    struct Logon { SrcLoc at; u32 obj; };
    Vec<Logon> logons;           // of somebody whose name comes from outside, and was not written down so far
    bool plain = false;          // what is evaluated next only goes from one place to another
    const Expr* dropped = nullptr;  // the last call that nobody looks at the result of
    usize cleanup_in = 0;           // how deep the function is that cleans up after an exception, in its own way
    const Expr* no_loss = nullptr;  // a conversion that may cut off bits
    const Expr* counts = nullptr;   // n-- where somebody looks at what n was: n-- > 0 may take it below 0
    void look_before(const Expr* x) {
        while (x->kind == ExprKind::Cast) x = x->a;
        if (x->kind == ExprKind::PostInc) counts = x;
    }
    bool left = false;           // the program ended by itself
    bool cut = false;            // the way ends because another one went on from the same state
    const Expr* decl_init = nullptr;
    SrcLoc store_at;             // the assignment that is at work
    Vec<u32> spare;             // objects of variables that are gone, to be used again
    Vec<u32> heaps;             // all that was allocated
    // What is printed to memory piece by piece, by snprintf
    struct Sink {
        u32 obj;
        Val dest, room;
        String text, marks;  // what it begins with, and all constant parts of it
        bool constant;
        Rng len;
        Src from;
        bool open_end;
        bool words = false;  // not only numbers and constant text: whoever gives the input chooses the characters
    };
    Vec<Sink> sinks;
};

// What was seen from one root: a function that the checker starts at. None of them depends on what was seen from another,
// so several processes can look at them at the same time, see roots.cpp
struct Seen {
    Facts facts;
    UnorderedMap<const void*, u32> def_of;
    u32 open = 0;                // how many of the defs were not used so far
    UnorderedMap<const Expr*, bool> served;  // the connections that are accepted there: was something done with one?
    // What a global variable still holds when the program ends, by the place where it was made. That may be how it was
    // meant, so it only counts when nothing ever gives it back
    struct Kept {
        SrcLoc made;
        const Var* in;
        const char* how;  // null for memory
    };
    Vec<Kept> kept;
    UnorderedSet<u64> given_back;
    // The locks that a function other than main has when it returns. That is its purpose, unless it releases them on some way
    Vec<SrcLoc> still_locked;
    UnorderedSet<u64> let_go;
    // The keys that nothing was encrypted or decrypted with before they were gone, unless that is done on some way
    Vec<SrcLoc> keys_idle;
    UnorderedSet<u64> keys_used;
    // Functions that are told to handle a signal, and what is changed while they are
    struct Signal {
        const Func* f;
        SrcLoc at;
        bool crash;  // only one that the program causes itself, by something that is wrong
    };
    struct Part {
        const Var* var;
        i64 lo, hi;
        bool meets(const Part& o) const { return var == o.var && lo < o.hi && o.lo < hi; }
    };
    struct Race {
        Finding f;
        const Func* handler;
        Part part;
        u64 key() const { return place(f.at) * 0x9e3779b97f4a7c15ull ^ u64(usize(handler)); }
    };
    Vec<Signal> signals;
    Vec<Race> races;
    UnorderedSet<u64> raced;     // the keys of those
    void set_handler(const Signal& s);
    Vec<Finding> found;
    UnorderedSet<u64> told;
    UnorderedSet<const Func*> visited;
    UnorderedSet<const Func*> unfinished;  // those of them with places that it did not get to: they are no longer visited
    void not_done(const Func* f) { visited.erase(f), unfinished.insert(f); }
    long steps = 0, max_steps = 0;
    bool exhausted = false;
    int ways = 0;
    long steps0 = 0, more0 = -1;  // when this entry began, and when there were only ways left that go nowhere new
    int ways0 = 0;

    static u64 place(SrcLoc at) { return u64(at.line) << 32 | at.col; }
    void add(Seen&& o);
};

struct Exec : OneWay, Seen {
    const Program& prog;
    const Func* const start;  // main, or null
    const bool one_file;  // of a program that has others
    Exec(const Program& p, bool whole) : prog(p), start(p.main ? p.main : p.unit_main), one_file(!whole) {}
    Vec<Unique<Obj>> pool;
    const Vec<u8>* script = nullptr;  // the decisions to take on this way, as far as they are given
    // The state after the global variables got their values. The next way that decides the same until then starts there
    struct Ready {
        OneWay way;
        Vec<Obj> objs;
    };
    Vec<Unique<Ready>> ready;
    const u32 global_init = interner().intern("__ftl_global_init"), base_flag = interner().intern("__ftl_vb_sub"), error_name = interner().intern("errno");

    // ---- of all ways ----
    const Signal* handling = nullptr;  // while the function that handles it is looked at by itself
    Vec<Part> in_handler;              // the variables that it uses
    UnorderedMap<const Stmt*, bool> returning;
    const Func* entry = nullptr;
    struct Edge { u16 n[2] = {}, waiting[2] = {}; };
    UnorderedMap<u64, Edge> edges;
    // The ways that nobody has followed so far. The first go where no way went, the next go there by another chain of calls
    struct Way { u64 site, chain; const Func* in; Vec<u8> turns; };
    struct Ways {
        Vec<Way> all;
        usize next = 0;
        usize size() const { return all.size() - next; }
        void clear() { all.clear(), next = 0; }
        Way take() { return std::move(all[next++]); }
    } fresh_ways, other_ways, more_ways, poor_ways;  // poor: there is no memory left. They come last
    UnorderedSet<const Stmt*> too_long;  // the loops that some way did not follow to their end
    UnorderedSet<u64> states;    // where decisions were taken, see state_key
    Vec<u64> key_obj, key_sym;  // the number that it got, and in the upper half the round in which that was
    Vec<u32> key_work;
    u64 key_round = 0;
    mutable Vec<u32> res_seen;
    Vec<const Func*> stumbled;  // the functions in which a finding was in doubt
    Vec<u32> look_work, look_seen;  // for look_through: the objects that it comes to, and for each object which call was there last
    u32 look_round = 0;
    int logs_on = -1;            // whether the program calls LogonUser at all
    int frees = -1;              // and free
    // What the next finding rests on: since when that is so, and a guess that had a say in it
    struct Ground {
        u32 origin = 0, tied = 0;
        bool leak = false;  // something was not given back
        Src from = 0;       // where the numbers come from that make it go wrong
    } ground;
    struct On {
        Exec& x;
        Ground was;
        On(Exec& x, u32 origin, u32 tied, bool leak = false, Src from = 0) : x(x), was(exchange(x.ground, {origin, tied, leak, from})) {}
        ~On() { x.ground = was; }
    };
    Src source(const Val& v) const { return v.from | (v.sym ? syms[v.sym].from : 0); }
    On about(const Val& v) { return On(*this, so_since(v), rests_on(v), false, source(v)); }
    On about(const Val& a, const Val& b) { return On(*this, older(so_since(a), so_since(b)), rather(rests_on(a), rests_on(b)), false, source(a) | source(b)); }
    UnorderedMap<const void*, Vec<Change>> changes_in, would_change;
    struct Own { Vec<const Var*> changes; Vec<const Func*> calls; };  // the global variables that a function itself changes, and what it calls
    UnorderedMap<const Func*, Own> own_of;
    UnorderedMap<const Func*, bool> no_way_back, gives_memory, null_too;
    UnorderedMap<const Var*, bool> kept_params;
    struct Known {
        Native fn;
        bool carries;
        bool text = false;  // it changes the string that its first argument points to
        bool asks = false;  // it only looks at what its arguments point to, and changes nothing
    };
    UnorderedMap<const Func*, Known> native_of;
    UnorderedMap<i64, const Func*> by_id;  // the functions that pointers can point to
    UnorderedMap<const Var*, const Func*> by_var;
    UnorderedSet<const Var*> records;
    UnorderedMap<const Var*, Vec<Pair<u32, const Var*>>> class_words;
    Vec<const Func*> dispatchers;          // which call one of those
#ifdef FTL_CHECK_DUMP
    UnorderedMap<const Func*, long> entered, spent;
    SrcLoc last_at;
    struct Step { SrcLoc user, at; const Func* in; bool yes; };
    Vec<Step> trail;  // the open decisions
#endif

    // ---- roots.cpp ----
    void run(Vec<Finding>& out, Facts& out_facts);
    void follow(const Func* root);
    void followed_partly(Vec<const Func*> work);
    void settle();

    // ---- separate.cpp ----
    const Func* own_func(const Val& p);
    const Func* func_behind(const Var* v);
    bool asks_class(const Func* f) const;
    bool is_record(const Val& p);
    void put_records(u32 id);

    // ---- check.cpp ----
    void start_way();
    void run_entry(const Func* f);
    bool fork(const void* place, int poor = -1);  // poor: the side on which there is no memory left
    int poor(const Val& v) const;
    u64 state_key(const void* place);
    SrcLoc user_loc(SrcLoc at) const;
    bool lib() const { return !frames.empty() && frames.back().lib; }
    using Notes = Vec<Pair<SrcLoc, String>>;
    bool report(int cwe, SrcLoc at, String text, Notes notes = {}, bool style = false);
    bool hint(int cwe, SrcLoc at, String text, Notes notes = {}) {  // of what need not go wrong
        return report(cwe, at, std::move(text), std::move(notes), true);
    }
    // Something from outside is used as it is. That only hurts when it is from somebody else
    bool misused(int cwe, SrcLoc at, String text, Src from) { return from & FromInput && report(cwe, at, std::move(text), {}, !by_others(from)); }
    bool doubtful(u32 origin, u32 tied, SrcLoc at = {});
    void guessed(const void* site) {
        guesses.push_back({++epoch, frames.size() - 1}), made.push_back({epoch, 0, site, frames.empty() ? 0 : frames.back().id});
    }
    Made& made_at(u32 at) {
        return *std::lower_bound(made.begin(), made.end(), at, [](const Made& m, u32 t) { return m.at < t; });
    }
    void close(usize open) {  // all but the first of the open guesses
        for (; guesses.size() > open; guesses.pop_back()) made_at(guesses.back().at).closed = epoch;
    }
    bool lost(const Val& v) const;
    bool asks_null(const Val& v) const;
    bool makes_sense(const Val& v) const;
    u32 counted(Val v, i128& up) const;
    // The guess that had a say in a value, or in what can be said about it
    u32 rests_on(const Val& v) { return v.sym ? rather(v.tied, syms[v.sym].bound) : v.tied; }
    // Which numbers it is not can rest on another one
    u32 rules_out(const Val& v) const { return v.sym ? syms[v.sym].ruled : 0; }
    // The same with all that a number was computed from
    u32 rests_deep(const Val& v, int depth = 0) {
        if (!v.sym || depth > 4) return rests_on(v);
        const Sym& s = syms[v.sym];
        return rather(rests_on(v), rather(rests_deep(s.x, depth + 1), rests_deep(s.y, depth + 1)));
    }
    // Since when a value is what it is
    u32 so_since(const Val& v) const {
        if (v.nul && !syms[v.nul].r.hi) return syms[v.nul].origin;
        const u32 guess = v.sym && syms[v.sym].r.one() ? syms[v.sym].bound : 0;
        return guess & several ? v.origin : max(v.origin, guess);
    }
    u32 heard(const Val& v, int depth = 0) const;
    u32 null_since(const Val& v) const;
    bool strange(u32 origin) const { return origin && origin < came_back; }
    // Whether all that led here is known, or chosen from outside
    bool firm(const Val& v) { return guesses.empty() && !rests_on(v); }
    void settle(usize open, const Stmt* other, bool unseen = false);
    void tie(u32 id, u32 at);
    void tie_changes(const Vec<Change>& all, u32 at, bool also = false, bool unseen = false);
    template <class T> const Vec<Change>& changes_of(const T* s);
    template <class T> const Vec<Change>& all_changes_of(const T* s);
    const Own& itself(const Func* f);
    enum Leaves : u8 { Stays, Out, Nowhere, NextTurn };
    Leaves leaves(const Stmt* s, int depth = 0);
    bool ends(const Expr* e, int depth = 0);
    u32 tied() const { return guesses.empty() ? 0 : guesses.back().at; }
    // What a value is tied to that two guesses had a say in. Two that were made one after the other need not go together
    static constexpr u32 several = 1u << 31;
    u32 rather(u32 a, u32 b) {
        if (!a || !b || a == b) return a ? a : b;
        if ((a | b) & several) return several;
        if (a > b) std::swap(a, b);
        u32 end = made_at(a).closed;
        return end && end < b ? several : b;
    }
    SrcLoc blame(long since, SrcLoc at, Notes& notes) const;
    SrcLoc passed_in(const Expr* e, SrcLoc at, Notes& notes) const;
    SrcLoc outside(SrcLoc at) const;
    void end_way(Halt h = Halt::Ended) {
        if (halt == Halt::No) halt = h;
    }
    void leaks();
    bool hands_out(const Func* f);
    bool gives_null(const Func* f);
    bool keeps(const Func* f, usize k);
    void offered(const Val& v);
    void never_back(u32 id);
    bool never_frees();
    void lost_here(const Val& r);
    void at_end();
    // what can be reached from there gets the number who
    void mark(u32 o, Vec<u32>& seen, u32 who) const;
    void mark(const Val& v, Vec<u32>& seen, u32 who) const;
    void used(const Val& v) {
        if (v.def) used(v.def);
    }
    void used(u32 def) {
        if (open && !facts.defs[def].used) facts.defs[def].used = true, --open;
    }
    void over(u32 def);
    void look_through(const Val& p);
    void look_at_all(bool only_shared = false);
    u32 new_def(const void* site, Def::Kind kind, const Var* v, SrcLoc at, String name);
    bool tracked(const Expr* e, const Val& v);
    String text(const Expr* e) const;
    String name(const Val& p) const;
    static String size_text(i128 n) { return num_text(n) + (n == 1 ? " byte" : " bytes"); }

    // ---- memory.cpp ----
    static const Type* root_type(const Obj& o) {  // what a variable is made of. Bytes can hold anything
        const Type* t = o.unseen ? o.mixed ? nullptr : o.as : o.var ? o.var->ty : nullptr;
        while (t && t->kind == TypeKind::Array) t = t->base;
        return t && t->size > 1 ? t : nullptr;
    }
    void list(Obj& o) {
        for (int k = 0; k < 2; ++k)
            if (!(o.listed & 1 << k)) o.listed |= u8(1 << k), (o.unseen ? known_unseen : known_loose)[k].push_back(o.self);
    }
    // Something of type t is stored nobody knows where, but not in the object but. t null: of any type. in: a part of such a struct
    void wild(const Type* t, u32 but = 0, const Type* in = nullptr);
    void forget(Vec<u32>& ids, bool pointers, u32 but, const Type* in);
    void used_as(Obj& o, const Type* in);
    void handed_over(const Val& p, int depth = 0, i64 n = -1);
    Val was_there(const Obj& o, i64 at, const Type* t) const;
    void remember_old(const Val& v, const Val& old, bool answer = false);
    Rng before(const Val& v, int depth = 0) const;
    void against(Made& m, const Val& v, int depth = 0);
    // The other answer to the guesses after the first `open` ends the program: then they were none
    void no_guess(usize open) {
        for (usize k = open; k < guesses.size(); ++k) far_fetched |= made_at(guesses[k].at).aside;
        guesses.resize(min(open, guesses.size()));
    }
    bool can_share(const Type* a, const Type* b);
    UnorderedMap<u64, bool> sharing;
    // What had a say in whether an object still exists. When it can be reached in ways that the checker does not follow,
    // that is every guess
    u32 end_tied(const Obj& o) const { return o.loose && !made.empty() && made.back().at > o.origin ? several : o.gone_tied; }
    void scatter(u32 id);      // something is stored in it, and nobody knows where
    void ends_text(const Val& s);
    // Little is known of unseen memory, and what is stored somewhere in it says nothing about the rest
    static bool ties_values(const Obj& o) { return o.unseen && o.side.size() < 200; }
    void changed(Obj& o, const Type* t = nullptr) {
        ++o.ver, o.since = steps;
        if (o.loose) list(o);
        if (!o.unseen && (o.loose || o.kind == OK::Global))
            for (int k = 0; k < 2; ++k)
                if (!known_unseen[k].empty() && (!t || t->is_ptr() == (k == 1))) forget(known_unseen[k], k == 1, 0, root_type(o));
        if (!guesses.empty() && !o.scalar && !(t && ties_values(o))) o.tied = rather(o.tied, tied());
    }
    Obj& obj(u32 id) { return *pool[id]; }
    const Obj& obj(u32 id) const { return *pool[id]; }
    u32 new_obj(OK kind, i64 size, SrcLoc made, bool scalar = false);
    void gone(u32 id, SrcLoc at);  // the variable's scope ends
    u32 text_obj(i64 index, i64 size);
    u32 global_obj(const Var* v), new_global(const Var* v);
    void first_values(u32 id, const Var* v);
    u32 local_obj(const Var* v);
    void declare(const Var* v, u32 o);
    Val var_addr(const Var* v);
    Val heap(const Val& size, How how, const Expr* at, bool zero, bool may_fail);
    void spill(Obj& o);
    bool grow(Obj& o, i64 to);
    u8 state(Obj& o, i64 at) { return grow(o, at + 1) && at < i64(o.s.size()) ? o.s[at] : o.beyond && at >= most_bytes ? BUnk : o.fill; }
    Val read(u32 id, i64 at, const Type* t, const Expr* e);
    Val pieces(const Obj& o, i64 at, const Type* t, Src from, SrcLoc loc);
    Val read_bits(u32 id, i64 at, const Type* t, const Expr* e);
    Val other_view(const Val& v, const Type* t, const Expr* e);
    void write(u32 id, i64 at, const Type* t, const Val& v);
    bool was_null(const Obj& o, i64 at) const;
    void put_side(Obj& o, i64 at, u8 n, const Val& v);
    void set_state(Obj& o, i64 at, i64 n, u8 st, u8 byte = 0);
    void turn(Obj& o, i64 at, i64 n, u8 a, u8 b, u8 c);
    void copy(u32 d, i64 doff, u32 s, i64 soff, i64 n);
    void copied_to(const Val& d, const Val& s) {
        if (s.k == VK::Ptr && (d.k != VK::Ptr || obj(d.obj).kind != OK::Local || obj(d.obj).loose)) obj(s.obj).copied = true;
    }
    void blur(u32 id, i64 at, i64 n, Src from);
    struct Near {
        i128 lo, hi, end;
    };
    Near near(const Val& p) const;
    void blur_near(const Val& p, i128 n, Src from);
    void havoc(const Val& p, int depth = 0, i64 n = -1);
    void keep_was(Obj& o);
    void escapes(const Val& p);
    // The resource whose number this is, or a part of it
    u32 res_in(const Val& v) const {
        if (v.k != VK::Int || v.res || !v.sym) return v.k == VK::Int ? v.res : 0;
        const Sym& s = syms[v.sym];
        return s.op == SOp::And || s.op == SOp::Div || s.op == SOp::Shr || s.op == SOp::Convert ? s.x.res : 0;
    }
    Notes why_null(u32 tied, SrcLoc at, bool asked);
    bool was_freed(const Val& p, Acc a, const Expr* e, const char* what);
    bool usable(const Val& p, Acc a, const Expr* e, const char* what = nullptr);
    Rng offset(const Val& p) const;
    bool region(const Val& p, const Val& n, Acc a, const Expr* e, const char* what = nullptr);
    Val with_name(const Val& v, const Type* t, const Expr* e);
    void named(Val& v, u32 id, i64 at, const Type* t, const Expr* e);
    u32 behind(const Val& p);
    static constexpr i64 ahead = 64;  // where the pointer leads to in that object: what lies before it can be told apart, too
    void dump_access(const char* what, u32 id, const Val& p, const Val& v, const Expr* e);
    bool not_null(const Val& v) const;
    Val once_more(const Val& old) const;
    Val load(const Val& p, const Type* t, const Expr* e);
    Val load_any(const Val& p, const Type* t, const Expr* e);
    const Spot* spot_at(const Val& p, const Type* t) const;
    Val element(const Val& p, const Type* t, const Expr* e);
    Val any_element(const Val& p, const Type* t, const Expr* e);
    void remember(const Val& p, const Type* t, const Val& v);
    void keep_spots(const Val& p, i64 n, u32 was);
    void next_ver(Obj& o, bool pointers);
    void moved(u32 from, u32 to);
    void store(const Val& p, const Type* t, Val v, const Expr* e);
    void store_any(const Val& p, const Type* t, Val v, const Expr* e);
    void copy_agg(const Val& d, const Val& s, i64 n, const Expr* e);
    bool was_number(const Val& v) const;
    bool chosen_text(const Val& p, u32 w);
    Val length(const Val& p, u32 w, const Expr* e, const char* what, i64 most = INT64_MAX);
    Val length_up_to(const Val& p, u32 w, const Val& n, const Expr* e, const char* what);
    Val located(const Val& p);  // the same as a Ptr, if there is one
    Val chars_between(const Val& at, const Val& p, u32 w);
    Rng gap(const Val& a, const Val& b) const { Sum s; return spread(a, 1, s), spread(b, -1, s), range(s); }  // a - b
    Vec<Len> texts_in(const Val& p) const;
    void text_is(const Val& p, u32 w, const Val& v, Len::How how);
    void text_goes(const Val& p, u32 w, const Val& v, Len::How how, const Vec<Len>& was);
    Val text_len(const Val& p, u32 w);
    void char_of(const Val& c, const Val& p, const Type* t);
    void searched(const Val& p, u32 w, i64 wanted, u32 sym);
    void contains(const Val& p, u32 w, const String& marks, const Val& when = Val::num(1));
    bool char_seen(u32 sym, int depth);
    bool looked_up(u32 sym, int depth);
    bool constant_text(const Val& p, String& out, u32 w = 1);
    bool begins(const Val& p, StringView with);
    Src text_from(const Val& p, u32 w = 1);
    u32 text_width(const Val& p, u32 w);
    void copy_text(const Val& d, const Val& s, const Val& len, u32 w, const Expr* e);
    void input_text(const Val& p, i64 n, u32 w, Src from, i64 least = 0);
    Obj* target(const Val& p, i64* at) {
        if (p.k != VK::Ptr) return nullptr;
        if (p.sym) {
            Rng r = offset(p);
            if (!r.one()) return nullptr;
            *at = i64(r.lo);
        } else {
            *at = p.i;
        }
        if (*at > INT64_MAX / 2 || *at < INT64_MIN / 2) return nullptr;  // nothing is that large, and what is added to it must not wrap around
        return &obj(p.obj);
    }
    void release(const Val& p, How how, const Expr* e);
    Val size_of(u32 id) const {
        const Obj& o = obj(id);
        return o.size >= 0 ? Val::num(o.size) : o.vsize;
    }

    // ---- numbers.cpp ----
    u32 new_sym(Rng r, const Type* t, Src from, Ends wide, SrcLoc loc);
    Val fresh(const Type* t, Src from, Ends wide, SrcLoc loc);
    Val fresh(const Type* t, Src from, Ends wide, SrcLoc loc, i128 lo, i128 hi);
    u32 base(const Val& p) const { return p.res ? p.res : p.nul != never_null ? p.nul : 0; }  // stands for the pointer that an unknown one was made from
    // The symbol that says where an unknown pointer leads to, up to a number that is known. When a number was added to its
    // base that is not known, that is one of its own, which it gets as the value of a variable
    u32 some_place() {  // the null symbol of a pointer that leads somewhere
        if (!never_null) never_null = new_sym({1, 1}, Types::int_type, 0, false, {}), syms[never_null].isnull = true;
        return never_null;
    }
    static bool inside(const Val& p) { return p.k == VK::Unk && p.i && !p.mul; }  // &p->member is not null, whatever p is
    bool own(const Val& p) const { return p.mul && p.nul && p.nul != never_null; }
    u32 place_of(const Val& p) const { return !p.mul ? base(p) : own(p) ? p.nul : 0; }
    struct Root { u32 place; Val by; };  // an unknown pointer is by bytes after another one
    Root root_of(const Val& p) const {
        const u32 s = place_of(p);
        if (!s || syms[s].op != SOp::At) return {s, Val::num(p.i)};
        Root r{place_of(syms[s].x), syms[s].y};
        return r.by.i += p.i, r;
    }
    Val counted_on(const Val& p, const Val& by);
    bool nameless(const Val& v) const { return v.k == VK::Unk && !v.given && (!v.nul || (v.mul && v.nul == never_null)); }
    Bits bits(const Val& v, int depth = 0) const, bits_of_address(const Val& p) const;
    bool alike(const Val& a, const Val& b) const;
    u32& made_of_these(SOp op, const Val& x, const Val& y);
    u32 again(SOp op, ExprKind how, const Type* t, const Val& x, const Type* xt, const Val& y);
    Val derived(SOp op, const Type* t, Rng r, Ends wide, const Val& x, const Type* xt, const Val& y, SrcLoc loc, ExprKind how = {});
    Val derived_fp(SOp op, const Type* t, f64 lo, f64 hi, Ends wide, const Val& x, const Type* xt, const Val& y, SrcLoc loc);
    Rng range(const Val& v, const Type* t) const;
    // Adds mul * v, as far as v was made by adding and taking away
    void spread(const Val& v, i128 mul, Sum& to, int depth = 0) const;
    Rng range(const Sum& s) const;
    i128 upper(const Sum& s, int depth, int& work) const;
    Rng now(u32 sym, int depth = 0) const;
    bool can_be0(const Val& v, const Type* t) const;
    Rng plain_range(const Sum& s) const;
    Rng tight(const Val& v, const Type* t) const;     // with all that is known about what it was made of
    bool not_negative(const Sum& s, Ends real = true, int depth = 0);  // from now on. False when that cannot be
    bool relate(u32 relation, u32 but, int depth);
    bool at_most(const Val& v, const Val& end, i64 less = 0, int depth = 0);  // v <= end - less from now on
    Ends ends(const Val& v, int depth = 0) const;
    bool ends_real(const Val& v) const { return bool(ends(v)); }
    bool know_bits(u32 sym, Bits b, int depth);       // false when they cannot be so
    bool pass_bits(u32 sym, Bits b, int depth);
    Val linear(const Val& v, i128 mul, i128 add, const Type* t, SrcLoc loc);
    Val arith(ExprKind k, const Val& a, const Val& b, const Type* t, const Expr* e);
    Val calculate(ExprKind k, Val a, Val b, const Type* t, const Expr* e);
    Val arith_fp(ExprKind k, const Val& a, const Val& b, const Type* t, const Expr* e);
    bool of_length(const Val& v) const;
    void answer(u32 id);
    Val compare(ExprKind k, const Val& a, const Val& b, const Type* t, const Expr* e);
    Val convert(Val v, const Type* from, const Type* to, const Expr* e);
    Val negate(const Val& v, const Type* t, const Expr* e);
    bool narrow(u32 sym, i128 lo, i128 hi, int depth = 0, Ends real = true);  // real: whether these ends can be reached
    bool learn(usize lesson);
    bool narrow_fp(u32 sym, f64 lo, f64 hi, int depth = 0);
    bool limit(const Val& v, const Type* t, i128 lo, i128 hi, int depth = 0, Ends real = true);
    bool had_memory(const Val& size, int depth = 0);  // there was so much
    bool exclude(const Val& v, const Type* t, i128 c, int depth = 0);
    bool possible(const Val& v, const Type* t, i128 c) const;
    bool assume(ExprKind k, const Val& a, const Val& b, const Type* t, bool yes, int depth = 0);
    bool assume_not0(const Val& v, const Type* t, bool yes, int depth = 0);
    int known(const Val& v, const Type* t) const;  // 0, 1, or -1 when it can be both
    void noted(u32 id) {
        if (Sym& s = syms[id]; !s.settled && (s.op != SOp::None || s.cmp != ExprKind{})) s.settled = true, settled.push_back(id);
    }
    void overflow(const Val& a, const Val& b, Rng r, const Type* t, const Expr* e, const char* what, bool certain);
    void truncation(const Val& v, const Type* from, const Type* to, const Expr* e);

    // ---- exec.cpp ----
    bool step(SrcLoc at);
    Val eval(const Expr* e);
    Val eval_call(const Expr* e, bool copy);
    Val eval_syscall(const Expr* e);
    Val syscall_result(const Expr* e, Vec<Val>& v);
    Val eval_cast(const Expr* e, bool copy);
    Val eval_assign(const Expr* e, bool copy);
    Val eval_incdec(const Expr* e);
    Val field_in(const Val& whole, const Expr* m, const Type* unit);
    void put_field(const Val& p, const Expr* m, const Val& v, const Expr* e);
    Val addr(const Expr* e);
    bool truth(const Expr* e);
    void perhaps_null(usize from, usize to);
    Val seen_at(const Expr* e);
    int known_yet(const Expr* e);
    bool branch(const Val& v, const Type* t, const Expr* site);
    bool use(Val& v, const Expr* e);
    void union_store(const Val& p, const Expr* e);
    void whole_read(const Val& p, const Expr* e);
    void misstep(const Val& p, const Expr* e);
    void init_list(const Val& base, const Type* ty, const Expr* list);
    Val call(const Func* f, Vec<Val>& args, const Expr* e);
    Val set_up(const Func* f, Vec<Val>& args, const Expr* e);
    Val enter(const Func* f, Vec<Val>& args, const Expr* e);
    bool only_itself(const Func* f);
    void endless_calls(const Func* f, const Vec<Val>& args, const Vec<usize>& same, const Expr* e);
    Val unknown_call(const Func* f, Vec<Val>& args, const Expr* e);
    void took_flag();
    Val call_pointed(const Val& f, Vec<Val>& args, const Expr* e);
    Val class_number();
    bool other_class(const Func* f, const Expr* e);
    Flow exec(const Stmt* s);
    void jumped_over(const Stmt* s);
    Flow exec_block(const Stmt* s);
    Flow exec_loop(const Stmt* s);
    bool untouched(const Expr* e, const Stmt* s, long then);
    bool fixed(const Expr* e, const Stmt* s, long then);
    bool last_turn(const Stmt* s, i128 pace, long began);
    Flow exec_switch(const Stmt* s);
    bool returns(const Stmt* s);
    Flow exec_try(const Stmt* s);
    static bool contains(const Stmt* s, const Stmt* target);
    static const Stmt* find_label(const Stmt* s, i64 label);
    void end_scope(usize mark, SrcLoc at);
    void unwind(const Expr* cleanup);
    void widen(const Stmt* s);
    void blur_written(const Expr* e);
    void blur_written(const Stmt* s);
    u64 state_hash();
    bool set_flag(const Var* v, i64 value);

    // ---- library.cpp ----
    void sink_add(const Val& len, const String* text, Src from, bool words = false);
    Val sink_close(const Expr* e, const char* what);
    void known_start(const Val& d, const String& start, i64 room);
    void known_length(const Val& d, u32 w, const Val& n);
    void printed(const Val& d, i64 n, u32 w, Src from, bool words);
    Known native(const Func* f);
    Answer* asked_before(const Func* f, const Vec<Val>& args);
    void answered(const Func* f, const Vec<Val>& args, const Val& v);
    bool still(const Answer& a) const;  // whether all that it was about is still the same
    u32 led_to(const Val& p) const;
    Val same_answer(const Func* f, const Vec<Val>& args, Val v, SrcLoc at);
    Val formatted(const Val& fmt, const Val& va, u32 w, const Expr* e, const Val* dest, const Val* room, const char* what, const Val* to = nullptr);
    void room(const Val& dest, const Val& chars, u32 w, const Expr* e, const char* what);
    Val scanned(const Val& fmt, const Val& va, u32 w, Src from, const Expr* e, const char* what, const Val* all = nullptr);
    bool not_passed(const Val& p, i64 n, const Expr* e, const char* what);
    Val vararg(const Val& va, usize i, const Type* t, const Expr* e, const char* what);
    Val move_bytes(const Val& d, const Val& s, const Val& n, const Expr* e, const char* what, bool overlap_ok);
    Val move_any(const Val& d, const Val& s, const Val& n, const Expr* e, const char* what, bool overlap_ok);
    Val fill_bytes(const Val& d, const Val& c, const Val& n, u32 w, const Expr* e, const char* what);
    Val fill_any(const Val& d, const Val& c, const Val& n, u32 w, const Expr* e, const char* what);
    Val copy_string(const Val& d, const Val& s, const Val* most, u32 w, const Expr* e, const char* what, bool append);
    void big_size(const Val& n, const Expr* e, const char* what, bool copies);

    // ---- windows.cpp ----
    static NativeTable windows_natives(), record_natives();
    static StringView usual_name(StringView name);  // of what is called _strdup or lstrcpyA on Windows
    void asks_handle(const Val& v, const Val& c, const Expr* e);
    void password(const Val& p, u32 w, const Expr* e, const char* what);
    void left_behind(u32 id, int cwe, SrcLoc at, const char* how);
    void max_path(const Val& p, u32 w, const Expr* e, const char* what, i64 most = 260);
    void filter(const Val& base, const Val& p, u32 w, const Expr* e, const char* what);

    // ---- streams.cpp ----
    u32 new_res(Resource::Kind kind, const char* how, const Expr* e);
    Resource* res_of(const Val& v);
    Src read_from(const Val& v, Src unseen);
    bool known_from(const Val& p, u32 w);
    u32 lock_at(const Val& p, const Expr* e);
    void after_close(const Func* f, const Vec<Val>& args, const Expr* e);
    void no_stream(const Func* f, const Vec<Val>& args, const Expr* e);
    void path(const Val& p, u32 w, const Expr* e, const char* what, bool opens = false);
    void looks(const Val& p, const Expr* e, const char* what);
    void invented(const Val& p, const Expr* e, const char* what);
    void whole_random(const Val& v, const char* what);
    void shown(const Val& p, Src from, const Expr* e, const char* what, const Val* to = nullptr);
    void sent(const Val& sock, const Val& p, const Expr* e, const char* what);
    void fails(SrcLoc at, const Val& result, String text);
    void new_error(const Var* v);
    void sets_environment(const Val& name, const Val& value, u32 w, const Expr* e);
    void handler(const Val& sig, const Val& h, const Expr* e);
    void handlers_of(const Func* f);
    void handler_calls(const Expr* e);
    void handler_uses(const Val& p, const Val& n);
    void look_at_handlers();
    void written_under_handler(const Val& p, i64 size, const Expr* e);
    const Func* func_of(const Val& p);
    // The global variables that code changes by name, and those whose address goes somewhere
    struct Changed { UnorderedSet<const Var*> named, lent; bool unknown = false; };
    bool changes(const Var* global);
    bool others_see(const Var* v) const;
    bool others_change(const Var* v);
    const Changed& changed_from(const Func* f);
    Changed changing;
    UnorderedMap<const Func*, Changed> changing_from;
    bool looked_for_changes = false;
    bool sticks_out(const Val& p, const Type* unit);
    void command(const Val& p, u32 w, const Expr* e, const char* what);
    void waits(const Val& n, const Expr* e, const char* what);
    Val outside_text(const Expr* e, bool may_be_null, Src from);
    void touch(const Val& p, u32 size, Acc how, const Expr* e);
    bool lib_own(const Val& p) const;
    bool meeting(const Val& p) const;
    void hands_on(const Val& p);  // a mutex is unlocked, or something atomic written
    void forget_ended();
    void takes_over(const Val& p);
    void others_work(const Val& what);
    void waits_for_others(const Val& what, const Expr* e);
    void wake_up();
    Native stream_native(const Func* f, StringView name) const;
    static NativeTables stream_tables();
};

// The lines in skipped were left out by the preprocessor. whole: prog is all of the program, not only one file of it
using Lines = Vec<Pair<u32, u32>>;
void shape(const Program& prog, const Lines& skipped, bool whole, const Facts& facts, Vec<Finding>& found);

// Looks for bugs in prog. aside: with a copy of this process, while this one goes on
class Search {
   public:
    Search(const Program& prog, const Lines& skipped, bool whole, bool aside);
    void finish();  // reports what was found

   private:
    Vec<Finding> found_;
    Copy copy_;
};

}
