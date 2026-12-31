// What the checker (see exec.h) knows about a program at one point of one path: values, the symbols that stand for
// what cannot be known while compiling, and memory.

#pragma once
#include "front/ast.h"

namespace Ftl::Check {

__extension__ using i128 = __int128;

struct Rng {
    i128 lo, hi;
    bool one() const { return lo == hi; }
    bool has(i128 v) const { return lo <= v && v <= hi; }
};
// Whether something else can change it at any time. In C the type says so, in C++ the variable
inline bool is_volatile(const Var* v) { return v->cv & Var::obj_vol || (v->ty && v->ty->vol); }
inline bool is_volatile(const Expr* e) {
    if (e->ty && e->ty->vol) return true;
    if (e->kind == ExprKind::Var) return is_volatile(e->var);
    if (e->kind == ExprKind::Deref) return points_to_vol(e->a) || obj_vol(e);
    return e->kind == ExprKind::Member && obj_vol(e);
}
inline Rng join(Rng a, Rng b) { return {min(a.lo, b.lo), max(a.hi, b.hi)}; }
inline Rng meet(Rng a, Rng b) { return {max(a.lo, b.lo), min(a.hi, b.hi)}; }
inline bool fits(Rng a, Rng b) { return a.lo >= b.lo && a.hi <= b.hi; }

// Which ends of a range can really occur. The one that something unknown has set cannot: what is below a limit from
// elsewhere is not as large as its type allows
struct Ends {
    bool lo = false, hi = false;
    Ends() = default;
    Ends(bool both) : lo(both), hi(both) {}
    Ends(bool l, bool h) : lo(l), hi(h) {}
    explicit operator bool() const { return lo && hi; }
    Ends operator&(Ends o) const { return {lo && o.lo, hi && o.hi}; }
    Ends turned() const { return {hi, lo}; }
};

inline u32 bits_of(const Type* t) { return t->kind == TypeKind::Bool ? 1 : t->bitw ? t->bitw : t->size * 8; }
inline bool is_uns(const Type* t) { return t->is_unsigned(); }
inline Rng type_range(const Type* t) {
    if (t->kind == TypeKind::Bool) return {0, 1};
    u32 n = min<u32>(max<u32>(bits_of(t), 1), 64);
    if (is_uns(t)) return {0, (i128{1} << n) - 1};
    return {-(i128{1} << (n - 1)), (i128{1} << (n - 1)) - 1};
}

// What had a say in a value
using Src = u32;
enum From : Src {
    FromInput = 1,   // read from outside: a file, the network, the keyboard, the environment
    FromRand = 2,    // a random number
    FromSystem = 4,  // what the system answered, such as the number of a new file descriptor
    FromArgs = 8,    // the arguments that the program was started with
    FromEnv = 16,    // an environment variable
    FromFile = 32,   // a file that the program opened by its name
    FromHost = 64,   // the name or the address of the other end of a connection
    FromNet = 128,   // the address of a computer, written in the program
    FromWire = 256,  // the other end of a connection sent it
    FromDns = 512,   // the name that belongs to an address, as whoever owns the address says
    FromCipher = 1024,  // it was decrypted
    FromCode = 2048,    // it was decrypted or decoded, and what that was made from is written in the program
    FromStamp = 4096,   // the time when a file was made or changed
    FromScreen = 8192,  // what is on the screen
    FromSecret = 16384, // a password
    FromCut = 32768,    // only the beginning of a longer text
    FromShown = 65536,  // was printed already
    FromKernel = 131072, // it is from the kernel, or from the program itself: what makes no sense there does not come
    FromSome = 262144,   // from a file that nobody has seen being opened, or where that was done with a name that nobody knows
};
// What goes with a text from outside wherever it is copied to
constexpr Src of_text = FromEnv | FromFile | FromHost | FromWire | FromDns | FromCipher | FromCode | FromSecret | FromCut | FromShown | FromKernel | FromSome;
constexpr Src of_kernel = FromSystem | FromKernel;
// Whether nobody but the one who starts the program had a say in it, and whether somebody on another computer had
inline bool by_user(Src f) { return f & (FromArgs | FromEnv) && !(f & ~Src(FromInput | FromArgs | FromEnv | FromSystem)); }
inline bool by_others(Src f) { return f & (FromWire | FromHost | FromDns); }

enum class VK : u8 { Unk, Undef, Int, Flt, Ptr };

// Int: mul * sym + i, or just i when sym is 0, always in the range of its type. Ptr: byte mul * sym + i of object obj.
// Unk, when it is a pointer: i bytes from where res leads, or nul when there is no res. mul: how many is not known
struct Val {
    VK k = VK::Unk;
    u8 neg = 0;         // an unsigned value that a negative one turned into: 1 of the same size, 2 of a smaller one
    bool mixed : 1 = false;   // part of a hash or a random number generator: wraps around on purpose
    bool given : 1 = false;   // an address that was read from outside
    bool wraps : 1 = false;   // when the input is large, this wrapped around and is too small
    bool member : 1 = false;  // Ptr: blo to bhi is a single member of a struct
    bool off : 1 = false;     // Int: so far from a null pointer
    // Ptr: when the program asks whether it is null, that need not mean that it can be: the variable was null before, or the
    // function that handed it back also returns null
    bool moot : 1 = false;
    Src from = 0;
    u32 sym = 0;
    u32 obj = 0;
    u32 blo = 0, bhi = 0;  // Ptr: the array inside of obj that it points into
    u32 nul = 0;        // Ptr: the symbol that is 0 when the pointer is null
    u32 res = 0;        // Int: the resource that this number stands for. Unk: the nul of the pointer that this one was made from
    u32 why = 0;        // Undef: the entry of undefs that says where it was read. Unk: the nul of the pointer that was there before, see Exec::forget
    u32 def = 0;        // where the user's code stored this value, see Def
    u32 origin = 0;     // when it was made, in the time of Exec::epoch, or 0 for what is always so
    u32 tied = 0;       // the last guess that was open when it was stored, see Guess
    i64 i = 0, mul = 0;
    f64 f = 0;

    bool cint() const { return k == VK::Int && !sym; }
    bool cflt() const { return k == VK::Flt && !sym; }
    bool cptr() const { return k == VK::Ptr && !sym; }
    bool zero() const { return cint() && i == 0; }
    static Val num(i64 v) {
        Val r;
        r.k = VK::Int, r.i = v;
        return r;
    }
    static Val of_sym(u32 id) {
        Val r = num(0);
        r.sym = id, r.mul = 1;
        return r;
    }
    static Val flt(f64 v) {
        Val r;
        r.k = VK::Flt, r.f = v;
        return r;
    }
    static Val ptr(u32 obj, i64 at = 0) {
        Val r;
        r.k = VK::Ptr, r.obj = obj, r.i = at;
        return r;
    }
    static Val unk(Src from = 0) {
        Val r;
        r.from = from;
        return r;
    }
    static Val undef(u32 why = 0) {
        Val r;
        r.k = VK::Undef, r.why = why;
        return r;
    }
};

// The first of two times, where 0 is none
inline u32 older(u32 a, u32 b) { return !a ? b : !b ? a : min(a, b); }

// How a symbol was made. x and y are what it was made of
enum class SOp : u8 {
    None, Convert, Add, Mul, Div, Rem, And, Or, Xor, Shl, Shr, Not, Abs,
    Cmp,            // x cmp y
    Length,         // of the string at x
    Byte,           // what getc gives
    Same,           // 0 when two texts are the same: then the lesson with the number in shift can be learnt, see Exec::learn
    Class,          // whether the character x is a letter, a digit or the like: the bits of __ftl_ctype in y, or 0
    At,             // the place y bytes after the unknown pointer x: never null, see Exec::root_of
    Lookup,         // the element of a constant table at x
    OneOf,          // whether the character x is one of those in the constant text y
    ToFloat, ToInt, FNeg, FAdd, FSub, FMul, FDiv, FSqrt, FAbs, FBits, FAbsBits, FromBits, FRound,
};

// What is known about the single bits of a number
struct Bits {
    u64 known = 0, ones = 0;
    u64 zeros() const { return known & ~ones; }
};

struct Sym {
    Rng r{0, 0};
    Bits bits;            // as far as they follow from what it was made of
    f64 flo = 0, fhi = 0;
    bool fp = false;
    Ends wide;            // which ends of the range can really occur
    bool not0 = false;
    bool isnull = false;  // says whether a pointer is null, see Val::nul
    bool asked = false;   // the program has looked whether it is null, and the checker did not follow both answers, see Val::moot
    SrcLoc doubted;       // it has asked that here, and went on in a way that says nothing about the answer
    const Var* of = nullptr;  // the global variable whose value this pointer was
    u32 in_text = 0;      // a character of a text, or whether one was found: the entry of OneWay::chars that says where
    bool exact = false;   // Add: nothing wrapped around. Convert: it is x + shift
    i128 shift = 0;
    u32 origin = 0, tied = 0;  // of the decision that the pointer is null, see Val
    u32 forks = 0;             // and how many decisions there were until then
    u32 bound = 0;        // the guess that had a say in the range, see Val::tied
    u32 ruled = 0;        // and the one that ruled out single numbers in it
    u32 relates = 0;      // the last entry of relations that it is a part of
    SrcLoc used;          // where that pointer was used, although nothing had checked it
    u32 used_in = 0;      // and the call of a function in which that was
    const Expr* used_by = nullptr;  // p in p->x, when the user wrote that
    u32 revive = 0;       // the object that still exists when this pointer is null: what realloc was given
    u32 count = 0;        // this pointer is an argument of main, the one with the number nth: null when there are only so many
    i64 nth = 0;
    bool escapes = true;  // whether that is somewhere else, too
    u32 revive_res = 0;   // and what fdopen was given
    bool nomem = false;   // it is null when there is no memory left, and then errno says so
    u32 revive_syms[2] = {};  // the same when nobody has seen where that comes from: its Val::nul and Val::res
    u32 behind = 0;       // the object that this pointer leads to, see Exec::behind
    u32 before = 0;       // the pointer that was at the same place before somebody may have changed it
    u32 was = 0;          // what was at the same place before that, see OneWay::olds
    u32 same = 0;         // the one before it at the same place in made_of, see Exec::again
    bool settled = false; // something was found out about it after it was made of others
    // Where the memory was given back that this pointer leads to, if nobody has seen it being allocated. An Obj knows by itself
    struct Gone {
        SrcLoc at;
        long since = 0;
        u32 origin = 0, tied = 0;
        bool reported = false;
    } gone;
    u32 heard = 0;        // the answer of a function that is not known, and that got a null pointer: the guess that it is null
    Src from = 0;
    SOp op = SOp::None;
    ExprKind cmp{};
    const Type *ty = nullptr, *xty = nullptr;
    Val x, y;
    i64 except[2] = {};
    u8 n_except = 0;
    SrcLoc loc;
};

// A sum of symbols
struct Sum {
    struct Part {
        u32 sym;
        i128 mul;
    };
    static constexpr u32 most = 12;
    i128 c = 0;
    Part parts[most];
    u32 n = 0;
    bool full = false;  // there are more than that, and nothing is known about the rest
    void add(u32 sym, i128 mul) {
        for (u32 k = 0; k < n; ++k)
            if (parts[k].sym == sym) {
                if (!(parts[k].mul += mul)) parts[k] = parts[--n];
                return;
            }
        if (!mul) return;
        if (n == most) return void(full = true);
        parts[n++] = {sym, mul};
    }
    const Part* begin() const { return parts; }
    const Part* end() const { return parts + n; }
};

// Such a sum that is not negative
struct Relation {
    static constexpr u32 most = 4;
    u32 sym[most] = {}, next[most] = {};  // next: the one before it with the same symbol
    i64 mul[most] = {};
    i128 c = 0;
    u32 n = 0, tied = 0;                  // tied: the guess that had a say in it
    Ends real = true;                     // whether it was made of something that can really be so
};

enum class OK : u8 { Local, Global, Heap, Stack, Text, Stream, Other };
enum class How : u8 { None, Malloc, New, NewArray, Alloca, Open };

enum BS : u8 {
    BUndef,  // never written
    BKnown,
    BUnk,
    BInput,  // read from outside: can be anything
    BInputZ, // the same, and somewhere in this run of bytes there is a zero
    BSide,   // a value of its own: the entry of side that the bytes hold the number of
    BSideOn, // the rest of such a value
};

struct Side {
    Val v;
    u8 n = 0;
};

// Bytes of an object that hold a value with a def
struct Held {
    i64 at;
    u32 n, def;
};

// What there is to an object, except for its bytes
struct ObjHead {
    OK kind = OK::Other;
    How how = How::None;
    bool scalar = false;   // one value, in v
    bool freed = false, ended = false;
    bool opaque = false;   // nothing is known about what it holds
    bool ro = false;
    bool named = false;    // declared by the user, not a temporary
    bool shared = false;   // somebody that the checker does not follow may give it back
    bool loose = false;    // and somebody may change what it holds, see Exec::wild
    bool copied = false;   // what it holds went there, too
    bool stored = false;   // more than a variable of the function at work has a pointer to it
    bool lost = false;     // no pointer to it is left, and that was told already
    bool unseen = false;   // an unknown pointer leads to it, see Exec::behind
    bool mixed = false;    // and not everything there was used as a part of `as`
    const Type* as = nullptr;  // the struct that it is, as far as its use shows
    bool met = false;      // a global variable, and something in it that is not known has a symbol now, see Exec::named
    u8 listed = 0;
    u32 self = 0;          // its number
    u32 count = 0;         // of argv: the symbol that says how many there are
    bool pointed = false;  // something still refers to it when its variable is gone
    bool reported = false;
    bool lib_state = false;  // belongs to the library: what was printed so far, for example
    bool endless = false;    // a text from outside that can have any length
    bool texts = false;      // holds pointers to such texts, like the argv of main
    bool text_stream = false;  // a stream that reads a string of the program: where that is from is in fill_from
    u8 fill = BUndef;      // of the bytes past b
    bool beyond = false;   // something was written past most_bytes, where nobody remembers it
    Src fill_from = 0;
    i64 size = 0;          // -1: unknown, or in vsize
    Val vsize;
    const Type* ty = nullptr;
    const Var* var = nullptr;
    SrcLoc made, gone;
    SrcLoc got;            // the call of the function that made it and returned it
    u32 frame = 0;
    u32 ver = 0;           // counts its changes
    u32 origin = 0, tied = 0;            // when it was made, and the first guess that had a say in what it holds
    u32 partly = 0;                      // and the one that decided how much of it was written
    u32 offered = 0;                     // and that somebody who could keep a pointer to it did not
    u32 blank = 0;                       // when something was made that was never written, and that went here
    u32 sized = 0;                       // the guess that had a say in its size
    u32 nulls = 0;                       // since when the oldest null pointer is null that went here
    u32 gone_origin = 0, gone_tied = 0;  // the same of its end
    long began = 0, since = 0;  // the steps when it was made, and when it became what it is now
    u32 res = 0;
    u32 nul = 0;           // the symbol that is 0 when opening it failed
    const char* made_up = nullptr;  // the function that invented this name of a temporary file
    SrcLoc made_up_at;
    u8 whole = 0;          // the size of the number at whole_at, which was stored through a member of a union
    i64 whole_at = 0;
    SrcLoc torn;           // where a part of it was replaced through another member
    bool width_set = false;  // a stream that reads no more than its width next time
    bool locked = false;     // this memory never goes to the swap file
    SrcLoc secret_at;        // where a password that it holds was used
    Val v;
    Val old;               // the number that was in v before somebody may have changed it
    u64 key = 0;           // of its contents, when they had this ver
    u32 key_ver = 0;
};

struct Obj : ObjHead {
    Vec<u8> b, s;
    Vec<u8> was;  // the states before somebody may have changed what it holds. What it held is still in b then
    Vec<Side> side;
    Vec<Held> held;

    // The next object is made in the same place
    void reset() {
        static const ObjHead blank;
        static_cast<ObjHead&>(*this) = blank;
        b.clear(), s.clear(), was.clear(), side.clear(), held.clear();
    }
};

constexpr i64 most_bytes = 1 << 20;  // of an object that are followed one by one
constexpr i64 most_memory = i64{1} << 47;  // that one program can have

inline i64 wrap_to(i64 v, const Type* t) {
    if (t->kind == TypeKind::Bool) return v != 0;
    u32 n = bits_of(t);
    if (n >= 64 || !n) return v;
    u64 u = u64(v) << (64 - n);
    return is_uns(t) ? i64(u >> (64 - n)) : i64(u) >> (64 - n);
}
inline i128 math(i64 v, const Type* t) { return is_uns(t) && t->size == 8 ? i128(u64(v)) : i128(v); }
inline i128 floor_div(i128 a, i128 b) {
    if (b > 0 && !(b & (b - 1))) return a >> (u64(b) ? std::countr_zero(u64(b)) : 64 + std::countr_zero(u64(b >> 64)));  // most are 1 or 2 to the power of 32
    i128 q = a / b;
    return q * b != a && (a < 0) != (b < 0) ? q - 1 : q;
}
inline i128 ceil_div(i128 a, i128 b) { return -floor_div(-a, b); }

inline String num_text(i128 v) {
    if (v == 0) return "0";
    bool neg = v < 0;
    u128 u = neg ? u128(-(v + 1)) + 1 : u128(v);
    char buf[48];
    int n = 48;
    for (; u; u /= 10) buf[--n] = char('0' + int(u % 10));
    if (neg) buf[--n] = '-';
    return String(buf + n, 48 - n);
}

}
