// What -fchecked finds in the words of the program, while they are still words: once the parser has made a tree of them,
// it no longer shows which function was called, what sizeof was asked about, or where a line begins. Everything else is
// found in check/, after the parser is done.

#include "front/parser_impl.h"

namespace Ftl {

namespace {

// How a function of the C library says that it failed
enum class Fails : u8 {
    Null,     // with a null pointer
    Eof,      // with EOF
    Negative, // with a negative number
    Scan,     // with EOF when there was nothing to read, and with a smaller number when what was there did not fit
    Count,    // by doing less than it was asked for
    Nonzero,  // with -1, and with 0 that it did not
    Zero,     // with FALSE
    Status,   // with the number of the error, and with 0 that there was none
};
struct Failing {
    StringView name;
    Fails how;
    bool prints = false;  // can write to stderr, and nobody can be told when that fails
    bool rights = false;  // gives up rights: when that fails, the program goes on with more than it should have
};
constexpr Failing failing[] = {
    {"fgets", Fails::Null},        {"fgetws", Fails::Null},       {"fopen", Fails::Null},        {"freopen", Fails::Null},
    {"fprintf", Fails::Negative, true}, {"fwprintf", Fails::Negative, true}, {"vfprintf", Fails::Negative, true},
    {"snprintf", Fails::Negative}, {"vsnprintf", Fails::Negative}, {"swprintf", Fails::Negative},
    {"fputc", Fails::Eof, true},   {"putc", Fails::Eof, true},    {"putchar", Fails::Eof},       {"fputs", Fails::Eof, true},
    {"puts", Fails::Eof},          {"fputwc", Fails::Eof, true},  {"putwc", Fails::Eof, true},   {"putwchar", Fails::Eof},
    {"fputws", Fails::Eof, true},
    {"scanf", Fails::Scan},        {"fscanf", Fails::Scan},       {"sscanf", Fails::Scan},       {"wscanf", Fails::Scan},
    {"fwscanf", Fails::Scan},      {"swscanf", Fails::Scan},
    {"fread", Fails::Count},       {"fwrite", Fails::Count},
    {"remove", Fails::Nonzero},    {"rename", Fails::Nonzero},    {"chdir", Fails::Nonzero},     {"ftruncate", Fails::Nonzero},
    {"setuid", Fails::Nonzero, false, true}, {"setgid", Fails::Nonzero, false, true}, {"seteuid", Fails::Nonzero, false, true}, {"setegid", Fails::Nonzero, false, true},
    // Windows
    {"ImpersonateSelf", Fails::Zero, false, true}, {"ImpersonateLoggedOnUser", Fails::Zero, false, true}, {"ImpersonateNamedPipeClient", Fails::Zero, false, true},
    {"ImpersonateAnonymousToken", Fails::Zero, false, true}, {"SetThreadToken", Fails::Zero, false, true}, {"AdjustTokenPrivileges", Fails::Zero, false, true},
    {"RevertToSelf", Fails::Zero}, {"RpcImpersonateClient", Fails::Status, false, true}, {"RpcRevertToSelf", Fails::Status},
    {"CoImpersonateClient", Fails::Status, false, true},
};

const char* says(Fails how) {
    switch (how) {
        case Fails::Null: return "it returns a null pointer when it fails";
        case Fails::Eof: return "it returns EOF when it fails";
        case Fails::Negative: return "it returns a negative number when it fails";
        case Fails::Scan: return "it returns how many values it read, or EOF";
        case Fails::Count: return "it returns how many it managed, which can be less than it was asked for";
        case Fails::Nonzero: return "it returns 0 when it worked, and -1 when it failed";
        case Fails::Zero: return "it returns FALSE when it fails";
        case Fails::Status: return "it returns 0 when it worked, and else the number of the error";
    }
    return "";
}

const Expr* bare(const Expr* e) {
    while (e->kind == ExprKind::Cast || e->kind == ExprKind::Comma) e = e->kind == ExprKind::Comma ? e->b : e->a;
    return e;
}

bool contains_word(StringView text, InitList<StringView> words) {
    for (StringView w : words)
        for (usize k = 0; k + w.size() <= text.size(); ++k) {
            usize n = 0;
            while (n < w.size() && (text[k + n] | (text[k + n] >= 'A' && text[k + n] <= 'Z' ? 0x20 : 0)) == w[n]) ++n;
            if (n == w.size()) return true;
        }
    return false;
}

}

// Not for the library, not for text that a macro made, and only once for a template
bool Parser::checked_here() const { return Ftl::checked && !in_runtime() && soft_depth == 0 && !in_template_code() && !diag_quiet(); }

void Parser::checked_report(int cwe, usize from, usize to, const String& text) {
    if (from >= toks_.size() || !toks_[from].line || diag_line_in_header(toks_[from].line)) return;
    if (to > from)
        if (u32 n = diag_span_len(toks_[from].loc(), toks_[to - 1].loc())) diag_span(toks_[from].loc(), n);
    warning(Warn::CheckedStyle, toks_[from].loc(), "{} [CWE-{}]", text, cwe);
}

// Is there a call at token k of a function that says in its result whether it failed? *end is where the call ends
static const Failing* failing_call(const Vec<Token>& toks, usize k, usize to, usize* end) {
    static const UnorderedMap<u32, const Failing*> by_name = [] {
        UnorderedMap<u32, const Failing*> m;
        for (const Failing& f : failing) m.emplace(interner().intern(f.name), &f);
        return m;
    }();
    if (k < to && toks[k].kind == Tok::Ident && toks[k].sym == S_std && toks[k + 1].kind == Tok::ColonColon) ++k;
    if (k < to && toks[k].kind == Tok::ColonColon) ++k;
    if (k + 2 >= to || toks[k].kind != Tok::Ident || toks[k + 1].kind != Tok::LParen) return nullptr;
    auto f = by_name.find(toks[k].sym);
    if (f == by_name.end()) return nullptr;
    *end = bracket_close(toks.data(), toks.size(), k + 1) + 1;
    return f->second;
}

// The program has a function of its own with that name. Those of Windows are only declared
static bool own_function(const Entry* e, const Failing* what) {
    if (!e) return false;
    if (e->kind != EntryKind::Func) return true;
    const Func* f = static_cast<const Func*>(e->p);
    return what->how == Fails::Zero || what->how == Fails::Status ? f->body != nullptr : !(f->runtime || f->c_runtime);
}

// strncpy(p, s, sizeof p), where p is a pointer
void Parser::checked_length(usize from, usize to) {
    static const u32 names[] = {interner().intern("memset"), interner().intern("memcpy"), interner().intern("memmove"), interner().intern("memcmp"), interner().intern("strncpy"),
                                interner().intern("strncat"), interner().intern("strncmp"), interner().intern("snprintf"), interner().intern("fgets"), interner().intern("bzero")};
    for (usize k = from; k + 3 < to; ++k) {
        if (toks_[k].kind != Tok::Ident || toks_[k + 1].kind != Tok::LParen || std::find(std::begin(names), std::end(names), toks_[k].sym) == std::end(names)) continue;
        usize close = closer(k + 1);
        if (toks_[k + 2].kind != Tok::Ident || toks_[k + 3].kind != Tok::Comma || close >= to) continue;
        const Entry* e = lookup(toks_[k + 2].sym);
        if (!e || e->kind != EntryKind::Var || !static_cast<const Var*>(e->p)->ty->is_ptr() || static_cast<const Var*>(e->p)->ty->base->size == target_ptr_size) continue;
        for (usize s = k + 4; s < close; ++s) {
            if (toks_[s].kind != Tok::KwSizeof) continue;
            bool paren = toks_[s + 1].kind == Tok::LParen;
            usize a = s + 1 + paren;
            if (toks_[a].kind != Tok::Ident || toks_[a].sym != toks_[k + 2].sym || (paren ? toks_[a + 1].kind != Tok::RParen : toks_[a + 1].kind != Tok::Comma && a + 1 != close)) continue;
            String name(interner().name(toks_[a].sym));
            checked_report(467, s, a + 1 + paren, "this is the size of the pointer '" + name + "', not of what it points to");
        }
    }
}

// fgets(line, 100, stdin);
void Parser::checked_discard(usize from, usize to) {
    if (checked_here()) checked_length(from, to);
    usize end = 0;
    const Failing* f = failing_call(toks_, from, to, &end);
    if (!f || end != to || !checked_here()) return;
    usize name = from;
    while (toks_[name + 1].kind != Tok::LParen) ++name;
    if (own_function(lookup(toks_[name].sym), f)) return;
    if (f->prints)
        for (usize k = name + 2; k < end - 1; ++k)
            if (toks_[k].kind == Tok::Ident && interner().name(toks_[k].sym) == "stderr") return;
    checked_report(f->rights ? 273 : 252, from, to, String("the result of '") + String(f->name) + "' is ignored: " + says(f->how) + (f->rights ? ", and then the program goes on with rights that it should not have" : ""));
}

// if (fputs(s, f) == 0), if (helper == NULL), p + n * sizeof *p
void Parser::checked_binary(ExprKind op, const Expr* l, const Expr* r, usize l0, usize op_at) {
    if (!checked_here() || op_at <= l0) return;
    bool compares = op >= ExprKind::Eq && op <= ExprKind::Ge;
    if (compares) {
        // the address of a function against null
        for (int side = 0; side < 2 && (op == ExprKind::Eq || op == ExprKind::Ne); ++side) {
            usize a = side ? op_at + 1 : l0, b = side ? pos_ : op_at;
            const Expr* other = bare(side ? l : r);
            if (b != a + 1 || other->kind != ExprKind::Int || other->ival != 0) continue;
            checked_function_truth(a, op == ExprKind::Eq);
        }
        const Expr* c = bare(r);
        i64 v = c->ival;
        if (c->kind != ExprKind::Int) return;
        usize a = l0, end = 0;
        while (toks_[a].kind == Tok::LParen && closer(a) + 1 < op_at) a = closer(a) + 1;  // (int)fputc(..)
        const Failing* f = failing_call(toks_, a, op_at, &end);
        if (!f || end != op_at) return;
        usize name = a;
        while (toks_[name + 1].kind != Tok::LParen) ++name;
        if (own_function(lookup(toks_[name].sym), f)) return;
        bool equal = op == ExprKind::Eq || op == ExprKind::Ne;
        const char* wrong = nullptr;
        switch (f->how) {
            case Fails::Null:
                if (!equal) wrong = "a pointer is never less than null";
                break;
            case Fails::Eof:
            case Fails::Negative:
                if (equal && v == 0) wrong = "0 does not mean that it failed";
                break;
            case Fails::Scan:
                if (equal && v == 0) wrong = "at the end of the input it is EOF, not 0";
                break;
            case Fails::Count:
                if (!equal && v == 0 && (op == ExprKind::Lt || op == ExprKind::Ge)) wrong = "it has no sign, so it is never less than 0";
                if (op == ExprKind::Eq && v == 0) {
                    // the third argument: when it is 1, all is as good as any
                    usize at = name + 2;
                    int commas = 0;
                    for (; at < end - 1 && commas < 2; at = top_next(at)) commas += toks_[at].kind == Tok::Comma;
                    if (!(toks_[at].kind == Tok::IntLit && toks_[at].ival == 1 && toks_[at + 1].kind == Tok::Comma)) wrong = "less than all of it went wrong, too";
                }
                break;
            case Fails::Nonzero:
            case Fails::Zero:
            case Fails::Status: break;
        }
        if (wrong)
            checked_report(253, l0, pos_, String("this does not see that '") + String(f->name) + "' failed: " + wrong + ". " + String(says(f->how)).replace(0, 2, "It"));
        return;
    }
    // s != 0 & n > 2
    auto yes_or_no = [](const Expr* e) { return (e->kind >= ExprKind::Eq && e->kind <= ExprKind::Ge) || e->kind == ExprKind::LogNot; };
    if ((op == ExprKind::BitAnd || op == ExprKind::BitOr) && yes_or_no(bare(l)) && yes_or_no(bare(r)) && lint_macro_free(l0, pos_)
        && !(toks_[l0].kind == Tok::LParen && closer(l0) + 1 == op_at) && !(toks_[op_at + 1].kind == Tok::LParen && closer(op_at + 1) + 1 == pos_)) {
        const char *one = op == ExprKind::BitAnd ? "&" : "|", *two = op == ExprKind::BitAnd ? "&&" : "||";
        return checked_report(480, op_at, op_at + 1, String("'") + one + "' between two conditions: '" + two + "' does not look at the second one when the first one decides. Put them in parentheses if '"
                                                         + one + "' is meant");
    }
    if (op != ExprKind::Add && op != ExprKind::Sub) return;
    // the compiler multiplies by the size of what a pointer points to, so the program must not
    for (int side = 0; side < 2; ++side) {
        const Expr* p = side ? r : l;
        if (!p->ty->is_ptr() || p->ty->base->size <= 1 || (side ? l : r)->ty->is_ptr()) continue;
        usize a = side ? l0 : op_at + 1, b = side ? op_at : pos_;
        usize size_of = 0;
        bool divides = false;
        for (usize k = a; k < b; ++k) {
            if (toks_[k].kind == Tok::KwSizeof && !size_of) size_of = k;
            divides |= toks_[k].kind == Tok::Slash || toks_[k].kind == Tok::Percent;
        }
        if (!size_of || divides || !lint_macro_free(a, b)) continue;
        checked_report(468, l0, pos_, "the number is multiplied by the size of '" + Types::display(p->ty->base) + "' twice: the compiler does that itself when it adds to a '"
                                          + Types::display(p->ty) + "'");
    }
}

// The name of a function without a call, where a condition is expected
void Parser::checked_function_truth(usize at, bool wants_null) {
    if (toks_[at].kind != Tok::Ident || macro_start_at(toks_[at].loc())) return;
    const Entry* e = lookup(toks_[at].sym);
    if (!e || e->kind != EntryKind::Func) return;
    const Func* f = static_cast<const Func*>(e->p);
    if (f->runtime || f->c_runtime || weak_in_unit(f)) return;
    checked_report(480, at, at + 1, "this is the address of the function '" + String(interner().name(toks_[at].sym)) + "', which is never null, so this is always "
                                        + (wants_null ? "false" : "true") + ": was it meant to be called?");
}

// words: if, while or for. The condition is [c0, c1), what depends on it [b0, b1)
void Parser::checked_condition(const Expr* c, usize word, usize c0, usize c1, usize b0, usize b1) {
    if (!checked_here() || c1 <= c0 || b1 <= b0) return;
    bool is_if = toks_[word].kind == Tok::KwIf;
    // ---- made of numbers and constants only ----
    bool numbers = is_if;
    for (usize k = c0; k < c1 && numbers; ++k) {
        Tok t = toks_[k].kind;
        if (t == Tok::Ident) numbers = lookup(toks_[k].sym) && lookup(toks_[k].sym)->kind == EntryKind::Var && toks_[k + 1].kind != Tok::LParen;
        else numbers = t == Tok::KwTrue || t == Tok::KwFalse || (!keyword_text(t) && t != Tok::StrLit);
    }
    if (numbers && lint_macro_free(word, c1)) {
        Expr* x = const_cast<Expr*>(c);
        bool yes = const_true(x);
        if (yes || const_false(x))
            checked_report(yes ? 571 : 570, c0, c1, yes ? "this condition is always true" : "this condition is always false: what depends on it never runs");
    }
    // ---- the result of a call as it is ----
    usize a = c0, end = 0;
    bool negated = false;
    while (toks_[a].kind == Tok::Bang) negated = !negated, ++a;
    if (a + 1 == c1) checked_function_truth(a, negated);
    if (const Failing* f = failing_call(toks_, a, c1, &end); f && !own_function(lookup(toks_[bracket_open(toks_.data(), end - 1, 0) - 1].sym), f)) {
        bool whole = end == c1;
        if (whole && (f->how == Fails::Eof || f->how == Fails::Negative || f->how == Fails::Scan))
            checked_report(253, c0, c1, String("this does not see that '") + String(f->name) + "' failed: " + String(says(f->how)));
        // succeeded, and then a message that it did not, or the end of the program
        Tok op = whole ? Tok::Bang : toks_[end].kind;
        const Expr* with = bare(c);
        bool number = !whole && with->kind >= ExprKind::Eq && with->kind <= ExprKind::Ge && bare(with->b)->kind == ExprKind::Int;
        i64 v = number ? bare(with->b)->ival : 0;
        bool good = false;
        if (whole) good = negated == (f->how != Fails::Zero);
        else if (number && !negated && f->how == Fails::Zero) good = v == 0 ? op == Tok::Gt || op == Tok::Ne : v == 1 && (op == Tok::EqEq || op == Tok::Ge);
        else if (number && !negated) good = v == 0 && op == Tok::EqEq;
        // setuid(0) == 0 is a way to make sure that the program can no longer do that
        if (f->how == Fails::Nonzero && f->rights && toks_[end - 2].kind == Tok::IntLit && toks_[end - 2].ival == 0 && toks_[end - 3].kind == Tok::LParen) good = false;
        if (is_if && good && (f->how == Fails::Nonzero || f->how == Fails::Zero || f->how == Fails::Status)) {
            bool says_so = checked_says_failure(b0, b1);
            if (says_so || (f->how != Fails::Nonzero && checked_gives_up(b0, b1)))
                checked_report(253, c0, c1, String("this is true when '") + String(f->name) + "' worked, but what depends on it "
                                                + (says_so ? "says that it failed: " : "ends the program as if it had failed: ") + says(f->how));
        }
    }
    checked_body(word, b0, b1);
}

bool Parser::checked_says_failure(usize from, usize to) const {
    for (usize k = from; k < to; ++k)
        if (toks_[k].kind == Tok::StrLit && usize(toks_[k].str) < lx_.strings.size()
            && contains_word(lx_.strings[toks_[k].str], {"fail", "error", "could not", "couldn't", "cannot", "can't", "unable"}))
            return true;
    return false;
}

// Is there nothing but exit(1)?
bool Parser::checked_gives_up(usize from, usize to) const {
    if (toks_[from].kind == Tok::LBrace) ++from, --to;
    if (from + 4 > to || toks_[from].kind != Tok::Ident || toks_[from + 1].kind != Tok::LParen) return false;
    StringView f = interner().name(toks_[from].sym);
    if (f == "abort") return toks_[from + 3].kind == Tok::Semi && from + 4 == to;
    return (f == "exit" || f == "_exit" || f == "ExitProcess") && from + 5 == to && toks_[from + 2].kind == Tok::IntLit && toks_[from + 2].ival != 0;
}

// Does the text look as if more depended on the word than really does?
void Parser::checked_body(usize word, usize b0, usize b1) {
    if (toks_[b0].kind == Tok::LBrace || b1 >= toks_.size() || !checked_here()) return;
    const Token &w = toks_[word], &first = toks_[b0], &last = toks_[b1 - 1], &next = toks_[b1];
    StringView what = keyword_text(w.kind) ? StringView(keyword_text(w.kind)) : StringView("if");
    if (!w.line || !first.line || !next.line || macro_start_at(w.loc()) || macro_start_at(next.loc())) return;
    if (first.kind == Tok::Semi) {
        if (b1 == b0 + 1 && next.kind == Tok::LBrace && first.line - toks_[b0 - 1].line == 0)
            checked_report(483, b0, b0 + 1, "the ';' ends this '" + String(what) + "': the block after it does not depend on the condition");
        return;
    }
    switch (next.kind) {
        case Tok::RBrace: case Tok::Eof: case Tok::KwElse: case Tok::KwCase: case Tok::KwDefault: case Tok::Semi: case Tok::Hash: case Tok::KwIf: return;
        default: break;
    }
    // if (x) return a; return b; in one line: nobody means both. case 1: if (x) f(); break; ends the line, too
    auto jumps = [](const Token& t) { return t.kind == Tok::KwReturn || t.kind == Tok::KwGoto || t.kind == Tok::KwBreak || t.kind == Tok::KwContinue; };
    bool same_line = first.line == w.line && next.line == last.line && !jumps(first) && !jumps(next);
    bool lined_up = false;
    if (first.line > w.line && next.line > last.line && next.col == first.col) {
        StringView a, b, c;
        if (!diag_source_line(w.line, &a) || !diag_source_line(first.line, &b) || !diag_source_line(next.line, &c)) return;
        auto indent = [](StringView s) { return s.substr(0, min(s.find_first_not_of(" \t"), s.size())); };
        lined_up = indent(b) == indent(c) && indent(b).size() + 1 == first.col && indent(a).size() < indent(b).size();
    }
    if (!same_line && !lined_up) return;
    checked_report(483, b1, b1 + 1, String("this looks as if it depended on the '") + String(what) + "' in line " + checked_line(w.line) + ", but only the statement before it does: braces are missing");
}

String Parser::checked_line(u32 line) {
    const char* file;
    u32 l = line;
    diag_line_file(line, &file, &l);
    return std::to_string(l);
}

// data = malloc(sizeof(data));   [l0, l1) is what gets the memory, [r0, r1) where it comes from
void Parser::checked_allocation(usize l0, usize l1, usize r0, usize r1) {
    if (!checked_here() || l1 <= l0) return;
    for (usize k = r0; k + 3 < r1; ++k) {
        if (toks_[k].kind != Tok::Ident || toks_[k + 1].kind != Tok::LParen) continue;
        static const u32 names[] = {interner().intern("malloc"), interner().intern("calloc"), interner().intern("realloc"), interner().intern("alloca"),
                                    interner().intern("aligned_alloc")};
        if (std::find(std::begin(names), std::end(names), toks_[k].sym) == std::end(names)) continue;
        usize close = closer(k + 1);
        for (usize s = k + 2; s < close; ++s) {
            if (toks_[s].kind != Tok::KwSizeof) continue;
            usize a = s + 1, b;
            bool paren = toks_[a].kind == Tok::LParen;
            if (paren) b = closer(a), ++a;
            else b = a + (l1 - l0);
            if (b > close || !lint_toks_equal(l0, l1, a, b) || (!paren && (toks_[b].kind == Tok::LBrack || toks_[b].kind == Tok::Arrow || toks_[b].kind == Tok::Dot))) continue;
            String name = diag_source_text(toks_[a].loc(), toks_[b - 1].loc());
            return checked_report(467, s, paren ? b + 1 : b, "this is the size of the pointer '" + name + "', not of what it points to: that is 'sizeof(*" + name + ")'");
        }
        return;
    }
}

// throw std::exception()
void Parser::checked_throw(const Type* t, usize from, usize to) {
    if (!t || !t->is_struct() || !checked_here() || Types::display(Types::unqual(const_cast<Type*>(t))) != "std::exception") return;
    checked_report(397, from, to, "'std::exception' says nothing about what went wrong: whoever catches it cannot tell it from any other error");
}

// void f() throw (std::exception)
void Parser::checked_throws(usize from, usize to) {
    if (!checked_here()) return;
    for (usize k = from; k < to; ++k) {
        bool any = toks_[k].kind == Tok::Ellipsis;
        if (toks_[k].kind == Tok::Ident && interner().name(toks_[k].sym) == "exception" && (toks_[k + 1].kind == Tok::Comma || k + 1 == to)) {
            const Entry* e = toks_[k - 1].kind == Tok::ColonColon ? nullptr : lookup(toks_[k].sym);
            any = !e || (e->kind == EntryKind::Type && Types::display(static_cast<Type*>(e->p)) == "std::exception");
        }
        if (any) return checked_report(397, k, k + 1, "this function is declared to throw anything at all: whoever calls it does not know what to expect");
    }
}

// The handler of a try. caught is null for catch (...). Its body is [from, to), with the braces
void Parser::checked_handler(const Type* caught, u32 name, usize at, usize from, usize to) {
    if (!checked_here() || to <= from + 1) return;
    if (to == from + 2) {
        if (!fn_ || fn_->method != S_dtor) checked_report(390, at, from, "this catches an error and does nothing about it: nobody will know that there was one");
        return;  // no error may leave a destructor
    }
    if (caught && Types::display(Types::unqual(const_cast<Type*>(caught))) != "std::exception") return;
    static const u32 ends[] = {interner().intern("exit"), interner().intern("_exit"), interner().intern("abort"), interner().intern("terminate"),
                               interner().intern("current_exception"), interner().intern("rethrow_exception"), interner().intern("quick_exit")};
    for (usize k = from; k < to; ++k)
        if (toks_[k].kind == Tok::Ident
            && (toks_[k].sym == S_throw || (name && toks_[k].sym == name) || std::find(std::begin(ends), std::end(ends), toks_[k].sym) != std::end(ends)))
            return;
    checked_report(396, at, from, caught ? "this catches every error there is and does not look at which one it was"
                                         : "this catches everything, also what it was not written for, and nobody will know what it was");
}

// Anybody can change a public static member that is not const
void Parser::checked_static_member(const Var* v, const Type* t, u8 access, usize at) {
    if (access != 0 || v->is_const || v->cv & Var::obj_const || t->cv & Type::cv_const || t->kind == TypeKind::Ref || !checked_here()) return;
    checked_report(500, at, at + 1, "every part of the program can change this public static member: make it const, or private");
}

}
