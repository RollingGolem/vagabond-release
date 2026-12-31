// MIT License, Copyright (c) 2026 Chad Brewbaker. From ftlc-format, see ../../ORIGIN.md
// AI-assisted (Claude), human review required.

// The words of a C or C++ file, its brackets and its functions, without a compiler: what a change of the source has to know.
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <initializer_list>
#include <string>
#include <string_view>
#include <vector>

namespace hunt {

using u8 = std::uint8_t;
using u32 = std::uint32_t;
using i64 = std::int64_t;
using usize = std::size_t;
using String = std::string;
using StringView = std::string_view;
template <class T> using Vec = std::vector<T>;

inline bool one_of(StringView s, std::initializer_list<StringView> l) { return std::find(l.begin(), l.end(), s) != l.end(); }

enum class Kind : u8 { Name, Number, Text, Mark, End };
struct Token {
    Kind kind;
    u32 at;
    StringView s;
    u32 end() const { return at + u32(s.size()); }
    bool is(StringView w) const { return s == w; }
    bool name() const { return kind == Kind::Name; }
};
struct Range { u32 at, end; };
struct Function { u32 head, begin, end; };      // tokens: the ( of its parameters, { and }

struct Source {
    String text;
    bool cxx;
    Vec<Token> t;
    Vec<u32> close;                // of ( [ {: the token that closes it, else the token itself
    Vec<Range> comments, directives;
    String tag;                    // the file, to tell structs without a name apart
    Vec<Function> fns;
    bool sound = true;             // all brackets have a partner

    // `one_branch`: when they have none because of an #else, only the code before each #else counts
    Source(String s, bool cpp, bool one_branch = false) : text(std::move(s)), cxx(cpp) {
        lex(false), pair();
        if (!sound && one_branch) t.clear(), close.clear(), comments.clear(), directives.clear(), sound = true, lex(true), pair();
        functions(0, u32(t.size()) - 1);
    }
    Source(const Source&) = delete;

    u32 line(u32 at) const { return 1 + u32(std::count(text.begin(), text.begin() + at, '\n')); }
    u32 line_start(u32 at) const { const usize n = at ? text.rfind('\n', at - 1) : String::npos; return n == String::npos ? 0 : u32(n) + 1; }
    u32 column(u32 at) const { return at - line_start(at) + 1; }
    String indent(u32 at) const {  // of the line
        const u32 b = line_start(at);
        u32 e = b;
        while (e < text.size() && (text[e] == ' ' || text[e] == '\t')) ++e;
        return text.substr(b, e - b);
    }
    bool starts_line(u32 at) const { return line_start(at) + indent(at).size() == at; }
    StringView view(u32 b, u32 e) const { return StringView(text).substr(b, e - b); }
    static bool any(const Vec<Range>& v, u32 b, u32 e) {
        for (const Range& r : v) if (r.at < e && r.end > b) return true;
        return false;
    }

    static bool is_space(char c) { return c == ' ' || (c >= '\t' && c <= '\r'); }
    static bool is_name(char c) { return c == '_' || c == '$' || (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || u8(c) >= 0x80; }

   private:
    static bool digit(char c) { return c >= '0' && c <= '9'; }
    // Code that is left out, such as that of an #if 0, is a comment
    void lex(bool one_branch) {
        const usize n = text.size();
        bool fresh = true;         // nothing but space on this line so far
        struct If { bool out, had; };
        Vec<If> ifs;               // around here: is this branch left out, and was there one that counts?
        for (usize i = 0; i < n;) {
            const char c = text[i];
            if (c == '\n') { ++i, fresh = true; continue; }
            if (is_space(c)) { ++i; continue; }
            if (c == '\\' && i + 1 < n && (text[i + 1] == '\n' || text[i + 1] == '\r')) { i += 2; continue; }
            const usize b = i;
            if (c == '/' && i + 1 < n && (text[i + 1] == '/' || text[i + 1] == '*')) {
                i = comment_end(i), comments.push_back({u32(b), u32(i)});
                continue;
            }
            if (c == '#' && fresh) {
                while (i < n && text[i] != '\n') i = text[i] == '\\' && i + 1 < n ? i + (text[i + 1] == '\r' ? 3 : 2) : text[i] == '/' && i + 1 < n && text[i + 1] == '*' ? comment_end(i) : i + 1;
                i = std::min(i, n), directives.push_back({u32(b), u32(i)});
                usize w = b + 1;
                while (w < i && (text[w] == ' ' || text[w] == '\t')) ++w;
                const StringView d = view(u32(w), u32(i));
                if (d.starts_with("if")) {
                    usize v = 2;
                    while (v < d.size() && (d[v] == ' ' || d[v] == '\t')) ++v;
                    const bool never = v > 2 && v < d.size() && d[v] == '0' && (v + 1 == d.size() || is_space(d[v + 1]) || d[v + 1] == '/');
                    ifs.push_back({never, !never});
                } else if (d.starts_with("el") && !ifs.empty()) ifs.back() = {one_branch && ifs.back().had, true};
                else if (d.starts_with("endif") && !ifs.empty()) ifs.pop_back();
                continue;
            }
            fresh = false;
            if (std::any_of(ifs.begin(), ifs.end(), [](const If& x) { return x.out; })) {
                while (i < n && text[i] != '\n' && text.compare(i, 2, "/*")) ++i;
                comments.push_back({u32(b), u32(i)});
                continue;
            }
            Kind k = Kind::Mark;
            if (is_name(c) && !digit(c)) {
                while (i < n && is_name(text[i])) ++i;
                k = Kind::Name;
                if (i < n && text[i] == '"' && one_of(view(u32(b), u32(i)), {"R", "LR", "uR", "UR", "u8R"})) {
                    const usize p = text.find('(', i);
                    const String last = p == String::npos ? "" : ")" + text.substr(i + 1, p - i - 1) + "\"";
                    const usize e = p == String::npos ? p : text.find(last, p);
                    i = e == String::npos ? n : e + last.size(), k = Kind::Text;
                } else if (i < n && (text[i] == '"' || text[i] == '\'') && one_of(view(u32(b), u32(i)), {"L", "u", "U", "u8"})) i = quoted(i), k = Kind::Text;
            } else if (digit(c) || (c == '.' && i + 1 < n && digit(text[i + 1]))) {
                for (++i; i < n && (is_name(text[i]) || text[i] == '.' || (text[i] == '\'' && i + 1 < n && is_name(text[i + 1])) || ((text[i] == '+' || text[i] == '-') && one_of(view(u32(i) - 1, u32(i)), {"e", "E", "p", "P"}) && !(text[b] == '0' && (text[b + 1] | 32) == 'x' && (text[i - 1] | 32) == 'e'))); ++i) {}
                k = Kind::Number;
            } else if (c == '"' || c == '\'') i = quoted(i), k = Kind::Text;
            else i += mark(i);
            t.push_back({k, u32(b), view(u32(b), u32(i))});
        }
        t.push_back({Kind::End, u32(n), {}});
    }
    usize comment_end(usize i) const {
        if (text[i + 1] == '*') { const usize e = text.find("*/", i + 2); return e == String::npos ? text.size() : e + 2; }
        while (i < text.size() && text[i] != '\n') i += text[i] == '\\' && i + 1 < text.size() ? (text[i + 1] == '\r' ? 3 : 2) : 1;
        return std::min(i, text.size());
    }
    usize quoted(usize i) const {
        const char q = text[i];
        for (++i; i < text.size() && text[i] != q && text[i] != '\n'; ++i) i += text[i] == '\\';
        return std::min(i + 1, text.size());
    }
    usize mark(usize i) const {
        const StringView r = StringView(text).substr(i, 3);
        for (StringView m : {"<<=", ">>=", "...", "<=>", "->*"}) if (r == m) return 3;
        for (StringView m : {"->", "==", "!=", "<=", ">=", "&&", "||", "++", "--", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<", ">>", "::", "[[", ".*"})
            if (r.substr(0, 2) == m) return m == "[[" ? 1 : 2;
        return 1;
    }
    void pair() {
        close.resize(t.size());
        Vec<u32> open;
        for (u32 i = 0; i < t.size(); ++i) {
            close[i] = i;
            if (t[i].kind != Kind::Mark) continue;
            if (one_of(t[i].s, {"(", "[", "{"})) open.push_back(i);
            else if (one_of(t[i].s, {")", "]", "}"})) {
                const char want = t[i].is(")") ? '(' : t[i].is("]") ? '[' : '{';
                if (open.empty() || t[open.back()].s[0] != want) { sound = false; return; }     // two sides of an #if, most often
                close[open.back()] = i, open.pop_back();
            }
        }
        sound &= open.empty();
    }
    void functions(u32 b, u32 e) {
        if (!sound) return;
        u32 head = 0;              // the last ( since the last ; or }
        for (u32 i = b; i < e; ++i) {
            if (t[i].is(";") || t[i].is("=")) head = 0;
            else if (t[i].is("(")) head = head && !t[i - 1].name() ? head : i, i = close[i];
            else if (t[i].is("[")) i = close[i];
            else if (t[i].is("{")) {
                if (head && !t[head - 1].is("=")) fns.push_back({head, i, close[i]});
                else if (i && !t[i - 1].is("=") && !t[i - 1].is("(") && !t[i - 1].is(",")) functions(i + 1, close[i]);     // namespace, class, extern "C"
                head = 0, i = close[i];
            }
        }
    }
};

// How strong an operator between two things binds; 0: it is none. C and C++ have the same order here.
inline int strength(StringView s) {
    if (one_of(s, {"*", "/", "%"})) return 13;
    if (one_of(s, {"+", "-"})) return 12;
    if (one_of(s, {"<<", ">>"})) return 11;
    if (s == "<=>") return 10;
    if (one_of(s, {"<", ">", "<=", ">="})) return 9;
    if (one_of(s, {"==", "!="})) return 8;
    if (s == "&") return 7;
    if (s == "^") return 6;
    if (s == "|") return 5;
    if (s == "&&") return 4;
    if (s == "||") return 3;
    if (one_of(s, {"?", ":", "=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=", "..."})) return 2;
    if (s == ",") return 1;
    return 0;
}

inline bool int_word(StringView w) { return one_of(w, {"char", "short", "int", "long", "signed", "unsigned", "__int64", "char8_t", "char16_t", "char32_t", "wchar_t"}); }
inline bool scalar_word(StringView w) { return one_of(w, {"float", "double", "_Bool", "bool"}); }
// A number or character that a case label can have and that is the same number for == and for switch: 0 .. 2^31 - 1. `plain`: without a suffix.
inline bool literal(StringView s, i64& v, bool plain) {
    if (s.empty()) return false;
    const auto digit = [](char c) { return c >= '0' && c <= '9' ? c - '0' : (c | 32) >= 'a' && (c | 32) <= 'f' ? (c | 32) - 'a' + 10 : 99; };
    if (s[0] == '\'') {
        if (s.size() < 3) return false;
        s = s.substr(1, s.size() - 2);
        if (s.size() == 1 && u8(s[0]) < 0x80) return v = s[0], true;
        if (s.size() == 2 && s[0] == '\\') {
            const usize k = StringView("0abtnvfre\\'\"?").find(s[1]);
            static constexpr int value[] = {0, 7, 8, 9, 10, 11, 12, 13, 27, '\\', '\'', '"', '?'};
            return k != StringView::npos && (v = value[k], true);
        }
        if (s.size() == 4 && s[0] == '\\' && s[1] == 'x' && digit(s[2]) < 16 && digit(s[3]) < 16) return v = digit(s[2]) * 16 + digit(s[3]), v < 0x80;      // above, the sign depends on the machine
        return false;
    }
    int base = 10;
    if (s.size() > 2 && s[0] == '0' && (s[1] | 32) == 'x') base = 16, s.remove_prefix(2);
    else if (s.size() > 2 && s[0] == '0' && (s[1] | 32) == 'b') base = 2, s.remove_prefix(2);
    else if (s.size() > 1 && s[0] == '0') base = 8, s.remove_prefix(1);
    v = 0;
    bool any = base == 8;
    usize i = 0;
    for (; i < s.size(); ++i) {
        if (s[i] == '\'') continue;
        if (digit(s[i]) >= base) break;
        v = v * base + digit(s[i]), any = true;
        if (v > 0x7fffffff) return false;
    }
    const StringView suffix = s.substr(i);
    return any && (suffix.empty() || (!plain && one_of(suffix, {"u", "U", "l", "L", "ul", "UL", "uL", "Ul", "ll", "LL", "ull", "ULL"})));
}

inline bool read_file(const String& path, String& s) {
    FILE* f = std::fopen(path.c_str(), "rb");
    if (!f) return false;
    char buf[1 << 16];
    for (usize k; (k = std::fread(buf, 1, sizeof buf, f)) > 0;) s.append(buf, k);
    const bool ok = !std::ferror(f);
    std::fclose(f);
    return ok;
}

// Is this C++? A .h can be either, so what is in it decides
inline bool in_cxx(const String& path, StringView text) {
    if (!path.ends_with(".h")) return !path.ends_with(".c");
    for (StringView w : {"\nclass ", "\nnamespace ", "\ntemplate", "std::", "\n#include <vector>", "\n#include <string>", "\nusing ", "\npublic:"}) if (text.find(w) != text.npos) return true;
    return false;
}

} // namespace hunt
