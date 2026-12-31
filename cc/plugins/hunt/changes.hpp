// MIT License, see LICENSE
// AI-assisted (Claude), human review required.

// The small changes that could repair a bug: what a person would try first, around the place where it shows. Whether one does, is for hunt.cpp to try.
#pragma once
#include "source.hpp"
#include <cmath>
#include <map>
#include <set>

namespace hunt {

struct Bug {
    String what, input, file;      // the report, the file with the input, and the place
    u32 line = 0, column = 0;
    int cwe = 0;
};
struct Change { double rank; u32 at, end; String text; };

class Changes {
    const Source s;
    const Bug& bug;
    u32 from = 0, till = 0;        // the line of the bug
    u32 here = 0, head = 0, begin = 0, end = 0;        // tokens: where it shows, and its function: the ( of its parameters, { and }
    Vec<u32> open;                 // the opposite of close
    struct Guard { double rank; String text, no; };    // what may have to hold for what is done here, how unlikely that is, and its opposite
    Vec<Guard> guards;
    Vec<String> pointers;
    struct Part { u32 b, e; };     // tokens
    struct Head { u32 word, b, e; };                   // if, while, for: its condition
    Vec<Head> heads;
    Vec<Part> statements;

    const Token& t(u32 k) const { return s.t[k]; }
    String text(Part p) const { return p.b < p.e ? s.text.substr(t(p.b).at, t(p.e - 1).end() - t(p.b).at) : String(); }
    static bool word(StringView w) {
        return one_of(w, {"if", "while", "for", "switch", "return", "sizeof", "do", "else", "case", "default", "goto", "break", "continue", "throw", "delete", "new", "static", "const", "struct", "union", "enum", "auto", "typedef"}) || int_word(w) || scalar_word(w) || w == "void";
    }
    u32 before(u32 k) const {      // where the x, x->y, x[..].z or f(..) begins that ends there
        u32 j = k;
        while (j > begin + 1) {
            if (t(j - 1).is("]") || t(j - 1).is(")")) { j = open[j - 1]; if (!t(j - 1).name() && !t(j - 1).is("]")) break; continue; }
            if (!t(j - 1).name() || word(t(j - 1).s)) break;
            if (--j; !one_of(t(j - 1).s, {"->", ".", "::"})) break;
            --j;
        }
        return j;
    }
    u32 after(u32 k) const {       // where it ends, with what is before it, such as * and -
        const u32 last = u32(s.t.size()) - 1;
        while (k < last && one_of(t(k).s, {"*", "&", "-", "+", "!", "~", "++", "--"})) ++k;
        k = t(k).is("(") ? s.close[k] + 1 : k + 1;
        for (; k < last; ++k) if (one_of(t(k).s, {"->", ".", "::"})) ++k; else if (t(k).is("[") || t(k).is("(")) k = s.close[k]; else if (!t(k).is("++") && !t(k).is("--")) break;
        return std::min(k, last);
    }
    Part bare(Part p) const {      // without a ++ or --
        while (p.b < p.e && (t(p.b).is("++") || t(p.b).is("--"))) ++p.b;
        while (p.b < p.e && (t(p.e - 1).is("++") || t(p.e - 1).is("--"))) --p.e;
        return p;
    }
    static bool simple(StringView x) { return std::all_of(x.begin(), x.end(), Source::is_name); }
    static String one(const String& x) { return simple(x) ? x : "(" + x + ")"; }
    // Is this declared as a pointer here, so that sizeof says nothing about what it leads to?
    bool pointer(Part p) const {
        const StringView n = t(p.e - 1).s;
        bool stars = false, room = false;
        for (u32 k = 1; k + 1 < s.t.size(); ++k) {
            if (!t(k).is(n) || !(t(k - 1).is("*") || (t(k - 1).name() && !one_of(t(k - 1).s, {"return", "else", "case", "sizeof"})))) continue;
            const bool parameter = std::any_of(s.fns.begin(), s.fns.end(), [&](const Function& f) { return k > f.head && k < f.begin; });
            if (t(k + 1).is("[") && !parameter) room = true;
            else if ((parameter && t(k + 1).is("[")) || (t(k - 1).is("*") && one_of(t(k + 1).s, {";", ",", "=", ")"}))) stars = true;
        }
        return stars && !room;
    }
    void guard(double rank, const String& a, const char* is = "", const String& b = {}) {
        constexpr const char* opposite[][2] = {{" < ", " >= "}, {" <= ", " > "}, {" >= ", " < "}, {" != ", " == "}};
        const String g = a + is + b;
        String no = "!" + (*is ? "(" + g + ")" : one(g));
        for (const auto& o : opposite) if (!std::strcmp(o[0], is)) no = a + o[1] + b;
        if (std::none_of(guards.begin(), guards.end(), [&](const Guard& x) { return x.text == g; })) guards.push_back({rank, g, no});
    }
    // It has to be less than what the names in it are compared with elsewhere: in the function, or often in this file. Or so many before that
    void below(Part p, double rank, const String& size = {}) {
        std::map<String, double> limits;
        for (u32 k = 1; k + 1 < s.t.size(); ++k) {
            if (!one_of(t(k).s, {"<", "<=", ">", ">=", "!=", "=="})) continue;
            bool same = false;
            for (u32 j = p.b; j < p.e; ++j) same |= t(j).name() && t(k - 1).s == t(j).s;
            const bool in = std::any_of(heads.begin(), heads.end(), [&](const Head& h) { return k > h.b && k < h.e; });
            if (const Part q{k + 1, after(k + 1)}; (same || in) && q.e - q.b < 6) limits[text(q)] += same ? in ? 4 : 1 : .5;
        }
        Vec<std::pair<double, String>> best;
        for (const auto& [x, n] : limits) best.push_back({-n - !Source::is_name(x[0]) * -.1, x});
        std::sort(best.begin(), best.end());
        for (usize n = 0; n < best.size() && n < 6; ++n)
            if (!size.empty()) guard(rank + .05 * double(n), text(p) + " + " + size, " <= ", best[n].second);
            else guard(rank + .05 * double(n), text(p), " < ", best[n].second);
    }
    void leads_to(Part p, double rank) {
        p = bare(p);
        if (p.b >= p.e || p.e - p.b > 9 || !t(p.b).name() || word(t(p.b).s) || t(p.e - 1).is(")")) return;
        const String x = text(p);
        if (one_of(x, {"NULL", "nullptr", "stdin", "stdout", "stderr"})) return;
        pointers.push_back(x);
        guard(rank, "*" + x), guard(rank, x), guard(rank + .2, x + "[1]"), below(p, rank + .2);
    }

    void arguments(u32 k, double as_pointer, double as_number) {
        Vec<Part> all;
        for (u32 b = k + 1, j = b; j <= s.close[k]; ++j) if (j == s.close[k] || t(j).is(",")) { if (b < j) all.push_back(bare({b, j})); b = j + 1; } else if (s.close[j] != j) j = s.close[j];
        for (const Part& a : all) {
            below(a, as_number), leads_to(a, as_pointer);
            if (a.e - a.b == 4 && t(a.b + 1).is("(")) for (const Part& n : all) if (n.b != a.b && t(n.b).kind != Kind::Text) below({a.b + 2, a.b + 3}, as_number, text(n));    // AT(offset), n
            for (const Part& n : all) if (n.b != a.b && t(n.b).kind != Kind::Text && t(a.b).name()) below(a, as_number + .1, text(n));
        }
    }
    void find_parts() {
        u32 first = begin + 1;     // of the statement
        for (u32 k = begin + 1; k < end; ++k) {
            const Token& x = t(k);
            if (x.is("(") && k == first + 1 && one_of(t(first).s, {"if", "while", "for", "switch"})) {
                u32 b = k + 1, e = s.close[k];
                if (t(first).is("for")) {
                    Vec<u32> cuts;
                    for (u32 j = b; j < e; ++j) if (t(j).is(";")) cuts.push_back(j); else j = s.close[j];
                    if (cuts.size() == 2) b = cuts[0] + 1, e = cuts[1];
                }
                if (b < e && !t(first).is("switch")) heads.push_back({first, b, e});
                k = s.close[k], first = k + 1;
            } else if (x.is("(") || x.is("[") || (x.is("{") && t(k - 1).is("="))) k = s.close[k];
            else if (x.is(";")) { if (first < k) statements.push_back({first, k + 1}); first = k + 1; }
            else if (x.is("{") || x.is("}") || x.is("else") || x.is("do") || (x.is(":") && (one_of(t(first).s, {"case", "default"}) || k == first + 1))) first = k + 1;
        }
    }
    void find_guards() {
        // Only what is about the thing that goes wrong: what else is in the line may stop the bug as well, but not repair it
        const u32 k = here;
        if (k <= begin || k >= end) return;
        const bool two = t(k - 1).name() ? !word(t(k - 1).s) : t(k - 1).kind == Kind::Number || t(k - 1).is(")") || t(k - 1).is("]"); // there is something on its left side
        const Part right{k + 1, after(k + 1)};
        if (t(k).is("[") && two) {
            const Part array{before(k), k}, index = bare({k + 1, s.close[k]});
            const String a = text(array), i = text(index);
            if (i.empty()) return;
            if (s.cxx) guard(0, "(size_t)" + one(i), " < ", a + ".size()");
            if (!pointer(array)) for (const char* less : {"", " - 1"}) guard(*less ? .1 : 0, "(size_t)" + one(i), " < ", "sizeof(" + a + ") / sizeof(*" + a + ")" + less);
            leads_to(array, pointer(array) ? .1 : .5);
            guard(.2, i, " >= ", "0"), below(index, .2);
        } else if (t(k).is("*") && !two) leads_to(right, t(right.e).is("=") ? .5 : 0);  // it is only written there
        else if (t(k).is("->")) leads_to({before(k), k}, 0);
        else if (t(k).is("(") && two) {
            arguments(k, .1, .2);
            if (const u32 b = before(k); b + 2 < k && one_of(t(k - 2).s, {"->", "."})) leads_to({b, k - 2}, 0);
        } else if (one_of(t(k).s, {"/", "%", "/=", "%="})) guard(0, text(right), " != ", "0");
        else if (one_of(t(k).s, {"<<", ">>", "<<=", ">>="})) for (const char* most : {"32", "64"}) guard(*most == '6' ? .1 : 0, "(unsigned)" + one(text(right)), " < ", most);
        else if ((bug.cwe & ~1) == 190 && two && one_of(t(k).s, {"+", "*"})) guard(0, text({before(k), k}), " <= ", String("__INT_MAX__ ") + (t(k).is("*") ? "/" : "-") + " " + one(text(right)));
        else if (t(k).name() && t(k + 1).is("(")) {    // a macro, most likely
            arguments(k + 1, .3, .1);
        } else if (t(k).name()) leads_to({before(right.e), right.e}, .1);
    }

    Vec<Change> all;
    void add(double rank, u32 at, u32 end, String now) { all.push_back({rank + std::min(3., std::abs(double(s.line(at)) - bug.line) / 10) + double(now.size()) / 1000, at, end, std::move(now)}); }
    void call(Part p, StringView name, u32 count, const auto& now) {  // name(a, b, ..) in a statement
        if (p.b + 1 >= p.e || !t(p.b).is(name) || !t(p.b + 1).is("(")) return;
        const u32 last = s.close[p.b + 1];
        Vec<String> a;
        for (u32 b = p.b + 2, j = b; j <= last; ++j) if (j == last || (t(j).is(",") && a.size() + 1 < count)) a.push_back(text({b, j})), b = j + 1; else if (s.close[j] != j) j = s.close[j];
        if (a.size() == count && !pointer({p.b + 2, p.b + 3})) add(1, t(p.b).at, t(last).end(), now(a));
    }

  public:
    Changes(const String& text, bool cxx, const Bug& b) : s(text, cxx, true), bug(b) {
        if (!s.sound) return;
        for (u32 l = 1; l < bug.line && from < text.size(); ++l) from = u32(std::min(text.find('\n', from), text.size() - 1)) + 1;
        till = u32(std::min(text.find('\n', from), text.size()));
        while (here + 1 < s.t.size() && t(here).at < from + bug.column - 1) ++here;
        while (here && t(here).at >= till) --here;     // the place is the end of the line
        for (const Function& f : s.fns) if (f.begin < here && here < f.end) head = f.head, begin = f.begin, end = f.end;
        if (!end) return;
        open.resize(s.t.size());
        for (u32 k = 0; k < s.t.size(); ++k) if (s.close[k] != k) open[s.close[k]] = k;
        find_parts(), find_guards();
    }

    Vec<Change> list(bool callers = true) {
        if (!end) return {};
        const auto also = [&](const Bug& at, double rank) { for (Change& c : Changes(s.text, s.cxx, at).list(false)) if (c.rank < 4) c.rank += rank, all.push_back(std::move(c)); };
        if (const usize f = bug.what.find(" freed at " + bug.file + ":"); callers && f != String::npos) {
            Bug at = bug;
            std::sscanf(bug.what.c_str() + f + 11 + bug.file.size(), "%u:%u", &at.line, &at.column), also(at, .2);
        }
        if (callers && head) for (u32 k = 1, n = 0; k + 1 < s.t.size() && n < 20; ++k) {    // it may be up to those who call this function
            if (!t(k).is(t(head - 1).s) || !t(k + 1).is("(") || std::none_of(s.fns.begin(), s.fns.end(), [&](const Function& f) { return k > f.begin && k < f.end; })) continue;
            Bug at = bug;
            at.line = s.line(t(k + 1).at), at.column = s.column(t(k + 1).at), ++n;
            also(at, 1);
        }
        const auto names = [&](const String& x) { return std::any_of(pointers.begin(), pointers.end(), [&](const String& p) { return x.find(p) != String::npos; }); };
        const auto exits = [&](double rank, u32 k) {   // leave before that statement
            if (!one_of(t(k - 1).s, {";", "{", "}"})) return;
            const u32 at = t(k).at;
            for (const Guard& g : guards) for (const char* way : {"break;", "return;", "return 0;", "return -1;", "continue;"}) add(rank + g.rank, at, at, "if (" + g.no + ") " + way + "\n" + s.indent(at));
        };
        for (const Head& h : heads) {
            const String c = text({h.b, h.e});
            const bool inside = h.b <= here && here < h.e;
            if (!inside && t(h.b).at > till + 200 && !names(c)) continue;
            bool loose = false;    // does && bind more than something in it?
            std::set<String> parts;
            for (u32 k = h.b, b = h.b; k <= h.e; ++k) {
                if (k == h.e || t(k).is("&&")) parts.insert(text({b, k})), b = k + 1;
                else if (s.close[k] != k) k = s.close[k];
                else loose |= strength(t(k).s) && strength(t(k).s) < 4;
            }
            const String whole = loose ? "(" + c + ")" : c;
            for (const Guard& g : guards) if (!parts.contains(g.text)) add(1 + g.rank, t(h.b).at, t(h.e - 1).end(), inside ? g.text + " && " + whole : whole + " && " + g.text);
            if (!inside) continue;
            exits(3, h.word);
            u32 b = h.b, e = h.b;  // the part between two && or || that it is in
            for (u32 k = h.b, deep = h.e; k <= deep; ++k) {
                if (k < deep && !t(k).is("&&") && !t(k).is("||")) { if (s.close[k] != k) { if (k < here && here < s.close[k]) b = k + 1, deep = s.close[k]; else k = s.close[k]; } continue; }
                if ((e = k) > here) break;
                b = k + 1;
            }
            if (b >= e || (b == h.b && e == h.e)) continue;
            const String part = text({b, e});
            for (const Guard& g : guards) add(1.1 + g.rank, t(b).at, t(e - 1).end(), "(" + g.no + " || " + part + ")"), add(1.2 + g.rank, t(b).at, t(e - 1).end(), g.text + " && " + part);
        }
        for (const Part& p : statements) {
            const String body = text(p);
            bool moves = false;    // a pointer that is used in the line
            for (u32 k = p.b; k + 1 < p.e; ++k) moves |= (one_of(t(k).s, {"++", "--", "+=", "-="}) && names(body));
            const u32 at = t(p.b).at, stop = t(p.e - 1).end();
            if (!(at < till && stop > from) && !moves) continue;
            if (p.e - p.b > 3 && t(p.b).name() && t(p.b + 1).is("=")) { const Part to{p.b + 2, p.e - 1}; for (const Guard& g : guards) add(1.2 + g.rank, t(to.b).at, t(to.e - 1).end(), g.text + " ? " + text(to) + " : 0"); }  // it has to get some value
            else if (!word(t(p.b).s)) for (const Guard& g : guards) add(1.2 + g.rank, at, stop, "if (" + g.text + ") " + body);
            exits(3, p.b);
            call(p, "strcpy", 2, [](const Vec<String>& a) { return "snprintf(" + a[0] + ", sizeof(" + a[0] + "), \"%s\", " + a[1] + ")"; });
            call(p, "sprintf", 2, [](const Vec<String>& a) { return "snprintf(" + a[0] + ", sizeof(" + a[0] + "), " + a[1] + ")"; });
            call(p, "strcat", 2, [](const Vec<String>& a) { return "strncat(" + a[0] + ", " + a[1] + ", sizeof(" + a[0] + ") - strlen(" + a[0] + ") - 1)"; });
            call(p, "gets", 1, [](const Vec<String>& a) { return "fgets(" + a[0] + ", sizeof(" + a[0] + "), stdin)"; });
            call(p, "memcpy", 3, [](const Vec<String>& a) { return "memcpy(" + a[0] + ", " + a[1] + ", " + one(a[2]) + " < sizeof(" + a[0] + ") ? " + a[2] + " : sizeof(" + a[0] + "))"; });
            if (const bool c = t(p.b).is("free"); c || t(p.b).is("delete")) {
                const String gone = body + " " + (c ? text({p.b + 2, s.close[p.b + 1]}) + " = 0;" : text({p.b + (t(p.b + 1).is("[") ? 3 : 1), p.e - 1}) + " = nullptr;");
                add(1, at, stop, one_of(t(p.b - 1).s, {";", "{", "}"}) ? gone : "{ " + gone + " }"), add(6, at, stop, ";");
            }
            for (const Part& f : statements) if (t(f.b).is("free") && f.e <= p.b) {      // free it later
                u32 b = t(f.b).at, e = t(f.e - 1).end();
                const String what = text(f), in = s.indent(at);
                if (s.starts_line(b) && s.text[e] == '\n') b = s.line_start(b), ++e;
                add(.5, b, stop, s.text.substr(e, stop - e) + "\n" + in + what);
            }
        }
        for (u32 k = 1; k + 1 < s.t.size(); ++k) {
            const Token& x = t(k);
            if (callers && one_of(x.s, {"malloc", "calloc", "realloc", "alloca", "strndup"}) && t(k + 1).is("(")) { const u32 e = t(s.close[k + 1]).at; add(1.5, e, e, " + 1"); }
            if (k <= begin || k >= end || x.at + 600 < from || x.at > till + 600) continue;
            for (const auto& [a, b] : {std::pair{"<=", "<"}, {"<", "<="}, {">=", ">"}, {">", ">="}, {"!=", "<"}}) if (x.is(a)) add(1.5, x.at, x.end(), b);
            if (i64 v = 0; x.kind == Kind::Number && literal(x.s, v, true)) add(2.5, x.at, x.end(), std::to_string(v + 1)), add(2.5, x.at, x.end(), std::to_string(std::max<i64>(v - 1, 0)));
        }
        if ((bug.cwe & ~1) == 190 && here > begin) {          // a type with more room, or one that may wrap around
            const Part part{before(here), after(here + 1)};
            for (const char* as : {"(long long)", "(unsigned)"}) add(1.5, t(part.b).at, t(part.b).at, as);
            std::set<StringView> used;
            for (const Part& p : statements) if (p.b <= here && here < p.e) for (u32 k = p.b; k < p.e; ++k) if (t(k).name()) used.insert(t(k).s);
            for (u32 k = head, first = 0; k < end; ++k) {
                if (one_of(t(k).s, {"int", "long"})) first = k;
                else if (one_of(t(k).s, {";", ")", "{", "}"})) first = 0;
                else if (first && used.contains(t(k).s) && one_of(t(k - 1).s, {",", "int", "long"})) for (const char* as : {"unsigned ", "long "}) add(1.2, t(first).at, t(first).at, as);
            }
        }
        std::stable_sort(all.begin(), all.end(), [](const Change& a, const Change& b) { return a.rank < b.rank; });
        std::set<String> seen;
        std::erase_if(all, [&](const Change& c) { return !seen.insert(std::to_string(c.at) + " " + std::to_string(c.end) + " " + c.text).second; });
        return std::move(all);
    }
};

} // namespace hunt
