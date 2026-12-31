// MIT License, see LICENSE
// AI-assisted (Claude), human review required.

// vagabond hunt: looks for inputs that break a program (rt/runtime/hunt.c). With --repair it tries small changes of the source (changes.hpp) for each bug until one
// stops it and leaves what the program writes for all other inputs as it was. Then it goes on with the repaired program, to find what was behind that bug.
#include "changes.hpp"
#include "../change/git.hpp"
#include <chrono>
#include <filesystem>
#include <mutex>
#include <random>
#include <thread>

namespace hunt {
namespace {

using Texts = std::map<String, String>;        // files, and what is in them now
double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
bool write(const String& path, StringView s) {
    FILE* f = std::fopen(path.c_str(), "wb");
    return f && (std::fwrite(s.data(), 1, s.size(), f) == s.size()) & !std::fclose(f);
}

// Inputs in one file: for each its size, in 4 bytes, and what is in it
using Inputs = Vec<String>;
String packed(const Inputs& v) {
    String s;
    for (const String& x : v) if (const u32 n = u32(x.size()); n <= 65536) s.append(reinterpret_cast<const char*>(&n), 4), s += x;
    return s;
}
void unpack(const String& path, Inputs& v) {
    String s;
    if (!read_file(path, s)) return;
    v.clear();
    for (usize k = 0, n = 0; k + 4 <= s.size(); k += 4 + n) n = u32(u8(s[k])) | u32(u8(s[k + 1])) << 8 | u32(u8(s[k + 2])) << 16, v.push_back(s.substr(k + 4, n));
}

struct Ran { String wrote; i64 changes; String what; };        // what a program wrote and how it ended, how often it took or gave back memory, and what went wrong
constexpr const char* endless = "it does not end";

struct Program {
    String self;
    Vec<String> flags, args;                   // of the compiler, and of the program

    // Builds it with this text of some files. If that has no more warnings than it is allowed to
    bool build(const String& to, const Texts& texts, usize& warnings, String* said = nullptr) const {
        Vec<String> a{self, "-fhunt", "-j1", "-Wno-everything", "-Wsizeof-pointer", "-Wpointer-integer-compare"};      // these tell when a change makes no sense
        for (const auto& [file, text] : texts) {
            const String f = to + "." + std::to_string(a.size());
            write(f, text), a.push_back("--instead=" + file + "=" + f);
        }
        a.insert(a.end(), flags.begin(), flags.end()), a.push_back("-o"), a.push_back(to);
        const change::Ran r = change::run(a, {.errors = true});
        usize n = 0;
        for (usize k = 0; (k = r.out.find(" warning: ", k)) != String::npos; ++k) ++n;
        if (said) *said = r.out, warnings = n;
        return !r.status && n <= warnings;
    }
    change::Ran start(const String& program, Vec<String> set, std::function<bool(StringView)> line) const {
        Vec<String> a{program};
        a.insert(a.end(), args.begin(), args.end());
        return change::run(a, {.set = std::move(set), .line = std::move(line)});
    }
    // Bugs, as they are found. Shows them, unless it is only a check
    Vec<Bug> look(const String& program, int seconds, Inputs& inputs, const String& bugs, bool show, int* status = nullptr) const {
        const String given = program + ".given", kept = program + ".kept";
        Vec<String> set{"HUNT_SECONDS=" + std::to_string(seconds), "HUNT_OUT=" + bugs, "HUNT_KEEP=" + kept};
        if (!inputs.empty()) write(given, packed(inputs)), set.push_back("HUNT_GIVEN=" + given);
        Vec<Bug> r;
        String last;
        const change::Ran ran = start(program, set, [&](StringView l) {
            if (show) std::fwrite(l.data(), 1, l.size(), stdout), std::fputc('\n', stdout), std::fflush(stdout);
            const usize with = l.find(", with "), e = l.find(": \"", with);
            if (l.starts_with("    after ") && with != l.npos && e != l.npos) r.push_back(read(last, String(l.substr(with + 7, e - with - 7))));
            return last = l, true;
        });
        if (status) *status = ran.status;
        return unpack(kept, inputs), r;
    }
    static Bug read(const String& what, const String& input) {       // file:line:column: runtime error: .. [CWE-n]
        Bug b{what, input};
        if (const usize k = what.rfind("[CWE-"); k != what.npos) b.cwe = std::atoi(what.c_str() + k + 5);
        const usize e = what.find(": runtime error: ");
        if (e == what.npos) return b;
        const usize c = what.rfind(':', e - 1), l = c == what.npos || !c ? what.npos : what.rfind(':', c - 1);
        if (l != what.npos) b.file = what.substr(0, l), b.line = u32(std::atoi(what.c_str() + l + 1)), b.column = u32(std::atoi(what.c_str() + c + 1));
        return b;
    }
    // One for each input. `fits` stops it at the first one that will not do
    Vec<Ran> replay(const String& program, const String& given, const std::function<bool(usize, const Ran&)>& fits = {}) const {
        Vec<Ran> r;
        start(program, {"HUNT_REPLAY=1", "HUNT_GIVEN=" + given}, [&](StringView l) {
            const usize n = l.find(' ', l.find(' ') + 1), k = l.find(' ', n + 1);
            if (k != l.npos) r.push_back({String(l.substr(0, n)), std::atoll(String(l.substr(n, k - n)).c_str()), String(l.substr(k + 1))});
            return !fits || k == l.npos || fits(r.size() - 1, r.back());
        });
        return r;
    }
};

// Adds inputs that differ a little from this one
void around(const String& s, Inputs& to) {
    std::mt19937 dice(1);
    const auto roll = [&](usize n) { return n ? dice() % n : 0; };
    for (int n = 0; n < 700; ++n) {
        String d = s;
        for (usize times = 1 + roll(5) / 2; times--;) {
            const usize k = roll(d.size() + 1);
            switch (roll(6)) {
                case 0: if (k < d.size()) d[k] = char(roll(256)); break;
                case 1: if (k < d.size()) d[k] = d[k] >= '0' && d[k] <= '9' ? char('0' + roll(10)) : s[roll(s.size())]; break;
                case 2: d.erase(k, 1 + roll(3)); break;
                case 3: if (!s.empty()) d.insert(k, 1, s[roll(s.size())]); break;
                case 4: d.insert(k, d.substr(k, 1 + roll(8))); break;
                case 5: if (k < d.size()) d[k] = char(d[k] + (roll(2) ? 1 : -1)); break;
            }
        }
        to.push_back(std::move(d));
    }
}

// How many lines farther down is a line now that the texts have changed?
i64 shift(const Texts& from, const Texts& to, const String& file, u32 line) {
    const auto text = [&](const Texts& t) { String s; if (const auto i = t.find(file); i != t.end()) s = i->second; else read_file(file, s); return s; };
    const String a = text(from), b = text(to);
    usize same = 0, before = 1;
    while (same < a.size() && same < b.size() && a[same] == b[same]) before += a[same++] == '\n';
    const auto lines = [](const String& s) { return std::count(s.begin(), s.end(), '\n'); };
    return line < before ? 0 : lines(b) - lines(a);
}

struct Repaired { bool done = false; String why; };
struct Repair {
    const Program& program;
    usize warnings;                            // that the program has before
    const String& work;                        // a folder
    const Inputs& corpus;                      // all inputs that the hunt kept
    Texts& texts;
    double till;
    usize tried = 0;

    static bool same(const Ran& a, const Ran& b) { return a.wrote == b.wrote && a.changes == b.changes && b.what.empty(); }
    // The best change of `from`, after which none of the first `must` inputs does harm. It stays empty when there is none
    Texts step(const Texts& from, const String& given, usize must, const String& d) {
        if (!program.build(d, from, warnings)) return {};
        const Vec<Ran> before = program.replay(d, given);
        if (before.empty()) return {};
        const Bug at = Program::read(before[0].what, {});
        String text;
        if (const auto i = from.find(at.file); i != from.end()) text = i->second;
        else if (at.file.empty() || !read_file(at.file, text)) return {};
        const Vec<Change> all = Changes(text, in_cxx(at.file, text), at).list();
        const auto with = [&](const Change& c) { Texts t = from; t[at.file] = text.substr(0, c.at) + c.text + text.substr(c.end); return t; };
        // What the bug did to others may have been wrong as well, so a few of those may change
        struct Good { double rank; usize which; };
        const usize wrong = usize(std::count_if(before.begin(), before.end(), [&](const Ran& r) { return !r.what.empty(); })), few = before.size() / 7;
        Vec<Good> good;
        std::mutex lock;
        std::atomic<usize> next = 0, count = 0;
        std::atomic<bool> enough = false;
        Vec<std::thread> team;
        for (usize w = 0, n = std::max<usize>(std::thread::hardware_concurrency() * 3 / 4, 2); w < n; ++w) team.emplace_back([&, w] {
            for (usize k; !enough && now() < till && (k = next++) < all.size();) {
                ++count;
                const String p = d + "." + std::to_string(w);
                if (!program.build(p, with(all[k]), warnings)) continue;
                usize odd = 0, fewer = 0;
                const usize n = program.replay(p, given, [&](usize n, const Ran& r) {
                    if (before[n].what.empty()) odd += !same(before[n], r);
                    else fewer += r.what.empty();
                    return (n >= must || r.what.empty()) && odd <= few && (r.what != endless || !before[n].what.empty());
                }).size();
                if (n != before.size() || fewer < must || odd > few) continue;
                const std::lock_guard l(lock);
                good.push_back({all[k].rank + (odd ? 1.5 + 200. * double(odd) / double(n) : 0) - 3. * double(fewer) / double(wrong), k});
                if (good.size() >= 12 || (!odd && fewer == wrong)) enough = true;
            }
        });
        for (std::thread& t : team) t.join();
        tried += count;
        if (good.empty()) return {};
        return with(all[std::min_element(good.begin(), good.end(), [](const Good& a, const Good& b) { return a.rank < b.rank; })->which]);
    }
    // One place can go wrong for more than one reason. Then there is one change for all of them, or one more for each
    Repaired run(const Bug& bug) {
        Inputs must(1);
        read_file(bug.input, must[0]);
        Texts now = texts;
        for (int turn = 0; turn < 8; ++turn) {
            const String d = work + "/" + std::to_string(turn), given = d + ".inputs";
            Inputs inputs = must;
            inputs.insert(inputs.end(), corpus.begin(), corpus.end()), around(must[0], inputs);
            write(given, packed(inputs));
            if (!turn) {
                if (!program.build(d, texts, warnings)) return {false, "it does not compile"};
                if (const Vec<Ran> r = program.replay(d, given); r.empty() || r[0].what.empty()) return {!texts.empty(), texts.empty() ? "it does not happen again" : "the change before repairs it, too"};
            }
            Texts next = step(texts, given, must.size(), d);
            if (next.empty() && turn) next = step(now, given, must.size(), d);
            if (next.empty()) return {false, "none of " + std::to_string(tried) + " small changes repairs it" + (turn ? " for good" : "")};
            // Does it stay away when somebody looks for it?
            const i64 more = shift(texts, next, bug.file, bug.line);
            now = next;
            if (!program.build(d, now, warnings)) return {false, "it does not compile"};
            const Vec<Bug> found = program.look(d, 1, inputs, d + ".bugs", false);
            const auto again = std::find_if(found.begin(), found.end(), [&](const Bug& b) { return b.file == bug.file && (b.line == bug.line || i64(b.line) == i64(bug.line) + more); });
            if (again != found.end()) { String s; read_file(again->input, s), must.insert(must.begin(), s); continue; }
            const Vec<Ran> after = program.replay(d, given);
            program.build(d, texts, warnings);
            const Vec<Ran> before = program.replay(d, given);
            usize as_before = 0, others = 0;
            for (usize k = 0; k < before.size() && k < after.size(); ++k) if (before[k].what.empty()) ++others, as_before += same(before[k], after[k]);
            texts = now;
            return {true, std::to_string(as_before) + " other inputs give the same as before" + (as_before < others ? ", " + std::to_string(others - as_before) + " do not" : "") + ". Tried " + std::to_string(tried) + " changes"};
        }
        return {false, std::to_string(tried) + " small changes did not repair it for good"};
    }
};

int help() {
    std::puts("Usage: vagabond hunt [options] <files> [<flags>] [-- <arguments of the program>]\n"
              "  Builds a program that looks for inputs that break it, on all cores.\n"
              "  The program reads its input from the standard input, or from the file whose name is given to it as @@. Or it is a fuzz target, with\n"
              "  LLVMFuzzerTestOneInput in place of main.\n\n"
              "  --seconds=<n>     how long to look (10). With --repair it looks again after each one, for what was behind that bug\n"
              "  --inputs=<path>   inputs to begin with: a file, or a folder of them\n"
              "  --bugs=<folder>   where the inputs that break it go (bugs)\n"
              "  --repair          look for changes of the source that repair the bugs, up to 40 seconds for each, and show them\n"
              "  --fix             the same, and make them\n\n"
              "  A change that passes is a proposal and no proof: it stops the bug, survives another hunt, and what the program writes for all other inputs\n"
              "  that the hunt has found stays the same. For a program that make or cmake builds, add -fhunt to its flags and run it.");
    return 0;
}

} // namespace

int main(const String& self, int argc, char** argv) {
    Program program{self};
    Inputs inputs;
    String out = "bugs";
    int seconds = 10;
    bool fix = false, repair = false;
    for (int i = 2; i < argc; ++i) {
        const String a = argv[i];
        const auto value = [&](const char* n) { return a.starts_with(n) ? a.c_str() + std::strlen(n) : nullptr; };
        if (a == "--help" || a == "-h") return help();
        if (a == "--") { program.args.assign(argv + i + 1, argv + argc); break; }
        if (a == "--fix") fix = repair = true;
        else if (a == "--repair") repair = true;
        else if (const char* v = value("--seconds=")) seconds = std::max(1, std::atoi(v));
        else if (const char* v = value("--inputs=")) {
            Vec<String> files{v};
            std::error_code e;
            if (std::filesystem::is_directory(v, e)) { files.clear(); for (const auto& f : std::filesystem::recursive_directory_iterator(v, e)) if (f.is_regular_file(e)) files.push_back(f.path().string()); }
            for (const String& f : files) if (String s; read_file(f, s)) inputs.push_back(s.substr(0, 65536)); else return std::fprintf(stderr, "vagabond hunt: cannot read %s\n", f.c_str()), 2;
        }
        else if (const char* v = value("--bugs=")) out = v;
        else program.flags.push_back(a);
    }
    if (program.flags.empty()) return help(), 2;
    bool target = false;
    for (const String& f : program.flags) if (String s; f[0] != '-' && read_file(f, s)) target |= s.find("LLVMFuzzerTestOneInput") != s.npos;
    if (std::none_of(program.flags.begin(), program.flags.end(), [](const String& a) { return a.starts_with("-O"); })) program.flags.insert(program.flags.begin(), "-O2");
    char folder[] = "/tmp/hunt.XXXXXX";
    if (!::mkdtemp(folder)) return std::fputs("vagabond hunt: cannot make a folder in /tmp\n", stderr), 2;
    struct Clean { const char* path; ~Clean() { std::error_code e; std::filesystem::remove_all(path, e); } } clean{folder};
    const String work = folder;
    ::setenv("FTLC_NOCACHE", "1", 1);
    if (target) program.flags.push_back(work + "/main.c"), write(program.flags.back(),
        "#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\nint LLVMFuzzerTestOneInput(const unsigned char*, size_t);\n"
        "__attribute__((weak)) int main(void) {  /* unless it has one */\n    static unsigned char in[65536];\n    size_t n = fread(in, 1, sizeof in, stdin);\n    unsigned char* p = (unsigned char*)malloc(n);\n"
        "    if (n) memcpy(p, in, n);\n    LLVMFuzzerTestOneInput(p, n);\n    free(p);\n}\n");

    Texts texts;
    struct Seen { Bug bug; bool open; };
    Vec<Seen> bugs;                            // by their place in the program as it is now
    usize warnings = 0;
    for (int round = 0; round < 10; ++round) {
        const String here = work + "/" + std::to_string(round), p = here + ".program";
        String said;
        if (!program.build(p, texts, warnings, &said)) return std::fwrite(said.data(), 1, said.size(), stderr), 2;
        if (round) std::printf("\nWhat was behind that, in the repaired program:\n"), std::fflush(stdout);
        int status = 0;
        const Vec<Bug> found = program.look(p, seconds, inputs, out, true, &status);
        if (status != 0 && status != 1) return 2;
        if (!repair) return status;
        for (Seen& x : bugs) x.open = false;
        const Texts before = texts;
        for (usize k = 0; k < found.size(); ++k) {
            const Bug& b = found[k];
            const usize e = b.what.find(": runtime error: ");
            const auto old = std::find_if(bugs.begin(), bugs.end(), [&](const Seen& x) { return b.file.empty() ? x.bug.what == b.what : x.bug.file == b.file && x.bug.line == b.line && x.bug.column == b.column; });
            if (old != bugs.end()) { old->open = true; continue; }
            bugs.push_back({b, true});
            if (b.file.empty()) continue;
            const double t = now();
            const String w = here + "." + std::to_string(k);
            std::filesystem::create_directories(w);
            Bug at = b;                        // changes that were made since then may have moved it
            at.line = u32(i64(b.line) + shift(before, texts, b.file, b.line));
            const Texts was = texts;
            const Repaired r = Repair{program, warnings, w, inputs, texts, now() + 40}.run(at);
            std::printf("\n%s: %s%s in %.1f s\n", b.what.substr(0, e).c_str(), r.done && texts != was ? "repaired. " : "", r.why.c_str(), now() - t), std::fflush(stdout);
        }
        if (texts == before) break;
        for (Seen& x : bugs) x.bug.line = u32(i64(x.bug.line) + shift(before, texts, x.bug.file, x.bug.line));
    }
    if (texts.empty()) return !bugs.empty();
    std::printf("\n");
    usize n = 0;
    for (const auto& [file, text] : texts) {
        const String f = work + "/new." + std::to_string(n++);
        write(f, text);
        const change::Ran d = change::run({"diff", "-U2", "--label", file, "--label", file, file, f});
        std::fwrite(d.out.data(), 1, d.out.size(), stdout);
        if (fix && !write(file, text)) return std::fprintf(stderr, "vagabond hunt: cannot write %s\n", file.c_str()), 2;
    }
    const usize open = usize(std::count_if(bugs.begin(), bugs.end(), [](const Seen& x) { return x.open; }));
    std::printf("\n%zu of %zu bugs repaired%s\n", bugs.size() - open, bugs.size(), fix ? "" : ". --fix makes these changes");
    return open != 0;
}

} // namespace hunt
