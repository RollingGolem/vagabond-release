// MIT License, see LICENSE
// AI-assisted (Claude), human review required.

// vagabond scan: the bugs of a whole project, without being told how it is built. Finds out which files there are, where their headers are and which of
// them make a program, and has the finder (src/check) look at each program as a whole. What does not compile is left out, and is named in the end.
#include "../change/git.hpp"
#include "../hunt/source.hpp"
#include <atomic>
#include <filesystem>
#include <map>
#include <mutex>
#include <set>
#include <thread>
#include <unordered_map>
#include <unordered_set>

namespace scan {
namespace {

namespace fs = std::filesystem;
using namespace hunt;
using hunt::Vec, hunt::Function;  // the compiler has its own

struct File {
    String path;                               // from the folder that is scanned
    bool cxx = false, header = false, own_main = false;
    enum Aside : u8 { No, Theirs, Test };      // somebody else's code is only of interest when a program needs it, and a test or an example when it shows how a library is used
    Aside aside = No;
    bool part = false;                         // another file includes it
    Vec<String> includes;                      // "name" or <name, as it is written
    Vec<String> asks;                          // HAVE_ macros in its #if, and those that it defines
    std::set<String> sets;                     // macros
    Vec<String> defines, uses;                 // what it has for others, and what it needs from them or from a library, as the compiler says
    String implementation;                     // of a header: the macro that makes it contain the functions
    Vec<String> flags;
    bool compiles = false;
    String why, needs;                         // it does not, and there is no such header
};

template <class F> void parallel(usize n, usize width, F f) {
    std::atomic<usize> next = 0;
    Vec<std::thread> team;
    for (usize w = 0; w < std::min(n, width); ++w) team.emplace_back([&] { for (usize k; (k = next++) < n;) f(k); });
    for (std::thread& t : team) t.join();
}
usize cores() { return std::max(1u, std::thread::hardware_concurrency()); }
String folder_of(const String& p) { const usize k = p.rfind('/'); return k == p.npos ? "." : p.substr(0, k); }
String name_of(const String& p) { return p.substr(p.rfind('/') + 1); }

File::Aside aside(const String& path) {
    File::Aside theirs = File::No;
    for (usize b = 0; b < path.size();) {
        const usize e = std::min(path.find('/', b), path.size());
        String w = path.substr(b, e - b);
        for (char& c : w) c = char(std::tolower(u8(c)));
        const bool last = e == path.size();
        if (last) w = w.substr(0, w.rfind('.'));
        if (one_of(w, {"test", "tests", "testing", "testsuite", "unittest", "unittests", "t", "example", "examples", "sample", "samples", "demo", "demos", "bench", "benchmark", "benchmarks", "fuzz", "fuzzing", "fuzzer", "fuzzers",
                       "doc", "docs", "experimental"})) return File::Test;
        if (one_of(w, {"vendor", "third_party", "third-party", "thirdparty", "3rdparty", "external", "extern", "deps", "submodules", "contrib"})) theirs = File::Theirs;
        if (last) for (StringView s : {"test_", "test-", "bench_", "fuzz_"}) if (w.starts_with(s)) return File::Test;
        if (last) for (StringView s : {"_test", "-test", "_tests", "_bench", "_fuzzer", "_example", "tests"}) if (w.ends_with(s)) return File::Test;
        b = e + 1;
    }
    return theirs;
}

// Of a file or folder that is only for another system than this one
bool is_foreign(const String& path) {
    for (usize b = 0; b < path.size();) {
        const usize e = std::min(path.find_first_of("/._-", b), path.size());
        String w = path.substr(b, e - b);
        for (char& c : w) c = char(std::tolower(u8(c)));
        if (one_of(w, {"windows", "win32", "win64", "win", "mingw", "msvc", "winnt", "darwin", "macos", "macosx", "osx", "mac", "apple", "ios", "freebsd", "openbsd", "netbsd", "dragonflybsd", "bsd", "solaris", "sunos", "aix", "hpux", "irix", "haiku",
                       "beos", "amiga", "dos", "msdos", "os2", "vms", "android", "wasm", "emscripten", "zos", "qnx", "pcp", "unsupported", "arm", "arm64", "aarch64", "neon", "ppc", "riscv"})) return true;
        b = e + 1;
    }
    return false;
}

void read(File& f) {
    String text;
    if (!read_file(f.path, text)) return;
    f.cxx = in_cxx(f.path, text);
    const Source s(std::move(text), f.cxx, true);
    const auto space = [](StringView v) { while (!v.empty() && Source::is_space(v[0])) v.remove_prefix(1); return v; };
    for (const Range& r : s.directives) {
        StringView d = space(s.view(r.at + 1, r.end));
        if (d.starts_with("include")) {
            d = space(d.substr(d.starts_with("include_next") ? 12 : 7));
            const usize e = d.empty() ? d.npos : d.find(d[0] == '<' ? '>' : '"', 1);
            if (e != d.npos && (d[0] == '<' || d[0] == '"')) f.includes.push_back(String(d.substr(0, e)));
        } else for (usize k = 0; k < d.size(); ++k) if (Source::is_name(d[k])) {
            const usize b = k;
            while (k < d.size() && Source::is_name(d[k])) ++k;
            const StringView w = d.substr(b, k - b);
            if (f.header && d.starts_with("if") && w.ends_with("_IMPLEMENTATION")) f.implementation = w;
            if (w.starts_with("HAVE_") && (d.starts_with("if") || d.starts_with("elif"))) f.asks.push_back(String(w));
            if (d.starts_with("define") && k < d.size() && space(d.substr(6)).data() == w.data()) f.sets.insert(String(w));
        }
    }
}

// How bad it is when it happens. Bugs that write where they must not come first
int rank(int cwe) {
    static const Vec<Vec<int>> order = {{119, 121, 122, 123, 124, 129, 131, 194, 195, 242, 415, 416, 562, 587, 590, 680, 761, 762, 787, 825}, {78, 125, 126, 127, 134, 457, 467, 468, 588, 665, 843, 908}, {476, 690, 369, 190, 191, 835, 674, 672, 675, 362, 364, 366}};
    for (usize k = 0; k < order.size(); ++k) if (std::find(order[k].begin(), order[k].end(), cwe) != order[k].end()) return int(k);
    return int(order.size());
}

struct Report { int rank; String path; int line, cwe; String text; bool nomem, alone; };  // nomem: it only shows when there is no memory left. alone: in one file, not in a program

String plain(StringView s) {
    String r;
    for (usize k = 0; k < s.size(); ++k) {
        if (s[k] == '\x1b') { while (k < s.size() && s[k] != 'm') ++k; continue; }
        r += s[k];
    }
    return r;
}
// path:line:column: kind: ...
struct Place { String path; int line = 0; StringView rest; };
Place place(StringView l) {
    for (usize c = l.find(':'); c != l.npos; c = l.find(':', c + 1)) {
        usize e = c + 1;
        while (e < l.size() && l[e] >= '0' && l[e] <= '9') ++e;
        if (e == c + 1 || e >= l.size() || l[e] != ':') continue;
        const int line = std::atoi(l.data() + c + 1);
        usize k = e + 1;
        while (k < l.size() && l[k] >= '0' && l[k] <= '9') ++k;
        return {String(l.substr(0, c)), line, l.substr(k + (k < l.size() && l[k] == ':'))};
    }
    return {};
}

struct Project {
    String self, work;                         // the compiler, and a folder for what is made here
    String root;                               // the working folder, with a / at the end
    Vec<String> flags;                         // that the user gave
    bool color = false, planned = false;       // planned: there is a compile_commands.json
    Vec<File> files;
    std::unordered_map<String, Vec<u32>> by_name;                    // files by their last name
    std::unordered_map<String, Vec<u32>> definers;                   // and by what they define

    Vec<Report> reports;
    std::map<std::pair<String, int>, usize> told;
    std::mutex lock;
    mutable std::mutex forwards;
    std::set<String> set;                      // macros that some file here defines
    std::map<String, String> guessed;          // and those that only the build knows, with what they are for us

    // Of several files that fit, the one that is nearest to `from`
    i64 nearest(const Vec<u32>& all, const File& from) const {
        i64 best = -1;
        std::tuple<bool, bool, i64, usize> least;
        for (u32 k : all) {
            const String& p = files[k].path;
            if (files[k].aside == File::Test && from.aside != File::Test && !files[k].header) continue;
            const usize n = std::min(p.size(), from.path.size());
            i64 same = 0;
            for (usize i = 0; i < n && p[i] == from.path[i]; ++i) same += p[i] == '/';
            const std::tuple<bool, bool, i64, usize> far{files[k].aside > from.aside, is_foreign(p) && !is_foreign(from.path), -same, p.size()};
            if (best < 0 || far < least) best = k, least = far;
        }
        return best;
    }
    // The file here that an #include means, and the folder that the compiler has to look in for that, if it does not know it by itself
    i64 included(const File& from, const String& what, String& folder) const {
        const String name = what.substr(1), near = fs::path(folder_of(from.path) + "/" + name).lexically_normal().string();
        const auto same_name = by_name.find(name_of(name));
        folder.clear();
        if (same_name == by_name.end()) return -1;
        if (what[0] == '"') for (u32 k : same_name->second) if (files[k].path == near) return k;
        if (Ftl::builtin_header(name.c_str(), from.cxx, true) || !::access(("/usr/include/" + name).c_str(), R_OK)) return -1;
        Vec<u32> fit;
        for (u32 k : same_name->second) if (files[k].path == name || files[k].path.ends_with("/" + name)) fit.push_back(k);
        const i64 k = nearest(fit, from);
        // <project/x.h>, which is x.h here and only has that name when it is installed
        if (const usize d = name.rfind('/'); k < 0 && d != name.npos && name[0] != '.' && !name.starts_with("sys/")) {
            const i64 x = nearest(same_name->second, from);
            const std::lock_guard l(forwards);
            fs::create_directories(work + "/include/" + name.substr(0, d));
            if (FILE* o = std::fopen((work + "/include/" + name).c_str(), "w")) std::fprintf(o, "#include \"%s%s\"\n", root.c_str(), files[usize(x)].path.c_str()), std::fclose(o);
            return folder = work + "/include", x;
        }
        if (k >= 0) folder = files[k].path == name ? "." : files[k].path.substr(0, files[k].path.size() - name.size() - 1);
        return k;
    }
    // Finds the folders with the headers that it needs
    void headers(File& f) const {
        std::set<u32> seen;
        Vec<const File*> work{&f};
        for (usize w = 0; w < work.size(); ++w) for (const String& i : work[w]->includes) {
            String folder;
            const i64 k = included(*work[w], i, folder);
            if (k < 0) continue;
            if (!folder.empty() && !planned) if (const String flag = "-I" + folder; std::find(f.flags.begin(), f.flags.end(), flag) == f.flags.end()) f.flags.push_back(flag);
            if (seen.insert(u32(k)).second) work.push_back(&files[usize(k)]);
        }
    }

    change::Ran compile(const Vec<u32>& of, bool whole, usize jobs) const {
        Vec<String> a{self, "--scan-child", "-fsyntax-only", "-Wno-everything", "-j" + std::to_string(jobs), color ? "--color=always" : "--color=never"};
        if (whole || !files[of[0]].aside) a.push_back("-fchecked"), a.push_back("-Wchecked"), a.push_back("-Wchecked-nomem");
        if (whole) a.push_back("-fwhole-program");
        std::set<String> had;
        for (u32 k : of) for (const String& f : files[k].flags) if (had.insert(f).second) a.push_back(f);
        a.insert(a.end(), flags.begin(), flags.end());
        for (u32 k : of) a.push_back(files[k].path);
#ifdef FTL_CHECK_DUMP
        if (std::getenv("VSCAN") && (whole || !files[of[0]].aside)) { String l = "@@"; for (const String& x : a) l += "\x1f" + x; std::fprintf(stderr, "%s\n", l.c_str()); }
#endif
        return change::run(a, {.errors = true, .set = {"FTLC_NOCACHE=1"}});
    }
    // What configure would find out: HAVE_UNISTD_H and HAVE_STRLCPY are macros for what this system has
    Vec<String> probe() const {
        std::set<String> asked;
        for (const File& f : files) for (const String& a : f.asks) if (!set.contains(a)) asked.insert(a);
        const Vec<String> all(asked.begin(), asked.end());
        Vec<u8> yes(all.size());
        parallel(all.size(), cores(), [&](usize k) {
            String w = all[k].substr(5);
            for (char& c : w) c = char(std::tolower(u8(c)));
            if (w.ends_with("_h")) {
                w.replace(w.size() - 2, 2, ".h");
                String in = w;
                if (const usize d = in.find('_'); d != in.npos) in[d] = '/';
                for (const String& h : {w, in}) yes[k] |= Ftl::builtin_header(h.c_str(), false, true) || !::access(("/usr/include/" + h).c_str(), R_OK);
                return;
            }
            if (w.starts_with("decl_")) w.erase(0, 5);
            const String f = work + "/probe" + std::to_string(k) + ".c";
            if (FILE* o = std::fopen(f.c_str(), "w")) {
                for (const char* h : {"stdio.h", "stdlib.h", "string.h", "strings.h", "unistd.h", "fcntl.h", "time.h", "signal.h", "math.h", "wchar.h", "errno.h", "dirent.h", "termios.h", "poll.h", "pwd.h", "grp.h", "locale.h", "pthread.h", "netdb.h",
                                      "sys/types.h", "sys/stat.h", "sys/time.h", "sys/mman.h", "sys/ioctl.h", "sys/wait.h", "sys/select.h", "sys/socket.h", "sys/resource.h", "sys/uio.h", "netinet/in.h", "arpa/inet.h"}) std::fprintf(o, "#include <%s>\n", h);
                std::fprintf(o, "void* p = (void*)&%s;\n", w.c_str()), std::fclose(o);
                yes[k] = !change::run({self, "-fsyntax-only", "-Wno-everything", "-j1", f}).status;
            }
        });
        Vec<String> r;
        for (usize k = 0; k < all.size(); ++k) if (yes[k]) r.push_back("-D" + all[k] + "=1");
        return r;
    }

    // Does it compile by itself, and what is wrong with it whoever uses it? Older code may need the rules of its time, and what the build says with -D is a guess: a text, or else 1
    void attempt(u32 k) {
        File& f = files[k];
        const Vec<String> given = f.flags;
        const Vec<Vec<String>> ways = planned ? Vec<Vec<String>>{{}} : f.cxx ? Vec<Vec<String>>{{}, {"-std=gnu++17"}, {"-std=gnu++11", "-fpermissive"}} : Vec<Vec<String>>{{"-std=gnu17"}, {"-std=gnu23"}, {"-std=gnu89", "-fpermissive"}};
        for (const Vec<String>& way : ways) {
            f.flags = given, f.flags.insert(f.flags.end(), way.begin(), way.end());
            std::map<String, int> guess;
            for (int turn = 0; turn < 24; ++turn) {
                change::Ran r = compile({k}, false, 1);
                if (!r.status) {
                    String said;
                    for (usize b = 0, e; b < r.out.size(); b = e + 1) {
                        e = std::min(r.out.find('\n', b), r.out.size());
                        const String l = r.out.substr(b, e - b);
                        if (l[0] == 2) f.defines.push_back(l.substr(1)), f.own_main |= l == "\2main";
                        else if (l[0] == 3) f.uses.push_back(l.substr(1));
                        else said += l + '\n';
                    }
                    take(said, true);
                    f.compiles = true, f.why.clear();
                    const std::lock_guard l(lock);
                    for (const auto& [m, n] : guess) guessed[m] = n ? "1" : "a text";
                    return;
                }
                if (color) r.out = plain(r.out);
                std::set<String> missing;
                String error;
                for (usize b = 0; b < r.out.size();) {
                    const usize e = std::min(r.out.find('\n', b), r.out.size());
                    const StringView l = StringView(r.out).substr(b, e - b);
                    b = e + 1;
                    if (l.starts_with('\x01')) missing.insert(String(l.substr(1)));
                    else if (l.find("error: ") != l.npos && error.empty()) error = l;
                }
                if (error.empty()) error = r.out.substr(0, r.out.find('\n'));
                if (f.why.empty()) {
                    f.why = error;
                    for (int always : {0, 1}) if (f.needs.empty()) for (const String& m : missing) if (always || (m.find("config") == m.npos && m.find("have_") == m.npos)) f.needs += (f.needs.empty() ? "" : ", ") + m;
                }
                // Which macro is it about? After a text did not help it is a number
                const usize q = error.find("undeclared identifier '"), at = q + 23;
                String m = q == error.npos ? "" : error.substr(at, error.find('\'', at) - at);
                if (!f.needs.empty() && f.needs.find("config") == f.needs.npos && f.needs.find("have_") == f.needs.npos) break;      // it is from there
                if (m.empty() || std::any_of(m.begin(), m.end(), [](char c) { return !(c == '_' || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')); }) || (set.contains(m) && m.find("VERSION") == m.npos && !m.starts_with("PACKAGE"))) {
                    const auto text = std::find_if(guess.begin(), guess.end(), [](const auto& g) { return g.second == 0; });
                    if (text == guess.end()) break;
                    text->second = 1, m = text->first;
                    std::erase(f.flags, "-D" + m + "=\"1\"");
                } else if (!guess.try_emplace(m, 0).second) break;
                f.flags.push_back("-D" + m + (guess[m] ? "=1" : "=\"1\""));
            }
        }
        f.flags = given;
    }

    // All files that a program is made of: that of its main, and those with what it uses
    Vec<u32> program(u32 main) const {
        Vec<u32> r{main};
        std::unordered_set<u32> in{main};
        for (usize w = 0; w < r.size(); ++w) for (const String& u : files[r[w]].uses) {
            const auto d = definers.find(u);
            if (d == definers.end() || std::any_of(d->second.begin(), d->second.end(), [&](u32 k) { return in.contains(k); })) continue;
            const i64 k = nearest(d->second, files[r[w]]);
            if (k >= 0) in.insert(u32(k)), r.push_back(u32(k));
        }
        return r;
    }
    // Files without a main that have to do with each other
    Vec<Vec<u32>> parts(const Vec<u32>& all) const {
        std::unordered_map<u32, u32> up;
        for (u32 k : all) up[k] = k;
        const auto top = [&](u32 k) { while (up[k] != k) k = up[k] = up[up[k]]; return k; };
        for (u32 k : all) for (const String& u : files[k].uses) if (const auto d = definers.find(u); d != definers.end())
            if (const i64 o = nearest(d->second, files[k]); up.contains(u32(o))) up[top(k)] = top(u32(o));
        std::map<u32, Vec<u32>> r;
        for (u32 k : all) r[top(k)].push_back(k);
        Vec<Vec<u32>> v;
        for (auto& [k, g] : r) v.push_back(std::move(g));
        return v;
    }

    // Looks for bugs in files that belong together. When two of them do not go with each other, the later one is left for `rest`
    bool look(Vec<u32> of, usize jobs, Vec<u32>& rest) {
        while (!of.empty()) {
            const change::Ran r = compile(of, true, jobs);
            if (!r.status) { take(r.out, false); return true; }
            const String said = plain(r.out);
            const usize e = said.find("error: ");
            const Place p = e == said.npos ? Place{} : place(StringView(said).substr(said.rfind('\n', e) + 1));
            const auto bad = std::find_if(of.begin(), of.end(), [&](u32 k) { return files[k].path == p.path; });
            if (bad != of.end() && of.size() > 1) { rest.push_back(*bad), of.erase(bad); continue; }
            if (of.size() == 1) { const std::lock_guard l(lock); files[of[0]].compiles = false, files[of[0]].why = e == said.npos ? "the finder stopped with status " + std::to_string(r.status) : said.substr(said.rfind('\n', e) + 1, said.find('\n', e) - said.rfind('\n', e) - 1); return false; }
            rest.insert(rest.end(), of.begin() + std::ptrdiff_t(of.size() / 2), of.end()), of.resize(of.size() / 2);     // it is in a header: try fewer
        }
        return false;
    }
    void take(const String& out, bool alone) {
        for (usize b = 0; b < out.size();) {
            const usize e = std::min(out.find("\n\n", b), out.size());
            const String text = out.substr(b, e - b), first = plain(StringView(text).substr(0, text.find('\n')));
            b = e + 2;
            const usize c = first.rfind("[CWE-");
            if (c == first.npos || first.find(" warning: ") == first.npos) continue;
            const Place p = place(first);
            const int cwe = std::atoi(first.c_str() + c + 5);
            const std::lock_guard l(lock);
            if (const auto [at, first_time] = told.try_emplace({p.path + ":" + std::to_string(p.line), cwe}, reports.size()); !first_time) reports[at->second].alone &= alone;
            else reports.push_back({rank(cwe), p.path, p.line, cwe, text, first.ends_with("-nomem]"), alone});
        }
    }
};

int help() {
    std::puts("Usage: vagabond scan [--all] [<folder>] [<flags>]\n"
              "  Looks for bugs in all programs and libraries of a project. Nothing has to be built for that, and no flags are needed.\n\n"
              "  <folder>    . if there is none. Or a repository: its URL, or owner/name on GitHub. It is deleted again afterwards\n"
              "  --all       also tests, examples and the code of others in it\n"
              "  <flags>     for the compiler, such as -DVERSION=1. If there is a compile_commands.json, its flags are used\n\n"
              "  Exits with status 1 when there is a bug.");
    return 0;
}

} // namespace

int main(const String& self, int argc, char** argv) {
    Project p;
    p.self = self, p.color = ::isatty(1);
    String folder;
    bool all = false;
    for (int i = 2; i < argc; ++i) {
        const String a = argv[i];
        if (a == "--help" || a == "-h") return help();
        if (a == "--all") all = true;
        else if (a[0] == '-') { p.flags.push_back(a); if (one_of(a, {"-I", "-D", "-U", "-include", "-isystem"}) && i + 1 < argc) p.flags.push_back(argv[++i]); }
        else if (folder.empty()) folder = a;
        else return std::fprintf(stderr, "vagabond scan: one project at a time: %s or %s?\n", folder.c_str(), a.c_str()), 2;
    }
    char work[] = "/tmp/scan.XXXXXX";
    if (!::mkdtemp(work)) return std::fputs("vagabond scan: cannot make a folder in /tmp\n", stderr), 2;
    struct Clean {
        const char* path;
        ~Clean() {
#ifdef FTL_CHECK_DUMP
            if (std::getenv("VSCAN")) return;
#endif
            std::error_code e;
            fs::remove_all(path, e);
        }
    } clean{work};
    p.work = work;
    const bool note = ::isatty(2);
    const auto progress = [&](const String& s) { if (note) std::fprintf(stderr, "\r\x1b[K%s", s.c_str()), std::fflush(stderr); };
    std::error_code e;
    if (folder.empty()) folder = ".";
    if (!fs::is_directory(folder, e)) {
        String url = folder;
        if (url.find("://") == url.npos && !url.starts_with("git@")) {
            if (std::count(url.begin(), url.end(), '/') != 1 || url[0] == '/' || url[0] == '.') return std::fprintf(stderr, "vagabond scan: there is no folder %s\n", folder.c_str()), 2;
            url = "https://github.com/" + url;
        }
        progress("getting " + url);
        folder = p.work + "/repository";
        if (const change::Ran r = change::run({"git", "clone", "-q", "--depth", "1", "--", url, folder}, {.errors = true}); r.status) return progress(""), std::fprintf(stderr, "vagabond scan: cannot get %s\n%s", url.c_str(), r.out.c_str()), 2;
    }
    fs::current_path(folder, e);
    if (e) return std::fprintf(stderr, "vagabond scan: cannot go to %s\n", folder.c_str()), 2;
    p.root = fs::current_path().string() + "/";

    // ---- which files are there?
    for (fs::recursive_directory_iterator i(".", fs::directory_options::skip_permission_denied, e), end; i != end; i.increment(e)) {
        const String path = i->path().string().substr(2), name = name_of(path);
        if (i->is_directory(e)) { if (name[0] == '.' || name == "node_modules" || name == "CMakeFiles") i.disable_recursion_pending(); continue; }
        if (!i->is_regular_file(e)) continue;
        const usize dot = name.rfind('.');
        const StringView ext = dot == name.npos ? StringView() : StringView(name).substr(dot);
        File f;
        f.path = path, f.header = one_of(ext, {".h", ".hh", ".hpp", ".hxx", ".h++", ".inc", ".inl", ".ipp", ".tpp"});
        if (f.header || one_of(ext, {".c", ".cc", ".cpp", ".cxx", ".c++", ".C"})) f.aside = all ? File::No : aside(path), p.files.push_back(std::move(f));
    }
    std::sort(p.files.begin(), p.files.end(), [](const File& a, const File& b) { return a.path < b.path; });
    progress("reading " + std::to_string(p.files.size()) + " files");
    parallel(p.files.size(), cores(), [&](usize k) { read(p.files[k]); });
    for (u32 k = 0; k < p.files.size(); ++k) p.by_name[name_of(p.files[k].path)].push_back(k);

    // ---- how are they compiled?
    const auto plan = Ftl::Change::units(p.root.substr(0, p.root.size() - 1));
    p.planned = !plan.empty();
    if (p.planned) for (File& f : p.files) if (const auto u = plan.find(p.root + f.path); u != plan.end()) {
        const Vec<String>& a = u->second.flags;
        const auto whole = [&](const String& d) { return d.starts_with("/") ? d : u->second.folder + "/" + d; };
        for (usize k = 0; k < a.size(); ++k) {
            StringView option;
            for (StringView o : {"-I", "-isystem", "-iquote", "-include"}) if (a[k].starts_with(o)) { option = o; break; }
            if (option.empty()) { f.flags.push_back(a[k] == "-D" || a[k] == "-U" ? a[k] + a[k + 1] : a[k]), k += a[k] == "-D" || a[k] == "-U"; continue; }
            const String d = a[k] == option ? a[++k] : a[k].substr(option.size());
            f.flags.push_back(option == "-include" ? "-include" : "-I" + whole(d));
            if (option == "-include") f.flags.push_back(whole(d));
        }
        f.aside = File::No;
    }
    for (const File& f : p.files) for (const String& i : f.includes) {
        String d;
        if (const i64 k = p.included(f, i, d); k >= 0 && (f.aside <= p.files[usize(k)].aside)) p.files[usize(k)].part = true;
    }
    for (const File& f : p.files) p.set.insert(f.sets.begin(), f.sets.end());
    if (!p.planned) p.flags.insert(p.flags.begin(), "-I" + p.work + "/include"), fs::create_directories(p.work + "/include"), [&](const Vec<String>& have) { p.flags.insert(p.flags.begin(), have.begin(), have.end()); }(p.probe());
    // A header that nothing here includes is a library by itself
    for (usize k = 0, n = p.files.size(); k < n; ++k) {
        const File& h = p.files[k];
        if (!h.header || h.aside || p.planned || (h.part && h.implementation.empty()) || !one_of(h.path.substr(h.path.rfind('.')), {".h", ".hh", ".hpp", ".hxx"})) continue;
        if (!h.implementation.empty() && std::any_of(p.files.begin(), p.files.begin() + std::ptrdiff_t(n), [&](const File& f) { return !f.header && !f.aside && f.sets.contains(h.implementation); })) continue;
        File f;
        f.path = p.work + "/" + std::to_string(k) + (h.cxx ? ".cpp" : ".c"), f.cxx = h.cxx, f.part = false;
        f.includes.push_back("\"" + p.root + h.path), f.flags.push_back("-I" + folder_of(h.path));
        FILE* o = std::fopen(f.path.c_str(), "w");
        if (!o) continue;
        if (!h.implementation.empty()) std::fprintf(o, "#define %s\n", h.implementation.c_str());
        std::fprintf(o, "#include \"%s%s\"\n", p.root.c_str(), h.path.c_str()), std::fclose(o);
        for (const String& i : h.includes) { String d; if (p.included(h, i, d) >= 0 && !d.empty()) f.flags.push_back("-I" + d); }
        p.files.push_back(std::move(f));
    }
    Vec<u32> sources;
    for (u32 k = 0; k < p.files.size(); ++k) if (const File& f = p.files[k]; !f.header && (p.planned ? !f.flags.empty() || plan.contains(p.root + f.path) : !f.part)) sources.push_back(k);
    parallel(sources.size(), cores(), [&](usize k) { p.headers(p.files[sources[k]]); });
    std::atomic<usize> done = 0;
    parallel(sources.size(), cores(), [&](usize k) { p.attempt(sources[k]), progress("compiling " + std::to_string(++done) + " of " + std::to_string(sources.size())); });
    std::erase_if(sources, [&](u32 k) { return !p.files[k].compiles; });
    for (u32 k : sources) if (!p.files[k].own_main) for (const String& d : p.files[k].defines) p.definers[d].push_back(k);

    // ---- which of them belong together?
    Vec<Vec<u32>> groups;
    std::unordered_set<u32> covered;
    for (u32 k : sources) if (p.files[k].own_main && !p.files[k].aside) groups.push_back(p.program(k)), covered.insert(groups.back().begin(), groups.back().end());
    // Tests and examples show how a library is used, so those that use the most of it come along
    Vec<Vec<u32>> users;
    for (u32 k : sources) if (p.files[k].own_main && p.files[k].aside) users.push_back(p.program(k));
    const usize programs = groups.size();
    for (std::unordered_set<u32> had = covered; !users.empty() && groups.size() < programs + 32;) {
        const auto more = [&](const Vec<u32>& g) { return std::count_if(g.begin(), g.end(), [&](u32 k) { return !p.files[k].aside && !had.contains(k); }); };
        const auto best = std::max_element(users.begin(), users.end(), [&](const Vec<u32>& a, const Vec<u32>& b) { return more(a) < more(b); });
        if (!more(*best)) break;
        had.insert(best->begin(), best->end()), groups.push_back(std::move(*best)), users.erase(best);
    }
    const usize with_users = groups.size();
    Vec<u32> rest;
    for (u32 k : sources) if (!covered.contains(k) && !p.files[k].aside) rest.push_back(k);
    for (Vec<u32>& g : p.parts(rest)) groups.push_back(std::move(g));
    const usize libraries = groups.size() - with_users;
    std::sort(groups.begin(), groups.end(), [](const Vec<u32>& a, const Vec<u32>& b) { return a.size() > b.size(); });
    done = 0;
    const usize teams = std::max<usize>(cores() / 4, 1);
    parallel(groups.size(), teams, [&](usize k) {
        Vec<u32> of = groups[k], later;
        do later.clear(), p.look(of, std::max<usize>(cores() / std::min(teams, groups.size()), 1), later), of = later; while (!later.empty());
        progress("looking for bugs: " + std::to_string(++done) + " of " + std::to_string(groups.size()));
    });
    progress("");

    // ---- what came of it
    Vec<Report>& r = p.reports;
    for (Report& x : r) {
        if (x.path.starts_with(p.root)) x.path.erase(0, p.root.size());
        for (usize k; (k = x.text.find(p.root)) != x.text.npos;) x.text.erase(k, p.root.size());
    }
    // A file does not know that no other one of its program frees anything either. Then that is on purpose
    std::map<String, bool> frees;
    for (const Vec<u32>& g : groups) if (p.files[g[0]].own_main) {
        const bool any = std::any_of(g.begin(), g.end(), [&](u32 k) { const File& f = p.files[k]; return f.cxx || std::find(f.uses.begin(), f.uses.end(), "free") != f.uses.end(); });
        for (u32 k : g) frees[p.files[k].path] |= any;
    }
    std::erase_if(r, [&](const Report& x) { const auto f = frees.find(x.path); return (!all && aside(x.path)) || (x.alone && x.cwe == 401 && f != frees.end() && !f->second); });
    std::sort(r.begin(), r.end(), [](const Report& a, const Report& b) { return std::tie(a.rank, a.path, a.line, a.cwe) < std::tie(b.rank, b.path, b.line, b.cwe); });
    // There can be very many of these, and each is like the others
    struct Kind { const char* what; String where; usize n = 0; };
    Kind many[] = {{"goes wrong when there is no memory left"}, {"does something in or around a signal handler that is not safe there"}};
    const String* path = nullptr;
    for (const Report& x : r) {
        Kind* k = all ? nullptr : x.nomem ? &many[0] : x.cwe == 364 || x.cwe == 479 ? &many[1] : nullptr;
        if (!k) { std::printf("%s\n\n", x.text.c_str()); continue; }
        k->where += (k->n++ && path && *path == x.path ? ", " : "\n  " + x.path + ":") + std::to_string(x.line), path = &x.path;
    }
    for (const Kind& k : many) if (k.n) std::printf("%zu place%s where it %s (--all shows them):%s\n\n", k.n, k.n == 1 ? "" : "s", k.what, k.where.c_str());
    std::map<String, Vec<const File*>> bad;    // by the reason
    usize left = 0;
    for (const File& f : p.files) if (!f.compiles && !f.why.empty() && !f.aside && !f.path.starts_with(p.work) && !is_foreign(f.path)) bad[f.needs.empty() ? f.path : "/" + f.needs].push_back(&f), ++left;
    if (left) std::printf("Left out, because it does not compile here:\n");
    for (const auto& [_, of] : bad) {
        const File& f = *of[0];
        String line = "  " + f.path;
        for (usize k = 1; k < of.size() && (k < 3 || all); ++k) line += ", " + of[k]->path;
        if (of.size() > 3 && !all) line += " and " + std::to_string(of.size() - 3) + " more";
        line += f.needs.empty() ? "" : ": there is no " + (f.needs.size() > 90 && !all ? f.needs.substr(0, f.needs.find(',', 80)) + " .." : f.needs);
        std::printf("%s%s\n", line.c_str(), f.needs.empty() ? (": " + (f.why.starts_with(f.path) ? f.why.substr(f.path.size() + 1) : f.why)).c_str() : "");
    }
    if (left * 4 > left + covered.size() + rest.size()) std::printf("Build it first, as that may make some of these headers, or install the libraries that they are from. Flags can be given, too\n");
    if (!p.guessed.empty()) {
        std::printf("Only the build knows these macros, so they are a guess here:");
        for (const auto& [m, v] : p.guessed) std::printf(" -D%s=%s", m.c_str(), v == "1" ? "1" : "'\"1\"'");
        std::printf("\n");
    }
    std::printf("%s%zu bug%s in %zu files, %zu program%s and %zu librar%s\n", !left && p.guessed.empty() ? "" : "\n", r.size(), r.size() == 1 ? "" : "s", covered.size() + rest.size(), programs, programs == 1 ? "" : "s", libraries, libraries == 1 ? "y" : "ies");
    return !r.empty();
}

} // namespace scan
