// MIT License, see LICENSE
// AI-assisted (Claude), human review required.

// The bugs in what you changed, and nothing else.
//   vagabond -fchecked --change -c x.c    says them while your program builds
//   vagabond change                       goes through all files that you changed since the last commit
#include "lines.hpp"
#include "../hunt/source.hpp"

namespace Ftl::Change {
namespace {

std::string text(const String& s) { return {s.data(), s.size()}; }

bool in_c(StringView path) {
    for (StringView e : {".c", ".h", ".cc", ".cpp", ".cxx", ".c++", ".C", ".hh", ".hpp", ".hxx", ".h++", ".ipp", ".tpp", ".inl"}) if (path.ends_with(e)) return true;
    return false;
}

} // namespace

// ---------------------------------------------------------------- while the program is compiled

void load() {
    State& s = state();
    if (!s.on || !s.mark.empty()) return;
    const StringView all = diag_source_all();
    const u32 lines = 1 + u32(std::count(all.begin(), all.end(), '\n'));
    s.mark.resize(lines + 1), s.cut.resize(lines + 1);
    std::map<std::string, std::string> whole; // the names of the files as the compiler has them, and their whole path
    const char* last = nullptr;
    for (u32 n = 1; n <= lines; ++n) {
        const char* f = nullptr;
        u32 line = 0;
        if (!diag_line_file(n, &f, &line) || !f || f == last || *f == '<') continue;
        last = f;
        if (!whole.contains(f) && !diag_line_in_system_header(n)) whole[f] = text(real_path(f));
    }
    std::vector<std::string> only;
    for (const auto& [f, p] : whole) if (!p.empty()) only.push_back(p);
    if (only.empty()) return;
    change::Changes c;
    // The main file says which repository this is
    for (const std::string& p : only) {
        c = change::changes(p.substr(0, p.rfind('/')), text(s.ref), only);
        if (!c.root.empty()) break;
    }
    if (!c.why.empty()) { diag_driver_message(false, "--change: " + String(c.why.c_str())); return; }
    std::map<std::string, std::pair<const change::Lines*, const std::vector<unsigned>*>> of;
    for (const auto& [f, p] : whole) if (const auto i = c.files.find(p); i != c.files.end()) of[f] = {&i->second, &c.cuts[p]};
    for (u32 n = 1; n <= lines; ++n) {
        const char* f = nullptr;
        u32 line = 0;
        if (!diag_line_file(n, &f, &line) || !f) continue;
        if (const auto i = of.find(f); i != of.end()) {
            for (auto [from, to] : *i->second.first) if (line >= from && line <= to) s.mark[n] = true;
            for (unsigned at : *i->second.second) if (line == at) s.cut[n] = true;
        }
    }
    s.files = std::move(c.files);
    s.root = c.root, s.since = c.since;
}

bool changed(u32 line) {
    load(); // all files are read before the first one is parsed
    return state().has(line);
}

void function(u32 from, u32 to) {
    load();
    State& s = state();
    bool yours = s.any(from, to);
    for (u32 l = from; l < to && l < s.cut.size() && !yours; ++l) yours = s.cut[l];
    if (yours) s.functions.push_back({from, to});
}

bool in_changed(u32 line) {
    if (changed(line)) return true;
    const auto& all = state().functions;
    return std::any_of(all.begin(), all.end(), [&](const auto& f) { return line >= f.first && line <= f.second; });
}

// ---------------------------------------------------------------- vagabond change

namespace {

// How the build compiles a file, from compile_commands.json
struct Unit { std::string folder, file; std::vector<std::string> flags; };

// Just enough of JSON for that file: a list of objects, whose values are texts or lists of texts
struct Json {
    std::string_view s;
    std::size_t at = 0;
    void space() { while (at < s.size() && (s[at] == ' ' || s[at] == '\n' || s[at] == '\t' || s[at] == '\r' || s[at] == ',' || s[at] == ':')) ++at; }
    bool take(char c) { space(); return at < s.size() && s[at] == c && ++at; }
    std::string word() {
        std::string r;
        if (!take('"')) return r;
        for (; at < s.size() && s[at] != '"'; ++at) {
            if (s[at] != '\\' || at + 1 == s.size()) { r += s[at]; continue; }
            const char c = s[++at];
            if (c == 'u' && at + 4 < s.size()) { r += char(std::strtoul(std::string(s.substr(at + 1, 4)).c_str(), nullptr, 16)); at += 4; }
            else r += c == 'n' ? '\n' : c == 't' ? '\t' : c;
        }
        ++at;
        return r;
    }
};
// The words of a command as a shell reads them
std::vector<std::string> words(std::string_view s) {
    std::vector<std::string> r;
    std::string now;
    bool any = false;
    for (std::size_t i = 0; i < s.size(); ++i) {
        const char c = s[i];
        if (c == ' ' || c == '\t' || c == '\n') { if (any) r.push_back(now); now.clear(), any = false; continue; }
        any = true;
        if (c == '\\' && i + 1 < s.size()) now += s[++i];
        else if (c == '"' || c == '\'') {
            for (++i; i < s.size() && s[i] != c; ++i) {
                if (c == '"' && s[i] == '\\' && i + 1 < s.size() && (s[i + 1] == '"' || s[i + 1] == '\\')) ++i;
                now += s[i];
            }
        } else now += c;
    }
    if (any) r.push_back(now);
    return r;
}
std::string whole_path(const std::string& folder, const std::string& f) {
    const std::string p = f.starts_with("/") ? f : folder + "/" + f, r = text(real_path(p.c_str()));
    return r.empty() ? p : r;
}
std::map<std::string, Unit> units(const std::string& root) {
    std::map<std::string, Unit> r;
    std::string all;
    for (const char* where : {"", "/build", "/out", "/cmake-build-debug", "/cmake-build-release", "/builddir", "/Debug", "/Release"})
        if (all.clear(); hunt::read_file(root + where + "/compile_commands.json", all)) break;
    Json j{all};
    if (!j.take('[')) return r;
    while (j.take('{')) {
        Unit u;
        std::vector<std::string> command;
        while (!j.take('}') && j.at < all.size()) {
            const std::string k = j.word();
            std::vector<std::string> v;
            j.space();
            if (j.take('[')) while (!j.take(']') && j.at < all.size()) v.push_back(j.word());
            else if (j.at < all.size() && all[j.at] == '"') v.push_back(j.word());
            else return r;
            if (v.empty()) continue;
            if (k == "directory") u.folder = v[0];
            else if (k == "file") u.file = v[0];
            else if (k == "arguments") command = v;
            else if (k == "command") command = words(v[0]);
        }
        const std::string path = whole_path(u.folder, u.file);
        // Only what says how to read the file: no compiler, no output, no warnings
        for (std::size_t i = 1; i < command.size(); ++i) {
            const std::string& a = command[i];
            const auto is = [&](std::initializer_list<const char*> l) { return std::any_of(l.begin(), l.end(), [&](const char* x) { return a == x; }); };
            if (is({"-o", "-MF", "-MT", "-MQ"})) { ++i; continue; }
            if (is({"-c", "-S", "-E", "-MD", "-MMD", "-MP", "-M", "-MM", "-pipe", "--"}) || a.starts_with("-W") || (a[0] != '-' && whole_path(u.folder, a) == path)) continue;
            if (is({"-I", "-D", "-U", "-include", "-isystem", "-iquote", "-x", "-imacros"}) && i + 1 < command.size()) { u.flags.push_back(a), u.flags.push_back(command[++i]); continue; }
            if (a.starts_with("-I") || a.starts_with("-D") || a.starts_with("-U") || a.starts_with("-std=") || a.starts_with("-m") || a.starts_with("-include") || a.starts_with("-isystem") || a.starts_with("-iquote") || a.starts_with("-fno-exceptions") || a.starts_with("-O") || a == "-pthread") u.flags.push_back(a);
        }
        r.try_emplace(path, std::move(u));
    }
    return r;
}

int help() {
    std::puts("Usage: vagabond change [--check] [<commit>] [<file>...] [<flags>]\n"
              "  Shows the bugs in the functions that you changed since the last commit.\n\n"
              "  --check     exit with status 1 when there is one\n"
              "  <commit>    since that commit instead, or since you left that branch\n"
              "  <flags>     for the compiler, such as -Iinclude. If there is a compile_commands.json, it has them already\n\n"
              "  To see the same while your program builds, add -fchecked --change to the flags that you compile with.");
    return 0;
}

} // namespace

int main(int argc, char** argv) {
    bool check = false;
    std::string ref = "HEAD";
    std::vector<std::string> only, flags;
    for (int i = 2; i < argc; ++i) {
        const std::string a = argv[i];
        if (a == "--help" || a == "-h") return help();
        if (a == "--check") check = true;
        else if (a == "--") { for (++i; i < argc; ++i) flags.push_back(argv[i]); }
        else if (a[0] == '-') { flags.push_back(a); if ((a == "-I" || a == "-D" || a == "-include" || a == "-isystem" || a == "-x") && i + 1 < argc) flags.push_back(argv[++i]); }
        else if (!::access(a.c_str(), F_OK)) only.push_back(text(real_path(a.c_str())));
        else ref = a;
    }
    const bool color = ::isatty(2);
    const auto paint = [&](const char* c, const std::string& s) { return color ? "\x1b[" + std::string(c) + "m" + s + "\x1b[0m" : s; };
    const auto say = [](const std::string& s) { std::fprintf(stderr, "%s\n", s.c_str()); };
    const auto plural = [](std::size_t n, const char* what) { return std::to_string(n) + " " + what + (n == 1 ? "" : "s"); };
    const change::Changes c = change::changes(only.empty() ? "." : only[0].substr(0, only[0].rfind('/')), ref, only);
    if (!c.why.empty()) { say(paint("1;31", "error: ") + c.why); return 2; }
    const std::string here = text(real_path("."));
    std::vector<std::string> files;
    for (const auto& [p, l] : c.files) if ((!l.empty() || !c.cuts.at(p).empty()) && in_c(StringView(p.data(), p.size())) && !::access(p.c_str(), R_OK)) files.push_back(p);
    if (files.empty()) { say("No line of a C or C++ file has changed" + (ref == "HEAD" ? std::string(" since the last commit") : " since " + ref)); return 0; }

    const std::map<std::string, Unit> build = units(c.root);
    const std::string self = text(real_path("/proc/self/exe"));
    std::size_t bugs = 0, failed = 0;
    for (const std::string& p : files) {
        const auto u = build.find(p);
        const bool header = p.find(".h", p.size() < 4 ? 0 : p.size() - 4) != std::string::npos;
        std::string folder = u == build.end() ? here : u->second.folder;
        std::vector<std::string> a{"sh", "-c", "cd \"$1\" && shift && exec \"$@\"", "sh", folder, self, "--change=" + c.since, "--change-child", "-fchecked", "-Wno-everything", "-Wchecked", "-Wchecked-nomem", "-fsyntax-only", color ? "--color=always" : "--color=never"};
        if (u != build.end()) a.insert(a.end(), u->second.flags.begin(), u->second.flags.end());
        else if (!build.empty() && header) { // a header is read with the flags of a file near it
            const Unit* near = nullptr;
            std::size_t most = 0;
            for (const auto& [q, x] : build) { const std::size_t n = std::size_t(std::mismatch(p.begin(), p.end(), q.begin(), q.end()).first - p.begin()); if (!near || n > most) near = &x, most = n; }
            a[4] = folder = near->folder, a.insert(a.end(), near->flags.begin(), near->flags.end());
        }
        a.insert(a.end(), flags.begin(), flags.end());
        if (std::string s; header && hunt::read_file(p, s)) a.push_back("-x"), a.push_back(hunt::in_cxx(p, s) ? "c++" : "c");
        const std::string base = text(real_path(folder.c_str()));
        a.push_back(p.starts_with(base + "/") ? p.substr(base.size() + 1) : p);
        change::Ran r = change::run(a, {.errors = true});
        // The last line has the number of bugs
        if (const std::size_t k = r.out.rfind('\x01'); k != std::string::npos) bugs += std::strtoul(r.out.c_str() + k + 1, nullptr, 10), r.out.erase(k);
        if (r.status) {
            ++failed;
            const std::string name = p.starts_with(here + "/") ? p.substr(here.size() + 1) : p;
            say(paint("1", name) + ": there may be bugs, but this file does not compile with " + (u == build.end() && flags.empty() ? "no flags. Give me those, such as: vagabond change -Iinclude" : "these flags"));
            say(r.out.substr(0, std::min<std::size_t>(r.out.find("\n\n"), 1500))); // the first message says why
        } else if (!r.out.empty()) say(r.out);
    }
    say(paint("1", "vagabond change: ") + (bugs ? plural(bugs, "bug") : "no bugs") + " in " + plural(files.size(), "changed file") + (failed ? ", but " + std::to_string(failed) + " did not compile" : ""));
    return check && (bugs || failed);
}

} // namespace Ftl::Change
