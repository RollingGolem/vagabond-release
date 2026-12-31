// MIT License, see LICENSE
// AI-assisted (Claude), human review required.

// Which lines did you change? Asks git, for the files on disk as they are now, so a change counts whether it is staged or not, and all of a new file is one.
#pragma once
#include <algorithm>
#include <cerrno>
#include <cstdlib>
#include <functional>
#include <map>
#include <string>
#include <string_view>
#include <utility>
#include <vector>
#if !defined(__wasi__) && !defined(_WIN32)
#include <fcntl.h>
#include <signal.h>
#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

namespace change {

using Lines = std::vector<std::pair<unsigned, unsigned>>; // from .. to, both changed. From 1

struct Ran { int status = -1; std::string out; };
struct How {
    bool errors = false;                 // take what it writes to the standard error, too
    std::vector<std::string> set;        // NAME=value, for its environment
    std::function<bool(std::string_view)> line;        // gets each line at once, in place of `out`. false: that was enough
};
// Runs a program and gives what it writes. Not found: status 127
inline Ran run(const std::vector<std::string>& args, const How& how = {}) {
    Ran r;
#if !defined(__wasi__) && !defined(_WIN32)
    int out[2], in[2];
    if (::pipe2(out, O_CLOEXEC)) return r;
    if (::pipe2(in, O_CLOEXEC)) { ::close(out[0]), ::close(out[1]); return r; }
    std::vector<char*> argv, env;
    for (const std::string& a : args) argv.push_back(const_cast<char*>(a.c_str()));
    for (const std::string& a : how.set) env.push_back(const_cast<char*>(a.c_str()));
    for (char** e = environ; *e; ++e) env.push_back(*e);
    argv.push_back(nullptr), env.push_back(nullptr);
    posix_spawn_file_actions_t to;
    ::posix_spawn_file_actions_init(&to);
    ::posix_spawn_file_actions_adddup2(&to, in[0], 0);
    ::posix_spawn_file_actions_adddup2(&to, out[1], 1);
    if (how.errors) ::posix_spawn_file_actions_adddup2(&to, out[1], 2);
    else ::posix_spawn_file_actions_addopen(&to, 2, "/dev/null", O_WRONLY, 0);
    pid_t pid = -1;
    const int failed = ::posix_spawnp(&pid, argv[0], &to, nullptr, argv.data(), env.data());
    ::posix_spawn_file_actions_destroy(&to);
    ::close(in[0]), ::close(out[1]);
    if (failed) { ::close(in[1]), ::close(out[0]), r.status = 127; return r; }
    ::close(in[1]);
    char b[1 << 14];
    for (ssize_t n; (n = ::read(out[0], b, sizeof b)) != 0;) {
        if (n < 0) { if (errno == EINTR) continue; break; }
        r.out.append(b, std::size_t(n));
        std::size_t from = 0;
        for (std::size_t e; how.line && (e = r.out.find('\n', from)) != std::string::npos; from = e + 1)
            if (!how.line(std::string_view(r.out).substr(from, e - from))) { ::kill(pid, SIGKILL), from = r.out.size(); break; }
        r.out.erase(0, from);
    }
    ::close(out[0]);
    int status = 0;
    while (::waitpid(pid, &status, 0) < 0) if (errno != EINTR) return r;
    r.status = WIFEXITED(status) ? WEXITSTATUS(status) : 128;
#else
    (void)args, (void)how;
#endif
    return r;
}

struct Changes {
    std::string root;                    // of the repository, without a / at the end
    std::string since;                   // the commit that the files are compared with
    std::map<std::string, Lines> files;  // by their whole path
    std::map<std::string, std::vector<unsigned>> cuts; // and the lines after which something is gone, and nothing took its place
    std::string why;                     // there are none because of this
};

inline std::string without_newline(std::string s) { while (!s.empty() && (s.back() == '\n' || s.back() == '\r')) s.pop_back(); return s; }

// The lines that `git diff -U0` shows with a +, and where there are only some with a -
inline void read_diff(std::string_view d, const std::string& root, Changes& c) {
    Lines* now = nullptr;
    std::vector<unsigned>* cuts = nullptr;
    unsigned skip = 0; // lines of the change itself, which may look like anything
    for (std::size_t b = 0; b < d.size();) {
        std::size_t e = d.find('\n', b);
        if (e == d.npos) e = d.size();
        std::string_view l = d.substr(b, e - b);
        b = e + 1;
        if (skip && !l.empty() && (l[0] == '+' || l[0] == '-')) { --skip; continue; }
        if (l.starts_with("+++ ")) {
            l.remove_prefix(4);
            if (!l.empty() && l.back() == '\t') l.remove_suffix(1); // after a name with a space
            now = l.starts_with("b/") ? &c.files[root + std::string(l.substr(1))] : nullptr;
            cuts = now ? &c.cuts[root + std::string(l.substr(1))] : nullptr;
        } else if (l.starts_with("@@ -")) {
            const auto number = [&](std::size_t& i) { unsigned n = 0; for (; i < l.size() && l[i] >= '0' && l[i] <= '9'; ++i) n = n * 10 + unsigned(l[i] - '0'); return n; };
            const auto count = [&](std::size_t& i) { if (i < l.size() && l[i] == ',') return number(++i); return 1u; };
            std::size_t i = 4;
            number(i);
            const unsigned gone = count(i);
            i = l.find('+', i);
            if (i == l.npos) continue;
            const unsigned from = number(++i), fresh = count(i);
            skip = gone + fresh;
            if (now && fresh) now->push_back({from, from + fresh - 1});
            else if (now) cuts->push_back(from);
        }
    }
}

// What is different since the commit `ref`. For another branch: since this one left it. `only`: nothing but these files, by their whole path
inline Changes changes(const std::string& folder, const std::string& ref = "HEAD", const std::vector<std::string>& only = {}) {
    Changes c;
    const auto git = [&](std::vector<std::string> a) {
        a.insert(a.begin(), {"git", "-C", c.root.empty() ? folder : c.root, "-c", "core.quotePath=off"});
        return run(a);
    };
    const Ran top = git({"rev-parse", "--show-toplevel"});
    if (top.status == 127) { c.why = "git is not installed, and it knows what you changed"; return c; }
    if (top.status) { c.why = "this is no git repository, so there is no way to tell what you changed"; return c; }
    c.root = without_newline(top.out);
    c.since = without_newline(git({"rev-parse", "-q", "--verify", ref + "^{commit}"}).out);
    if (c.since.empty()) {
        if (ref != "HEAD") { c.why = "git knows no commit `" + ref + "`"; return c; }
        c.since = without_newline(git({"hash-object", "-t", "tree", "/dev/null"}).out); // no commit yet: all is new
    } else if (ref != "HEAD")
        if (const Ran base = git({"merge-base", c.since, "HEAD"}); !base.status) c.since = without_newline(base.out);
    std::vector<std::string> paths;
    for (const std::string& f : only) if (f.starts_with(c.root + "/")) paths.push_back(f.substr(c.root.size() + 1));
    if (!only.empty() && paths.empty()) return c;
    if (paths.size() > 500) paths.clear();
    std::vector<std::string> diff = {"diff", "-U0", "--no-color", "--no-ext-diff", "--no-renames", "--src-prefix=a/", "--dst-prefix=b/", c.since, "--"};
    std::vector<std::string> fresh = {"ls-files", "-z", "--others", "--exclude-standard", "--"};
    for (const std::string& p : paths) diff.push_back(":(literal)" + p), fresh.push_back(":(literal)" + p);
    read_diff(git(diff).out, c.root, c);
    const std::string names = git(fresh).out;
    for (std::size_t b = 0; b < names.size();) {
        const std::size_t e = std::min(names.find('\0', b), names.size());
        c.files[c.root + "/" + names.substr(b, e - b)] = {{1, ~0u}};
        b = e + 1;
    }
    return c;
}

} // namespace change
