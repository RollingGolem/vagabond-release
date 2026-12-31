// MIT License, see LICENSE
// Copyright (c) 2026 Rysana, Inc.
//
// -fincremental: a program is compiled file by file, and the machine code of each file (a piece, driver/pieces.cpp) is kept
// in the build cache, or with `-c` in its object. After an edit only the files that it touches are compiled again, and all the
// pieces are joined. What the files use of the C library is a piece, too, always from the cache. A program that needs more than
// this gets the usual compile of the whole program: objects keep their text for it.

#if defined(FTL_PIECES)
#include <sys/mman.h>

struct UnitRules;
struct PieceJob {
    enum What : u8 {
        Source,
        Object,         // the text in an object, whose own piece does not fit
        Library,        // what the files use of the C library
        Uncaught,       // what a C file calls when nobody caught an exception
    } what = Source;
    const char* file = nullptr;                             // Source, Object
    StringView unit;                                        // Object: the text
    const UnitRules* rules = nullptr;                       // Object: how it was compiled
    bool throws = false;                                    // SeparateUnit::throws
    bool alone = false;                                     // SeparateUnit::alone
    Options::Lang lang = Options::Lang::C;
    Ftl::Hash128 key;
    Ftl::BuildCache::Result result;
    bool ready = false;
    pid_t pid = -1;
    int out = -1;
    u64 size = 0;
};

// The program starts here. The files' `main` is __ftl_unit_main (write_piece names it that way).
constexpr StringView start_piece = "int __ftl_unit_main(int, char**, char**);\n"
                                   "extern void (*__ftl_unit_inits[])(void);\n"
                                   "int main(int c, char** v, char** e) {\n"
                                   "    for (void (**f)(void) = __ftl_unit_inits; *f; ++f) (*f)();\n"
                                   "    return __ftl_unit_main(c, v, e);\n"
                                   "}\n";
constexpr StringView uncaught_piece = "#include <exception>\nextern \"C\" void __ftl_unit_uncaught() { std::terminate(); }\n";

static bool pieces_explain() {
    const char* w = std::getenv("FTLC_PIECES");
    return w && std::strcmp(w, "explain") == 0;
}
static bool no_pieces(StringView why) {
    if (pieces_explain()) std::fprintf(stderr, "%s: -fincremental compiles the whole program: %.*s\n", product, int(why.size()), why.data());
    return false;
}

// An object has the piece after the identity of the compiler that made it, because pieces of two compilers may not fit
constexpr usize build_id_size = 32;
static String object_build_id;
static String piece_in_object() { return object_build_id + Ftl::Pieces::result; }

// How an object was compiled
struct UnitRules {
    int opt_level = 0;
    u64 isa = 0;
    LinkFlags link;
    String sanitize, floats;                        // fields of the unit, as serialize_unit writes them

    // Files with the same rules work together, whatever else differs
    [[nodiscard]] bool fits(const UnitRules& o) const {
        for (bool LinkFlags::*f : {&LinkFlags::unsigned_char, &LinkFlags::ssp, &LinkFlags::ssp_strong, &LinkFlags::ssp_all,
                                   &LinkFlags::hardened, &LinkFlags::pie, &LinkFlags::checked})
            if (link.*f != o.link.*f) return false;
        return same_checks(sanitize, o.sanitize) && floats == o.floats;
    }
    // The last character says what C++20 allows a shift to do. That is a matter of each file
    static bool same_checks(StringView a, StringView b) {
        return a.empty() == b.empty() && a.substr(0, a.size() - !a.empty()) == b.substr(0, b.size() - !b.empty());
    }
};

// Runs in a process of its own
[[noreturn]] static void make_piece(const Options& all, PieceJob& job, const Vec<String>& wants, const Ftl::BuildCache::Config& cfg) {
    using namespace Ftl;
    Options o = all;
    separate.kind = job.what == PieceJob::Library ? SeparateUnit::Runtime : SeparateUnit::File;
    if (job.file) separate.file = job.file;
    separate.wants = wants, separate.throws = job.throws, separate.alone = job.alone;
    if (!pieces_explain())
        if (int null = ::open("/dev/null", O_WRONLY | O_CLOEXEC); null >= 0) dup2(null, 2);
    if (!job.file) {
        String text;
        if (job.what == PieceJob::Library) {
            // Only the parts of the library that the text names are loaded, so it names them, in a macro that nothing uses
            text = "#define __ftl_unit_wants";
            for (const String& n : wants)
                if (n != separate_long_double) text += ' ', text += n.starts_with('?') ? n.substr(1) : n;
            text += '\n';
        }
        text += job.what == PieceJob::Library ? start_piece : uncaught_piece;
        int fd = int(syscall(SYS_memfd_create, "start", 0u));
        if (fd < 0 || write(fd, text.data(), text.size()) != ssize_t(text.size()) || lseek(fd, 0, SEEK_SET) != 0 || dup2(fd, 0) != 0)
            _exit(1);
        o.predefs.clear();
    }
    o.inputs = {job.file ? job.file : "-"}, o.input_langs = {job.lang}, o.input = o.inputs[0];
    Track::Recorder rec;
    BuildCache::Result r;
    Track::recorder = &rec;
    diag_capture(&r.err);
    int status;
    if (job.what == PieceJob::Object) {
        Vec<Unit> unit(1);
        if (!deserialize_unit(job.unit, unit[0])) _exit(1);
        o.opt_level = job.rules->opt_level, o.link = job.rules->link, o.level_given = true;
        status = compile(o, &unit, nullptr);
    } else {
        status = compile(o, nullptr, nullptr);
    }
    diag_capture(nullptr);
    Track::recorder = nullptr;
    if (status != 0) _exit(1);
    r.outputs.push_back({'o', {}, std::move(Pieces::result), {}});
    if (!job.file) rec.entries.clear(), rec.uncacheable = nullptr;
    String bytes = BuildCache::encode(r);
    if (ftruncate(job.out, i64(bytes.size())) != 0) _exit(1);
    for (usize at = 0; at < bytes.size();) {
        ssize_t w = pwrite(job.out, bytes.data() + at, bytes.size() - at, i64(at));
        if (w <= 0) _exit(1);
        at += usize(w);
    }
    if (cfg.enabled && !rec.uncacheable) BuildCache::store(cfg, job.key, std::move(rec.entries), r);
    _exit(0);
}

static bool make_pieces(const Options& opt, const Vec<PieceJob*>& todo, const Vec<String>& wants, const Ftl::BuildCache::Config& cfg) {
    using namespace Ftl;
    if (todo.empty()) return true;
    const usize width = min<usize>(todo.size(), usize(process_jobs())), n_cores = usize(jobs());
    usize next = 0, running = 0;
    // The files share the cores: one for each that is being compiled, and those that are left help with the largest ones
    void* shared = mmap(nullptr, sizeof(SharedCores), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    SharedCores* cores = shared == MAP_FAILED ? nullptr : new (shared) SharedCores{width < n_cores ? int(n_cores - width) : 0};
    bool ok = true;
    while ((ok && next < todo.size()) || running) {
        if (ok && next < todo.size() && running < width) {
            PieceJob& job = *todo[next++];
            job.out = int(syscall(SYS_memfd_create, "piece", 1u));
            if (job.out < 0) {
                ok = false;
                continue;
            }
            job.pid = Run::fork_child();
            if (job.pid == 0) {
                if (cores) share_cores(cores);
                else set_jobs(int(max<usize>(1, n_cores / width)));
                make_piece(opt, job, wants, cfg);
            }
            ++running;
            continue;
        }
        int ws = 0;
        pid_t p = waitpid(-1, &ws, 0);
        if (p < 0 && errno == EINTR) continue;
        if (p < 0) return false;
        auto it = find_if(todo, [&](const PieceJob* j) { return j->pid == p; });
        if (it == todo.end()) continue;
        PieceJob& job = **it;
        --running, job.pid = -1;
        if (cores && next == todo.size() && running < n_cores) ++cores->free;
        if (Run::exit_status(ws) != 0 && ok) {
            ok = false;
            for (const PieceJob* j : todo)
                if (j->pid > 0) kill(j->pid, SIGKILL);
        }
        if (ok) {
            String bytes;
            ok = lseek(job.out, 0, SEEK_SET) == 0 && read_fd(job.out, bytes) && BuildCache::decode(bytes, job.result);
            job.ready = ok;
        }
        close(job.out);
        job.out = -1;
    }
    if (cores) munmap(shared, sizeof(SharedCores));
    return ok;
}

// Whether pieces can do what the command asks for
static bool pieces_know(const Options& o) {
    using namespace Ftl;
    if (o.assembly || o.preprocess || o.syntax_only || o.emit_ir || o.reactor) return no_pieces("the output is not a program");
    if (o.link.pie || (o.deps && !o.compile_only) || o.time_phases || o.time_json || o.plugin_trace
        || o.fix != FixMode::Off || o.pgo != Options::Pgo::None || !o.pgo_train.empty() || !o.facts.empty() || !o.plugin_out.empty()
        || !o.exports.empty() || !uncached_variable().empty())
        return no_pieces("an option that it does not know");
    if (o.link.glibc_bridge) return no_pieces("it opens shared libraries (-fdlopen)");
    if (o.inputs.empty()) return no_pieces("no input");
    for (usize k = 0; k < o.inputs.size(); ++k)
        if (const auto lang = input_lang(o, o.inputs[k], k); !is_object_path(o.inputs[k])
                && (StringView(o.inputs[k]) == "-" || (lang != Options::Lang::C && lang != Options::Lang::Cxx)))
            return no_pieces("an input that is not a C or C++ file");
    return true;
}

// What the pieces depend on besides their sources
static bool piece_key(const Options& o, int argc, char** argv, const Ftl::BuildCache::Config& cfg, Ftl::Hasher& h) {
    using namespace Ftl;
    String id = BuildCache::build_id(cfg), cwd = current_dir();
    if (id.empty() || cwd.empty()) return no_pieces("no cache folder");
    h.field("ftlc piece 3").field(id).field(target_name()).field(cwd);
    h.add_u64(diag_color());
    for (const Plugin::Plugin* p : Plugin::all()) h.field(p->name);
    for (int i = 1; i < argc; ++i) {
        StringView a(argv[i]);
        if (a.starts_with("--cache") || contains(o.inputs, argv[i])) continue;
        if ((a == "-j" || a == "-o") && i + 1 < argc) {
            ++i;
            continue;
        }
        if ((a.starts_with("-j") || a.starts_with("-o")) && a.size() > 2) continue;
        h.field(a);
        if (a.starts_with("-m") && a.ends_with("=native")) h.add_u64(isa_native());
    }
    if (const char* sde = std::getenv("SOURCE_DATE_EPOCH")) h.field("SOURCE_DATE_EPOCH"), h.field(sde);
    return true;
}

static UnitRules rules_of(const Options& o) {
    return {o.opt_level, o.isa, o.link, sanitize_field(), float_field(i8(o.x87_long_double), o.zmm)};
}

struct ProgramFile {
    PieceJob job;                                   // a source: its piece is made here
    Ftl::Pieces::Piece piece;
    String copy, unit_copy;                         // of an archive's member
    UnitRules rules;
    bool object = false, member = false;

    [[nodiscard]] bool cxx() const { return object ? (piece.h.is & Ftl::Pieces::Header::Cxx) != 0 : job.lang == Options::Lang::Cxx; }
};

// False: a file that has no piece of this compiler
static bool read_pieces(const String& path, String& bytes, StringView id, Vec<ProgramFile>& files) {
    using namespace Ftl;
    bytes = read_file(path.c_str());
    const bool archive = StringView(bytes).starts_with("!<");
    bool ok = true;
    each_object(path.c_str(), bytes, [&](StringView o, const String&) {
        if (!ok) return;
        StringView section = Backend::object_piece_section(o);
        ok = section.size() > build_id_size && section.starts_with(id);
        if (!ok) return;
        files.emplace_back();
        ProgramFile& f = files.back();
        f.object = true, f.member = archive;
        section.remove_prefix(build_id_size);
        if (archive) f.copy = String(section), section = f.copy;
        ok = Pieces::open(section, f.piece);
        f.job.what = PieceJob::Object, f.job.unit = Backend::object_unit_section(o);
        if (archive && !f.cxx()) f.unit_copy = String(f.job.unit), f.job.unit = f.unit_copy;
        ok = ok && unit_fields(Backend::object_unit_section(o), [&](StringView key, StringView v) {
            if (key == "opt") f.rules.opt_level = std::atoi(String(v).c_str());
            else if (key == "isa") f.rules.isa = std::strtoull(String(v).c_str(), nullptr, 10);
            else if (key == "san") f.rules.sanitize = String(v);
            else if (key == "mode") f.rules.floats = String(v.substr(v.size() - min<usize>(v.size(), 2)));
            else if (auto l = std::ranges::find(link_flag_fields, key, &LinkFlagField::key); l != std::end(link_flag_fields))
                f.rules.link.*l->flag = (v == "1") != l->inverted;
        });
    });
    return ok;
}

// Of an archive only the objects that define a name which nothing before them does
static void leave_unused_members(Vec<ProgramFile>& files) {
    using namespace Ftl;
    if (none_of(files, &ProgramFile::member)) return;
    UnorderedMap<StringView, u32> member;           // the first one that defines the name
    UnorderedSet<StringView> defined;
    Vec<StringView> missing;
    Vec<u8> taken(files.size());
    auto take = [&](usize k) {
        taken[k] = 1;
        const Pieces::Piece& p = files[k].piece;
        for (const Pieces::Symbol& s : p.symbols)
            if (s.section != Pieces::Name) defined.insert(p.name(s));
        for (const Pieces::Symbol& s : p.symbols)
            if (s.section == Pieces::Name && !(s.is & Pieces::Symbol::Weak)) missing.push_back(p.name(s));
    };
    for (u32 k = 0; k < files.size(); ++k) {
        if (!files[k].member) {
            take(k);
            continue;
        }
        const Pieces::Piece& p = files[k].piece;
        for (const Pieces::Symbol& s : p.symbols)
            if (s.section != Pieces::Name) member.try_emplace(p.name(s), k);
    }
    missing.push_back("main");
    for (const String& w : link_want) missing.push_back(w);
    while (!missing.empty()) {
        StringView n = missing.back();
        missing.pop_back();
        if (defined.contains(n)) continue;
        if (auto it = member.find(n); it != member.end() && !taken[it->second]) take(it->second);
    }
    usize to = 0;
    for (usize k = 0; k < files.size(); ++k)
        if (taken[k]) {
            if (to != k) files[to] = std::move(files[k]);
            ++to;
        }
    files.resize(to);
}

// The exit status, or -1 when the program has to be compiled as a whole
static int build_in_pieces(const Options& opt, int argc, char** argv, const Ftl::BuildCache::Config& cfg) {
    using namespace Ftl;
    const bool asked = opt.incremental == Options::Tri::On;
    if (opt.compile_only || opt.incremental == Options::Tri::Off || (!asked && none_of(opt.inputs, is_object_path))) return -1;
    static_cast<void>(diag_color());
    auto no = [](StringView why) { return no_pieces(why) ? 0 : -1; };
    if (asked ? !pieces_know(opt) : opt.link.glibc_bridge) return -1;
    String id = BuildCache::build_id(cfg);
    if (id.size() != build_id_size) return no("no identity of this compiler");

    // The files of the program, in the order of the command
    Vec<ProgramFile> files;
    Vec<String> contents(opt.inputs.size() + opt.libs.size());
    usize read = 0;
    StringSet archives;
    auto take = [&](const String& path) {
        return (path.ends_with(".a") && !archives.insert(canonical_path(path)).second) || read_pieces(path, contents[read++], id, files);
    };
    for (usize k = 0; k <= opt.inputs.size(); ++k) {
        for (const auto& [at, name] : opt.libs) {
            if (at != k) continue;
            String found;
            for (const String& dir : opt.lib_dirs)
                if (String p = dir + "/" + (name.starts_with(':') ? name.substr(1) : "lib" + name + ".a"); found.empty() && file_exists(p)) found = p;
            if (found.empty() == !runtime_library(name)) return no("a library");
            if (!found.empty() && !take(found)) return no("a library without machine code from this compiler");
        }
        if (k == opt.inputs.size()) break;
        if (is_object_path(opt.inputs[k])) {
            if (!take(opt.inputs[k])) return no("an object without machine code from this compiler");
            continue;
        }
        if (!asked) return -1;
        files.emplace_back();
        files.back().job.file = opt.inputs[k], files.back().job.lang = input_lang(opt, opt.inputs[k], k);
    }
    if (!asked && !pieces_know(opt)) return -1;

    // The library's piece fits all of them
    Options lib = opt;
    const UnitRules command = rules_of(opt), *first = nullptr;
    bool sources = false;
    for (const ProgramFile& f : files) {
        const UnitRules& r = f.object ? f.rules : command;
        sources |= !f.object;
        if (!first) first = &r, lib.isa = r.isa;
        if (!r.fits(*first)) return no("files that were compiled with different options");
        lib.isa &= r.isa;
        if (!opt.level_given) lib.opt_level = max(lib.opt_level, r.opt_level);
        for (const LinkFlagField& l : link_flag_fields)
            if (r.link.*l.flag != LinkFlags{}.*l.flag) lib.link.*l.flag = r.link.*l.flag;
    }
    if (!first) return no("no input");
    if (!sources) {
        UnitRules both = *first;
        both.link = lib.link;
        if (!both.fits(*first) || (!command.sanitize.empty() && !UnitRules::same_checks(command.sanitize, first->sanitize)))
            return no("an option that the objects were not compiled with");
        read_sanitize(first->sanitize);
        lib.x87_long_double = static_cast<Options::Tri>(first->floats.empty() ? 0 : first->floats[0] - '0');
        lib.zmm = first->floats.ends_with('1');
    }

    Hasher flags;
    if (!piece_key(opt, argc, argv, cfg, flags)) return -1;
    Vec<PieceJob*> todo;
    BuildCache::Seen seen;
    auto open = [](const PieceJob& j, Pieces::Piece& p) { return j.result.outputs.size() == 1 && Pieces::open(j.result.outputs[0].bytes, p); };
    auto known = [&](PieceJob& j, Hasher h) {
        j.key = h.finish();
        return j.ready = cfg.enabled && BuildCache::lookup(cfg, j.key, j.result, &seen);
    };
    const bool cxx = any_of(files, [](const ProgramFile& f) { return f.cxx(); });
    for (ProgramFile& f : files) {
        if (f.object) continue;
        PieceJob& j = f.job;
        j.throws = cxx && !f.cxx(), j.alone = opt.link.checked && files.size() == 1;
        if (known(j, Hasher(flags).field(j.file).add_u64(u64(j.lang)).add_u64(j.throws).add_u64(j.alone))) continue;
        struct stat st;
        if (stat(j.file, &st) != 0) return no("a file is missing");
        j.size = u64(st.st_size);
        todo.push_back(&j);
    }
    stable_sort(todo, [](const PieceJob* a, const PieceJob* b) { return a->size > b->size; });
    if (!make_pieces(opt, todo, {}, cfg)) return no("a file did not compile by itself");
    for (ProgramFile& f : files)
        if (!f.object && !open(f.job, f.piece)) return no("a damaged piece");
    leave_unused_members(files);

    // When a C file was compiled, nobody knew that the program has C++ files, too, whose exceptions can pass through it
    todo.clear();
    for (ProgramFile& f : files) {
        PieceJob& j = f.job;
        if (!cxx || !f.object || f.piece.h.is) continue;
        j.throws = true, j.file = "-", j.size = j.unit.size(), j.rules = &f.rules;
        if (!known(j, Hasher(flags).field("through").field(j.unit))) todo.push_back(&j);
    }
    stable_sort(todo, [](const PieceJob* a, const PieceJob* b) { return a->size > b->size; });
    if (!make_pieces(opt, todo, {}, cfg)) return no("a C file did not compile by itself");
    for (ProgramFile& f : files)
        if (f.object && f.job.throws && !open(f.job, f.piece)) return no("a damaged piece");

    PieceJob library{.what = PieceJob::Library}, uncaught{.what = PieceJob::Uncaught, .lang = Options::Lang::Cxx};
    Vec<Pieces::Piece> pieces;
    for (const ProgramFile& f : files) pieces.push_back(f.piece);
    Hasher of_library = flags;
    of_library.add_u64(u64(lib.opt_level)).add_u64(lib.isa).field(first->sanitize).field(first->floats);
    for (const LinkFlagField& l : link_flag_fields) of_library.add_u64(lib.link.*l.flag);
    Vec<String> names = Pieces::wants(pieces);
    if (contains(names, separate_uncaught)) {
        if (!known(uncaught, Hasher(of_library).field(uncaught_piece)) && !make_pieces(lib, {&uncaught}, {}, cfg))
            return no("the end of a program with an exception did not compile");
        if (!open(uncaught, pieces.emplace_back())) return no("a damaged piece");
        names = Pieces::wants(pieces);
    }
    Hasher h = of_library;
    for (const String& n : names) h.field(n);
    if (!known(library, h) && !make_pieces(lib, {&library}, names, cfg)) return no("the C library's piece did not compile");
    pieces.insert(pieces.begin(), Pieces::Piece{});
    if (!open(library, pieces[0])) return no("a damaged piece");
    if (String why = Pieces::join(pieces, opt.output.c_str()); !why.empty()) return no(why);
    for (const ProgramFile& f : files)
        if (!f.object) std::fwrite(f.job.result.err.data(), 1, f.job.result.err.size(), stderr);
    return 0;
}

// `-c`: the objects get the machine code of their files, too, when `work` can make it. That is tried in a process of its own.
// False: they need the usual work
template <class Work>
static bool objects_in_pieces(const Options& opt, const Ftl::BuildCache::Config& cfg, Work&& work) {
    using namespace Ftl;
    if (!pieces_know(opt)) return false;
    object_build_id = BuildCache::build_id(cfg);
    if (object_build_id.size() != build_id_size) return no_pieces("no identity of this compiler");
    static_cast<void>(diag_color());
    int said = int(syscall(SYS_memfd_create, "messages", 1u));
    if (said < 0) return false;
    pid_t pid = Run::fork_child();
    if (pid == 0) {
        dup2(said, 2);
        separate.kind = SeparateUnit::File;
        separate.file = opt.input;
        std::exit(work());
    }
    int ws = 0;
    while (waitpid(pid, &ws, 0) < 0)
        if (errno != EINTR) return false;
    const bool ok = Run::exit_status(ws) == 0;
    String text;
    if ((ok || pieces_explain()) && lseek(said, 0, SEEK_SET) == 0 && read_fd(said, text)) std::fwrite(text.data(), 1, text.size(), stderr);
    close(said);
    return ok;
}
#else
static int build_in_pieces(const Options&, int, char**, const Ftl::BuildCache::Config&) { return -1; }
template <class Work> static bool objects_in_pieces(const Options&, const Ftl::BuildCache::Config&, Work&&) { return false; }
#endif
