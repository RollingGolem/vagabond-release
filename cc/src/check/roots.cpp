// Where the checker starts: at main, then at the functions that no other one here calls, and then at those that nobody
// has visited by then. What it sees from one of these roots does not depend on the others, and is put together in their
// order. So the reports are the same on every machine, however many processes share the work.

#include "check/exec.h"

namespace Ftl::Check {

constexpr long most_steps = 12000000;  // from all roots

// What was seen from the next root
void Seen::add(Seen&& o) {
    for (Finding& f : o.found)
        if (told.insert(f.key()).second) found.push_back(std::move(f));
    for (const auto& [s, k] : o.facts.conds) facts.conds[s] |= k;
    facts.passwords.insert(facts.passwords.end(), o.facts.passwords.begin(), o.facts.passwords.end());
    Vec<const void*> sites(o.facts.defs.size());
    for (const auto& [site, k] : o.def_of) sites[k] = site;
    for (usize k = 1; k < sites.size(); ++k) {
        Def& d = o.facts.defs[k];
        if (facts.defs.empty()) facts.defs.emplace_back();
        if (auto [it, first] = def_of.try_emplace(sites[k], u32(facts.defs.size())); first) {
            facts.defs.push_back(std::move(d));
        } else {
            Def& p = facts.defs[it->second];
            p.used |= d.used;
            if (d.over && !p.over) p.over = true, p.over_at = d.over_at;
        }
    }
    facts.apart.insert(o.facts.apart.begin(), o.facts.apart.end());
    for (const Kept& k : o.kept)
        if (std::none_of(kept.begin(), kept.end(), [&](const Kept& p) { return place(p.made) == place(k.made); })) kept.push_back(k);
    for (const auto& [e, used] : o.served) served[e] |= used;
    keys_idle.insert(keys_idle.end(), o.keys_idle.begin(), o.keys_idle.end());
    keys_used.insert(o.keys_used.begin(), o.keys_used.end());
    for (const Signal& s : o.signals) set_handler(s);
    for (Race& r : o.races)
        if (raced.insert(r.key()).second) races.push_back(std::move(r));
    given_back.insert(o.given_back.begin(), o.given_back.end());
    for (const Func* f : o.unfinished) visited.erase(f);
    visited.insert(o.visited.begin(), o.visited.end());
    steps += o.steps, ways += o.ways;
}

void Seen::set_handler(const Signal& s) {
    auto it = std::find_if(signals.begin(), signals.end(), [&](const Signal& o) { return o.f == s.f; });
    if (it == signals.end()) signals.push_back(s);
    else if (it->crash && !s.crash) *it = s;
}

// All that can be seen from there
void Exec::follow(const Func* root) {
    static_cast<Seen&>(*this) = Seen();
    run_entry(root);
    for (SrcLoc at : still_locked)
        if (let_go.contains(place(at))) report(667, at, "this lock is still locked when the function returns early, and released when it does not");
}

// There was no time to follow every way from there. So nobody knows either all that happens in what may be called there
void Exec::followed_partly(Vec<const Func*> work) {
    for (usize k = 0; k < work.size(); ++k) {
        if (!work[k]->body || !facts.partly.insert(work[k]).second) continue;
        each_expr(work[k]->body, [&](const Expr* e) {
            const Func* g = nullptr;
            if (e->kind == ExprKind::Call || e->kind == ExprKind::FuncRef) g = e->fn;
            else if (e->kind == ExprKind::Int && e->ty->is_ptr() && e->ival) g = func_of(Val::num(e->ival));
            else if (e->kind == ExprKind::Var && e->var->global) facts.touched.insert(e->var), g = func_behind(e->var);
            if (e->kind == ExprKind::Call) served.erase(e), keys_used.insert(place(e->loc));
            while (g && g->link) g = g->link;
            if (g) work.push_back(g);
        });
    }
}

// What only shows when all roots are done
void Exec::settle() {
    for (const Kept& k : kept) {
        if (given_back.contains(place(k.made)) || facts.touched.contains(k.in)) continue;
        String n(interner().name(k.in->name));
        n = n.substr(0, n.find('.'));
        if (k.how) hint(775, k.made, String("nothing ever closes what '") + k.how + "' opens here: '" + n + "' still has it when the program ends");
        else hint(401, k.made, "nothing ever gives this memory back: '" + n + "' still points to it when the program ends");
    }
    for (const auto& [e, used] : served)
        if (!used) hint(510, e->loc, "the program waits for a connection here and then does nothing with it: why does it listen at all?");
    for (SrcLoc at : keys_idle)
        if (keys_used.insert(place(at)).second) report(325, at, "nothing is ever encrypted or decrypted with the key that is made here: is a step missing?");
    std::erase_if(found, [&](const Finding& f) { return f.sort == Finding::Nomem && told.contains(Finding::key(f.cwe, f.at)); });  // it goes wrong with memory, too
}

// ---- several processes ---------------------------------------------------------------------------------------------

// Takes what was seen from one process to another. Both have the program at the same addresses
struct Wire {
    String bytes;
    usize at = 0;
    bool reads = false;

    template <class T>
    void operator()(T& v) requires std::is_trivially_copyable_v<T> {
        if (reads) std::memcpy(&v, bytes.data() + at, sizeof v), at += sizeof v;
        else bytes.append(reinterpret_cast<const char*>(&v), sizeof v);
    }
    usize size(usize n) { return (*this)(n), n; }
    void operator()(String& s) {
        usize n = size(s.size());
        if (reads) s.assign(bytes, at, n), at += n;
        else bytes.append(s);
    }
    template <class T>
    void operator()(Vec<T>& all) {
        all.resize(size(all.size()));
        for (T& x : all) (*this)(x);
    }
    template <class T>
    void operator()(UnorderedSet<T>& all) {
        usize n = size(all.size());
        if (!reads)
            for (T x : all) (*this)(x);
        else
            for (T x; n; --n) (*this)(x), all.insert(x);
    }
    template <class K, class V>
    void operator()(UnorderedMap<K, V>& all) {
        usize n = size(all.size());
        if (!reads)
            for (Pair<K, V> x : all) (*this)(x.first), (*this)(x.second);
        else
            for (Pair<K, V> x; n; --n) (*this)(x.first), (*this)(x.second), all.insert(x);
    }
    void operator()(Pair<SrcLoc, String>& n) { (*this)(n.first), (*this)(n.second); }
    // One that is new has to be here, or the names are too few. What is new in Seen or Facts has to be in Seen::add as well
    void operator()(Finding& f) {
        auto& [cwe, sort, loc, text, notes] = f;
        all(cwe, sort, loc, text, notes);
    }
    void operator()(Seen::Race& r) {
        auto& [f, handler, part] = r;
        all(f, handler, part);
    }
    void operator()(Def& d) {
        auto& [kind, used, over, f, var, loc, over_at, name] = d;
        all(kind, used, over, f, var, loc, over_at, name);
    }
    void operator()(Seen& s) {
        [[maybe_unused]] auto& [facts, def_of, open, served, kept, given_back, still_locked, let_go, keys_idle, keys_used, signals, races, raced, found, told, visited, unfinished, steps, max_steps, exhausted, ways, steps0, more0, ways0] = s;
        [[maybe_unused]] auto& [conds, defs, apart, passwords, complete, partly, touched] = facts;
        all(found, signals, races, given_back, visited, unfinished, steps, ways, steps0, more0, conds, passwords, complete, defs, def_of, apart, kept, served, keys_idle, keys_used);
    }
    template <class... T>
    void all(T&... x) { ((*this)(x), ...); }
};

// Looks at the roots. With more than one core that is the work of several copies of this process: the checker writes into
// what it looks at, so threads would be in each other's way
class Team {
   public:
    // callers: the roots that call a root, by their numbers
    Team(Exec& x, const Vec<const Func*>& roots, const Vec<Vec<u32>>& callers) : x_(x), roots_(roots), callers_(callers), state_(roots.size(), Waiting) {}
    ~Team() {
        while (!members_.empty()) dismiss(0);
        Ftl::lend_cores(taken_);
    }
    Team(const Team&) = delete;
    Team& operator=(const Team&) = delete;

    // What was seen from root k. All before it are done, and took that many steps
    Seen seen(usize k, long steps) {
        steps_ = steps;
        for (;;) {
            if (state_[k] == Here) return state_[k] = Done, x_.follow(roots_[k]), std::move(x_);
            if (auto it = here_.find(k); it != here_.end()) {
                Seen s = std::move(it->second);
                here_.erase(it);
                return s;
            }
            grow(k);
            if (members_.empty()) return x_.follow(roots_[k]), std::move(x_);
            hand_out(k);
            receive();
        }
    }

   private:
    enum State : u8 { Waiting, Given, Done, Here };  // Here: it is left to this process
    struct Member {
        Copy copy;
        Vec<u32> work;  // the roots that it has not answered yet
        String in;      // what has arrived of the next answer
    };
    struct Head {
        u32 root;
        usize size;
    };

    // One for each core that nobody uses, and one for that of this process, which only waits for them
    void grow(usize done) {
        const usize most = min((roots_.size() - done) / 4, usize(Ftl::jobs())), n = members_.size();
        if (most < 2 || n >= most) return;
        int more = Ftl::take_cores(int(most - max<usize>(n, 1)));
        taken_ += more;
        for (more += more && !n; more; --more) {
            Member m;
            if (!m.copy.start([&](int fd) {
                    for (const Member& o : members_) ::close(o.copy.fd);
                    work(fd);
                })) break;
            members_.push_back(std::move(m));
        }
    }

    // In one of the copies
    void work(int fd) {
        for (u32 k; Copy::get(fd, &k, sizeof k);) {
            x_.follow(roots_[k]);
            Wire w;
            Head h{k, 0};
            w(h), w(static_cast<Seen&>(x_));
            h.size = w.bytes.size() - sizeof h;
            std::memcpy(w.bytes.data(), &h, sizeof h);
            if (!Copy::put(fd, w.bytes)) return;
        }
    }

    // Each gets a second root before it is done with the first, so that it does not have to wait for it
    void hand_out(usize from) {
        for (usize had = 0; had < 2; ++had)
            for (Member& m : members_) {
                if (m.work.size() != had) continue;
                const usize k = next(from, !had);
                if (k == roots_.size()) return;
                const u32 n = u32(k);
                if (!Copy::put(m.copy.fd, StringView(reinterpret_cast<const char*>(&n), sizeof n))) continue;  // it is gone, see receive
                m.work.push_back(n), state_[k] = Given;
            }
    }

    // The next root that nobody has. When one that calls it is at work, it will most likely be visited from there: then
    // others come first, as long as there will be steps left for them
    usize next(usize from, bool idle) const {
        const long usual = did_ ? did_steps_ / did_ : 0;
        usize other = roots_.size();
        long steps = steps_;
        for (usize k = from; k < roots_.size() && (k == from || steps < most_steps); ++k) {
            if (state_[k] == Done) {
                if (auto it = here_.find(k); it != here_.end()) steps += it->second.steps;
                continue;
            }
            if (k != from && visited_.contains(roots_[k])) continue;
            steps += usual;
            if (state_[k] == Given || state_[k] == Here) continue;
            if (k == from || std::none_of(callers_[k].begin(), callers_[k].end(), [&](u32 c) { return c < k && state_[c] != Done && !visited_.contains(roots_[c]); })) return k;
            if (idle && other == roots_.size()) other = k;
        }
        return other;
    }

    void receive() {
        Vec<int> fds;
        for (const Member& m : members_) fds.push_back(m.copy.fd);
        const Vec<bool> any = Copy::wait(fds);
        for (usize k = any.size(); k-- > 0;) {
            if (!any[k]) continue;
            Member& m = members_[k];
            if (!Copy::get_some(m.copy.fd, m.in)) {
                // what one of them broke at breaks the next one, too
                const Vec<u32> work = m.work;
                dismiss(k);
                if (!work.empty()) state_[work[0]] = Here;
                continue;
            }
            for (Head h; m.in.size() >= sizeof h;) {
                std::memcpy(&h, m.in.data(), sizeof h);
                if (m.in.size() < sizeof h + h.size) break;
                Wire w{std::move(m.in), sizeof h, true};
                Seen& s = here_[h.root];
                w(s);
                m.in = w.bytes.substr(w.at);
                m.work.erase(m.work.begin());
                state_[h.root] = Done;
                visited_.insert(s.visited.begin(), s.visited.end());
                did_steps_ += s.steps, ++did_;
            }
        }
    }

    // What it has not answered is work for the others
    void dismiss(usize k) {
        for (u32 r : members_[k].work) state_[r] = Waiting;
        members_[k].copy.stop();
        members_.erase(members_.begin() + isize(k));
    }

    Exec& x_;
    const Vec<const Func*>& roots_;
    const Vec<Vec<u32>>& callers_;
    Vec<State> state_;
    Vec<Member> members_;
    int taken_ = 0;  // cores
    UnorderedMap<usize, Seen> here_;
    UnorderedSet<const Func*> visited_;
    long steps_ = 0, did_steps_ = 0, did_ = 0;
};

// ---- all of it -----------------------------------------------------------------------------------------------------

void Exec::run(Vec<Finding>& out, Facts& out_facts) {
#ifdef FTL_CHECK_DUMP
    auto now = [] { return f64(std::chrono::steady_clock::now().time_since_epoch().count()) / 1e6; };
    const f64 began = now();
    const char* stat = std::getenv("VSTAT");
#endif
    // What a function calls is looked at with the values that it gets there. Those that only this file can call come last:
    // the others show what they are called with
    Vec<const Func*> all;
    UnorderedSet<const Func*> called[2];
    Vec<Pair<const Func*, const Func*>> calls;
    auto own = [](const Func* f) { return bool(f->attrs & FnAttr::Internal); };
    for (const Func* f : prog.funcs) {
        if (f->runtime || !f->body || f->dispatcher || f->fp_thunk || f->dispatch_of() || f->implicit || !f->loc.line) continue;
        all.push_back(f);
        each_expr(f->body, [&](const Expr* e) {
            const Func* g = e->kind == ExprKind::Call ? e->fn : nullptr;
            while (g && g->link) g = g->link;
            if (g && g != f) called[own(f)].insert(g), calls.push_back({f, g});
        });
    }
    auto turn = [&](const Func* f) { return own(f) * 2 + called[own(f)].contains(f); };
    std::stable_sort(all.begin(), all.end(), [&](const Func* a, const Func* b) { return turn(a) < turn(b); });
    Vec<const Func*> roots;
    if (start) roots.push_back(start);
    for (const Func* f : all) {
        // What stands in a header is looked at where somebody calls it, not once more in every file. f->loc can be where it
        // is declared
        if (f == start || ((one_file || !(called[0].contains(f) || called[1].contains(f))) && diag_line_in_header(f->body->loc.line))) continue;
        roots.push_back(f);
    }
#ifdef FTL_CHECK_DUMP
    if (const char* only = std::getenv("VONLY")) std::erase_if(roots, [&](const Func* f) { return interner().name(f->name) != only; });
#endif
    UnorderedMap<const Func*, u32> number;
    for (const Func* f : roots) number.emplace(f, u32(number.size()));
    Vec<Vec<u32>> callers(roots.size());
    for (const auto& [f, g] : calls)
        if (auto a = number.find(f), b = number.find(g); a != number.end() && b != number.end()) callers[b->second].push_back(a->second);

    Seen seen;
    Vec<const Func*> partly;  // where there was no time for all of it
    {
        Team team(*this, roots, callers);
        for (usize k = 0; k < roots.size(); ++k) {
            if (seen.visited.contains(roots[k])) continue;
            if (seen.steps > most_steps) {
                partly.push_back(roots[k]);
                continue;
            }
            Seen s = team.seen(k, seen.steps);
            if (!s.facts.complete) partly.push_back(roots[k]), partly.insert(partly.end(), s.visited.begin(), s.visited.end());
#ifdef FTL_CHECK_DUMP
            if (stat && *stat == '4') std::fprintf(stderr, "root %8ld steps %4d ways %8ld %s\n", s.steps, s.ways, s.more0, String(interner().name(roots[k]->name)).c_str());
#endif
            seen.add(std::move(s));
        }
    }
#ifdef FTL_CHECK_DUMP
    if (stat)
        for (const auto& f : *stat == '3' ? spent : entered)
            if (*stat >= '2') std::fprintf(stderr, "  %6ld %s\n", f.second, String(interner().name(f.first->name)).c_str());
    if (stat) std::fprintf(stderr, "check: %d ways, %ld steps, %zu functions, %zu findings, %.1f ms\n", seen.ways, seen.steps, seen.visited.size(), seen.found.size(), now() - began);
#endif
    start_way();
    static_cast<Seen&>(*this) = std::move(seen);
    followed_partly(std::move(partly));
    for (const Func* f : all)
        if (!one_file || !diag_line_in_header(f->body->loc.line)) handlers_of(f);
    look_at_handlers();
    settle();
    out = std::move(found), out_facts = std::move(facts);
}

Search::Search(const Program& prog, const Lines& skipped, bool whole, bool aside) {
    auto look = [&] {
        struct Job {
            const Program* prog;
            Vec<Finding> found;
            Facts facts;
            bool whole;
        } job{&prog, {}, {}, whole};
        run_with_large_stack(usize{256} << 20, [](void* p) {
            Job& j = *static_cast<Job*>(p);
            Exec x(*j.prog, j.whole);
            for (auto [f, body] : j.prog->library_bodies) f->body = body;
            x.run(j.found, j.facts);
            for (auto [f, body] : j.prog->library_bodies) f->body = nullptr;
            return 0;
        }, &job);
        shape(prog, skipped, whole, job.facts, job.found);
        std::sort(job.found.begin(), job.found.end(), [](const Finding& a, const Finding& b) {
            return a.at.line != b.at.line ? a.at.line < b.at.line : a.at.col != b.at.col ? a.at.col < b.at.col : a.cwe < b.cwe;
        });
        found_ = std::move(job.found);
    };
    if (aside && Ftl::take_cores(1)) {
        if (copy_.start([&](int fd) {
                look();
                Wire w;
                w(found_);
                const usize n = w.bytes.size();
                Copy::put(fd, String(reinterpret_cast<const char*>(&n), sizeof n) + w.bytes);
            })) return;
        Ftl::lend_cores(1);
    }
    look();
}

void Search::finish() {
    if (copy_.pid > 0) {
        Wire w;
        usize n = 0;
        Ftl::lend_cores(1);  // this process only waits now. Afterwards it has the core of the other one
        const bool all = Copy::get(copy_.fd, &n, sizeof n) && (w.bytes.resize(n), Copy::get(copy_.fd, w.bytes.data(), n));
        copy_.stop();
        if (!all) Ftl::fatal("internal: the search for bugs came to an end too early");
        w.reads = true, w(found_);
    }
    const auto wanted = [](const Finding& f) {
        if (!diag_bug_lines || diag_bug_lines(f.at.line)) return true;
        return std::any_of(f.notes.begin(), f.notes.end(), [](const auto& n) { return n.first.line && diag_bug_lines(n.first.line); });
    };
    for (const Finding& f : found_) {
        if (!wanted(f)) continue;
        for (const auto& n : f.notes)
            if (n.first.line) diag_note_at(n.first, "{}", n.second);
        warning(f.sort == Finding::Style ? Warn::CheckedStyle : f.sort == Finding::Nomem ? Warn::CheckedNomem : Warn::Checked, f.at, "{} [CWE-{}]", f.text, f.cwe);
    }
    found_.clear();
}

}
