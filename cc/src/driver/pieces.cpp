// MIT License, see LICENSE
// Copyright (c) 2026 Rysana, Inc.
//
// Pieces of a program (support/separate.h). A piece is the machine code and the data of one file, the names that it has for
// the other pieces and the names that it needs from them. join() makes a program of them.

#include "backend/backend.h"

namespace Ftl::Pieces {

enum Section : u8 { Text, Const, ConstObjects, Data, ThreadZero, ThreadInit, Zero, DebugInfo, DebugLine, DebugFrame, n_sections, Tcb, Name };
enum FixKind : u8 { Abs32, Rel32, TpOff32, Abs64 };

struct Fix {            // a place that gets an address
    u32 at;
    Section in;
    FixKind kind;
    Section to;         // Name: `name` counts the piece's symbols
    bool call;
    u32 name;
    u32 none = 0;
    i64 addend;
};
struct Symbol {
    enum : u8 { Function = 1, Library = 2, Weak = 4, Inline = 8 };      // Inline: other pieces define it, too
    u32 name, length;   // in the piece's names
    u64 key;            // a function: Function::call_key; an inline variable: its size
    u32 at;
    Section section;    // Name: another piece defines it
    u8 is;
    u16 none = 0;
};
struct Listed {         // a function or a variable of a piece with debug information
    u32 name, length;
    u32 at, size;
    Section section;
    u8 none[3] = {};
};
struct Object {         // -fchecked: a variable that the checks have to know (LostGlobals)
    u32 at, size;
    Section section;
    u8 none[3] = {};
};
struct Header {
    enum : u32 { Cxx = 1, Throws = 2 };         // SeparateUnit's
    u64 magic;
    u32 size[n_sections], align[n_sections];
    u32 symbols, fixes, listed, objects, names;
    u32 entry, tls_info, init;      // where the program starts, a variable of the library, what runs before main
    u32 is = 0, none = 0;
};
constexpr u64 magic = 0x35454345'49504C54;
constexpr u32 nowhere = ~0u;
// What join() makes: the pieces' `init` and a null pointer after them; the objects of all pieces, and how many there are
constexpr StringView inits_name = "__ftl_unit_inits", objects_name = "__ftl_ck_globals", count_name = "__ftl_ck_globals_count";
inline bool joined(StringView name) { return name == objects_name || name == count_name; }

struct Piece {
    Header h{};
    std::span<const Symbol> symbols;
    std::span<const Fix> fixes;
    std::span<const Listed> listed;
    std::span<const Object> objects;
    StringView names;
    StringView bytes[n_sections];

    [[nodiscard]] StringView name(const auto& s) const { return names.substr(s.name, s.length); }
};
constexpr Section with_bytes[] = {Text, Const, ConstObjects, Data, ThreadInit, DebugInfo, DebugLine, DebugFrame};

// The parts of a file, one after another, each at a multiple of 8
template <class F>
bool layout(const Header& h, F&& part) {
    return part(h.symbols * sizeof(Symbol)) && part(h.fixes * sizeof(Fix)) && part(h.listed * sizeof(Listed))
        && part(h.objects * sizeof(Object)) && part(h.names) && std::all_of(std::begin(with_bytes), std::end(with_bytes), [&](Section s) { return part(h.size[s]); });
}

inline bool open(StringView file, Piece& p) {
    if (file.size() < sizeof(Header) || reinterpret_cast<uintptr_t>(file.data()) % 8) return false;
    std::memcpy(&p.h, file.data(), sizeof(Header));
    if (p.h.magic != magic) return false;
    StringView parts[5 + std::size(with_bytes)];
    usize at = (sizeof(Header) + 7) & ~usize{7}, k = 0;
    if (!layout(p.h, [&](usize n) {
            if (at > file.size() || n > file.size() - at) return false;
            parts[k++] = file.substr(at, n);
            at = (at + n + 7) & ~usize{7};
            return true;
        }))
        return false;
    p.symbols = {reinterpret_cast<const Symbol*>(parts[0].data()), p.h.symbols};
    p.fixes = {reinterpret_cast<const Fix*>(parts[1].data()), p.h.fixes};
    p.listed = {reinterpret_cast<const Listed*>(parts[2].data()), p.h.listed};
    p.objects = {reinterpret_cast<const Object*>(parts[3].data()), p.h.objects};
    p.names = parts[4];
    for (k = 0; k < std::size(with_bytes); ++k) p.bytes[with_bytes[k]] = parts[5 + k];
    return true;
}

// The names of the library that the files use, and those that no file defines. A '?' starts one that may be missing.
inline Vec<String> wants(const Vec<Piece>& files) {
    UnorderedSet<StringView> defined, named;
    for (const Piece& p : files)
        for (const Symbol& s : p.symbols)
            if (s.section != Name && !(s.is & Symbol::Library)) defined.insert(p.name(s));
    Vec<String> out;
    for (const Piece& p : files)
        for (const Symbol& s : p.symbols)
            if (s.section == Name && (s.is & Symbol::Library || !defined.contains(p.name(s))) && named.insert(p.name(s)).second)
                out.push_back((s.is & Symbol::Weak ? "?" : "") + String(p.name(s)));
    sort(out);
    return out;
}

// What a debugger reads: the end of the file, which the program does not load
struct DebugPart {
    String symbols, names;          // .symtab and .strtab
    u32 locals = 1;
    usize info = 0, line = 0, frame = 0, end = 0;       // offsets in the file

    void list(const Vec<Piece>& pieces, const Vec<Array<u64, n_sections>>& base) {
        static constexpr u16 number[] = {1, 4, 2, 0, 0, 3};     // of the ELF sections, as write_tail counts them
        Vec<Vec<Listed>> lists;
        UnorderedMap<StringView, u32> uses;
        for (const Piece& p : pieces) {
            Vec<Listed>& to = lists.emplace_back(p.listed.begin(), p.listed.end());
            if (to.empty())         // compiled without -g
                for (const Symbol& s : p.symbols)
                    if (s.is & Symbol::Function && s.section != Name && !(s.is & Symbol::Library))
                        to.push_back({.name = s.name, .length = s.length, .at = s.at, .size = 0, .section = s.section});
            for (const Listed& l : to) ++uses[p.name(l)];
        }
        auto local = [&](StringView n) {
            const usize dot = n.rfind('.');
            const bool numbered = dot != StringView::npos && dot + 1 < n.size()
                && std::all_of(n.begin() + dot + 1, n.end(), [](char c) { return c >= '0' && c <= '9'; });
            return numbered || uses[n] > 1 || n.find("(anonymous") != StringView::npos;
        };
        symbols.assign(24, '\0'), names.assign(1, '\0');
        for (bool first : {true, false})
            for (usize k = 0; k < pieces.size(); ++k)
                for (const Listed& l : lists[k]) {
                    if (local(pieces[k].name(l)) != first) continue;
                    locals += first;
                    put_le<u32>(symbols, u32(names.size()));
                    symbols += char((first ? 0x00 : 0x10) | (l.section == Text ? 2 : 1)), symbols += '\0';
                    put_le<u16>(symbols, number[l.section]);
                    put_le<u64>(symbols, base[k][l.section] + l.at), put_le<u64>(symbols, l.size);
                    append_shown_name(names, pieces[k].name(l));
                    names += '\0';
                }
    }
};

inline String join(const Vec<Piece>& pieces, const char* path) {
    constexpr u64 image_base = 0x400000, page = 4096, word = 8;
    const usize n = pieces.size();
    auto up = [](u64 x, u64 a) { return (x + a - 1) & ~(a - 1); };

    // The names
    struct Definition {
        u32 piece, symbol;
    };
    UnorderedMap<StringView, Definition> found[2];
    usize names = 0;
    for (const Piece& p : pieces) names += p.symbols.size();
    found[0].reserve(names), found[1].reserve(names / 4);
    for (u32 k = 0; k < n; ++k)
        for (u32 s = 0; s < pieces[k].symbols.size(); ++s)
            if (const Symbol& x = pieces[k].symbols[s]; x.section != Name) {
                auto [it, fresh] = found[(x.is & Symbol::Library) != 0].emplace(pieces[k].name(x), Definition{k, s});
                if (fresh || x.is & Symbol::Inline) continue;
                Definition& d = it->second;
                if (!(pieces[d.piece].symbols[d.symbol].is & Symbol::Inline)) return "'" + String(pieces[k].name(x)) + "' is defined twice";
                d = {k, s};
            }

    // The places. Code and constants; data, then the thread-local variables of the main thread, its thread block and a copy of
    // the values that they start with; then what starts as zeros.
    Vec<Array<u64, n_sections>> base(n);
    u32 text_align = 16, tls_align = 64;
    for (const Piece& p : pieces) {
        text_align = max(text_align, p.h.align[Text]);
        tls_align = max({tls_align, p.h.align[ThreadZero], p.h.align[ThreadInit]});
    }
    u64 at = image_base + up(64 + 4 * 56, text_align);
    auto place = [&](Section s) {
        for (usize k = 0; k < n; ++k) {
            if (pieces[k].h.size[s]) at = up(at, max(1u, pieces[k].h.align[s]));
            base[k][s] = at;
            at += pieces[k].h.size[s];
        }
    };
    auto next_segment = [&](u64 off) { at = up(at, page) + off % page; };
    const u64 text_at = at;
    place(Text);
    const u64 weak_stub = up(at, 16);
    static constexpr u8 stub[] = {0x31, 0xC0, 0x0F, 0x57, 0xC0, 0xC3};      // a missing weak function returns 0
    at = weak_stub + sizeof stub;
    const u64 text_end = at;
    const u64 const_off = up(text_end - image_base, 16);
    next_segment(const_off);
    const u64 const_at = at;
    place(Const);
    // -fchecked: from the first object to the last, everything that a pointer can reach is one
    usize n_objects = 0;
    for (const Piece& p : pieces) n_objects += p.h.objects;
    const u64 objects_at = at = up(at, word);
    if (n_objects) n_objects += 2, at = up(at + word * (1 + 2 * n_objects) + 16, 16);     // and the inits, and the main thread's thread block
    const u64 inits_at = at;
    at += word;
    for (const Piece& p : pieces) at += p.h.init != nowhere ? word : 0;
    const u64 inits_end = at;
    place(ConstObjects);
    const u64 const_end = at, data_off = up(const_off + (const_end - const_at), 16);
    next_segment(data_off);
    const u64 data_at = at;
    place(Data);
    at = up(at, tls_align);
    const u64 tls_at = at;
    place(ThreadZero);
    const u64 init_at = up(at, word);
    at = init_at;
    place(ThreadInit);
    const bool any_init = at != init_at;
    const u64 tcb = at = up(at, tls_align), tls_size = tcb - tls_at;
    const u64 tls_init = any_init ? tcb - init_at : 0;
    const u64 init_copy = tcb + 64;
    const u64 data_end = init_copy + tls_init;
    at = data_end + (n_objects ? 1 : 0);
    place(Zero);
    const u64 end = at;
    if (end > 0x7fffffff) return "the program is too large for 32-bit addresses";

    // The file
    const usize loaded = data_off + (data_end - data_at);
    usize size = loaded;
    DebugPart debug;
    const bool listed = any_of(pieces, [](const Piece& p) { return !p.listed.empty(); });
    const String abbreviations = listed ? Backend::debug_abbreviations() : String(), frame_header = listed ? Backend::debug_frame_header() : String();
    if (listed) {
        debug.list(pieces, base);
        auto room = [&](Section s, usize from) {
            for (usize k = 0; k < n; ++k) base[k][s] = from, from += pieces[k].h.size[s];
            return from;
        };
        debug.info = up(size, 8);
        debug.line = debug.info + room(DebugInfo, 0);
        debug.frame = up(debug.line + room(DebugLine, 0), 8);
        debug.end = debug.frame + room(DebugFrame, frame_header.size());
        size = debug.end;
    }
    struct Bytes {
        u8* p;
        explicit Bytes(usize n) : p(static_cast<u8*>(std::malloc(n))) {}
        ~Bytes() { std::free(p); }
        Bytes(const Bytes&) = delete;
        Bytes& operator=(const Bytes&) = delete;
    } file(size);
    if (!file.p) return "out of memory";
    auto here = [&](u64 addr) {
        return file.p + (addr >= data_at ? data_off + (addr - data_at)
                         : addr >= const_at ? const_off + (addr - const_at) : addr - image_base);
    };
    std::memset(file.p, 0, text_at - image_base);
    std::memset(here(tls_at), 0, tcb + 64 - tls_at);
    std::memcpy(here(tcb), &tcb, 8);
    {   // what is between the pieces
        u64 seen = text_at;
        auto gap = [&](u64 to, u8 with) {
            if (to > seen) std::memset(here(seen), with, to - seen);
        };
        for (usize k = 0; k < n; ++k)
            if (pieces[k].h.size[Text]) gap(base[k][Text], 0xCC), seen = base[k][Text] + pieces[k].h.size[Text];
        gap(weak_stub, 0xCC);
        std::memcpy(here(weak_stub), stub, sizeof stub);
        std::memset(here(weak_stub) + sizeof stub, 0, const_off - (text_end - image_base));
        seen = const_at;
        for (usize k = 0; k < n; ++k)
            if (pieces[k].h.size[Const]) gap(base[k][Const], 0), seen = base[k][Const] + pieces[k].h.size[Const];
        gap(inits_at, 0);
        if (n_objects) {
            struct Range {
                u64 at, size;
            };
            Vec<Range> ranges;
            ranges.reserve(n_objects);
            ranges.push_back({inits_at, inits_end - inits_at}), ranges.push_back({tls_at, data_end - tls_at});
            for (usize k = 0; k < n; ++k)
                for (const Object& o : pieces[k].objects) ranges.push_back({base[k][o.section] + o.at, o.size});
            sort(ranges, [](const Range& a, const Range& b) { return a.at < b.at; });
            const u64 count = n_objects;
            std::memcpy(here(objects_at), &count, word);
            std::memcpy(here(objects_at) + word, ranges.data(), ranges.size() * sizeof(Range));
        }
        u64 slot = inits_at, none = 0;
        for (usize k = 0; k < n; ++k)
            if (const u32 init = pieces[k].h.init; init != nowhere) {
                const u64 to = base[k][Text] + init;
                std::memcpy(here(slot), &to, word), slot += word;
            }
        std::memcpy(here(slot), &none, word);
        seen = inits_end;
        for (usize k = 0; k < n; ++k)
            if (pieces[k].h.size[ConstObjects]) gap(base[k][ConstObjects], 0), seen = base[k][ConstObjects] + pieces[k].h.size[ConstObjects];
        std::memset(here(const_at) + (const_end - const_at), 0, data_off - (const_off + (const_end - const_at)));
        seen = data_at;
        for (usize k = 0; k < n; ++k)
            if (pieces[k].h.size[Data]) gap(base[k][Data], 0), seen = base[k][Data] + pieces[k].h.size[Data];
        gap(tls_at, 0);
    }

    std::mutex mu;
    String why;
    auto fail = [&](String s) {
        std::lock_guard<std::mutex> hold(mu);
        if (why.empty()) why = std::move(s);
    };
    Vec<u32> order = iota_order(n);
    stable_sort(order, [&](u32 a, u32 b) { return pieces[a].fixes.size() > pieces[b].fixes.size(); });
    u64 work = 0;
    for (const Piece& p : pieces) work += p.fixes.size() * 4 + p.symbols.size() * 40 + p.h.size[Text] / 16;
    parallel_for(order, work, [&](u32 k) {
        const Piece& p = pieces[k];
        const usize debug_at[] = {debug.info, debug.line, debug.frame};
        auto spot = [&](Section s, u64 a) { return s < DebugInfo ? here(a) : file.p + debug_at[s - DebugInfo] + a; };
        for (Section s : with_bytes)
            if (p.h.size[s]) std::memcpy(spot(s, base[k][s]), p.bytes[s].data(), p.h.size[s]);
        Vec<u64> to(p.symbols.size());
        Vec<u8> thread(to.size());
        for (usize s = 0; s < to.size(); ++s) {
            const Symbol& x = p.symbols[s];
            if (x.section != Name && !(x.is & Symbol::Inline)) {
                to[s] = base[k][x.section] + x.at;
                continue;
            }
            StringView name = p.name(x);
            if (name == separate_long_double) continue;
            if (name == inits_name) {
                to[s] = inits_at;
                continue;
            }
            if (n_objects && joined(name)) {
                to[s] = objects_at + (name == count_name ? 0 : word);
                continue;
            }
            const Definition *own = nullptr, *library = nullptr;
            if (auto it = found[0].find(name); it != found[0].end()) own = &it->second;
            if (auto it = found[1].find(name); it != found[1].end()) library = &it->second;
            if (own && x.is & Symbol::Library) return fail("a file defines '" + String(name) + "', which is also the C library's");
            const Definition* def = own ? own : library;
            if (!def && x.is & Symbol::Weak) continue;
            if (!def) return fail("nothing defines '" + String(name) + "'");
            const Symbol& d = pieces[def->piece].symbols[def->symbol];
            if ((d.is ^ x.is) & Symbol::Function) return fail("'" + String(name) + "' is a function in one file and a variable in another");
            if ((x.is & Symbol::Function || x.is & d.is & Symbol::Inline) && x.key != d.key)
                return fail("'" + String(name) + "' has different types in two files");
            to[s] = base[def->piece][d.section] + d.at;
            thread[s] = d.section == ThreadZero || d.section == ThreadInit;
        }
        for (const Fix& f : p.fixes) {
            const u64 place = base[k][f.in] + f.at;
            u64 v = (f.to == Name ? to[f.name] : f.to == Tcb ? tcb : base[k][f.to]) + u64(f.addend);
            u8* at = spot(f.in, place);
            if (f.to == Name) {
                if (!to[f.name]) {
                    if (f.call) v = weak_stub;
                    else if (f.kind != Abs32 && f.kind != Abs64) return fail("the address of a missing weak symbol");
                } else if ((f.kind == TpOff32) != (thread[f.name] != 0)) {
                    return fail("'" + String(p.name(p.symbols[f.name])) + "' is thread-local in one file only");
                }
            }
            if (f.kind == Abs64) {
                std::memcpy(at, &v, 8);
                continue;
            }
            u32 w = u32(f.kind == Abs32 ? v : f.kind == Rel32 ? v - (place + 4) : v - tcb);
            std::memcpy(at, &w, 4);
        }
    });
    if (!why.empty()) return why;
    if (tls_init) std::memcpy(here(init_copy), here(init_at), tls_init);
    u64 entry = 0;
    for (usize k = 0; k < n; ++k) {
        const Header& h = pieces[k].h;
        if (h.entry != nowhere) entry = base[k][Text] + h.entry;
        if (h.tls_info == nowhere) continue;
        const u64 info[5] = {init_copy - (tls_size - tls_init), tls_size, tcb, tls_align, tls_init};
        std::memcpy(here(base[k][Data] + h.tls_info), info, sizeof info);
    }
    if (!entry) return "no piece starts the program";

    u8* head = file.p;
    auto put = [&](usize to, auto... v) { ((std::memcpy(head + to, &v, sizeof v), to += sizeof v), ...); };
    const u8 ident[16] = {0x7f, 'E', 'L', 'F', 2, 1, 1, 0};
    std::memcpy(head, ident, 16);
    put(16, u16{2}, u16{arch_info.elf_machine}, u32{1}, entry, u64{64});
    put(52, u16{64}, u16{56}, u16{4});
    usize ph = 64;
    auto segment = [&](u32 type, u32 flags, u64 off, u64 addr, u64 file_size, u64 mem_size, u64 align) {
        put(ph, type, flags, off, addr, addr, file_size, mem_size, align);
        ph += 56;
    };
    constexpr u32 pt_load = 1, pt_gnu_stack = 0x6474e551, pf_x = 1, pf_w = 2, pf_r = 4;
    segment(pt_load, pf_r | pf_x, 0, image_base, text_end - image_base, text_end - image_base, page);
    segment(pt_load, pf_r, const_off, const_at, const_end - const_at, const_end - const_at, page);
    segment(pt_load, pf_r | pf_w, data_off, data_at, data_end - data_at, end - data_at, page);
    segment(pt_gnu_stack, pf_r | pf_w, 0, 0, 0, 0, 16);
    String tail;
    if (listed) {
        std::memset(file.p + loaded, 0, debug.info - loaded);
        std::memset(file.p + debug.line + (base[n - 1][DebugLine] + pieces[n - 1].h.size[DebugLine]), 0,
                    debug.frame - (debug.line + base[n - 1][DebugLine] + pieces[n - 1].h.size[DebugLine]));
        std::memcpy(file.p + debug.frame, frame_header.data(), frame_header.size());
        static constexpr char all_names[] = "\0.text\0.data\0.bss\0.rodata\0.debug_info\0.debug_line\0.debug_frame\0.debug_abbrev\0.symtab\0.strtab\0.shstrtab";
        constexpr StringView names(all_names, sizeof all_names);
        auto offset = [&](StringView part) {
            const usize to = size + tail.size();
            tail += part;
            return to;
        };
        const usize abbrev_off = offset(abbreviations), names_off = offset(names), shown_off = offset(debug.names);
        tail.append((8 - (size + tail.size()) % 8) % 8, '\0');
        const usize symbols_off = offset(debug.symbols), headers_off = size + tail.size();
        u16 sections = 0;
        auto section = [&](const char* name, u32 type, u64 flags, u64 addr, u64 off, u64 bytes, u32 link, u32 info, u64 align, u64 entry_size) {
            const usize at = *name ? names.find(StringView(name, std::strlen(name) + 1)) : 0;
            put_le<u32>(tail, u32(at)), put_le<u32>(tail, type);
            for (u64 v : {flags, addr, off, bytes}) put_le<u64>(tail, v);
            put_le<u32>(tail, link), put_le<u32>(tail, info), put_le<u64>(tail, align), put_le<u64>(tail, entry_size);
            ++sections;
        };
        section("", 0, 0, 0, 0, 0, 0, 0, 0, 0);
        section(".text", 1, 6, text_at, text_at - image_base, text_end - text_at, 0, 0, text_align, 0);
        section(".data", 1, 3, data_at, data_off, data_end - data_at, 0, 0, 8, 0);
        section(".bss", 8, 3, data_end, loaded, end - data_end, 0, 0, 8, 0);
        section(".rodata", 1, 2, const_at, const_off, const_end - const_at, 0, 0, 8, 0);
        section(".debug_info", 1, 0, 0, debug.info, debug.line - debug.info, 0, 0, 1, 0);
        section(".debug_line", 1, 0, 0, debug.line, base[n - 1][DebugLine] + pieces[n - 1].h.size[DebugLine], 0, 0, 1, 0);
        section(".debug_frame", 1, 0, 0, debug.frame, debug.end - debug.frame, 0, 0, 8, 0);
        section(".debug_abbrev", 1, 0, 0, abbrev_off, abbreviations.size(), 0, 0, 1, 0);
        section(".symtab", 2, 0, 0, symbols_off, debug.symbols.size(), 10, debug.locals, 8, 24);
        section(".strtab", 3, 0, 0, shown_off, debug.names.size(), 0, 0, 1, 0);
        section(".shstrtab", 3, 0, 0, names_off, names.size(), 0, 0, 1, 0);
        put(40, u64{headers_off});
        put(58, u16{64}, sections, u16(sections - 1));
    }
    write_output_file(path, {StringView(reinterpret_cast<const char*>(file.p), size), StringView(tail)}, true);
    return {};
}

String result;          // what write_piece made

}

namespace Ftl::Backend {

void write_piece(LinkImage& img, IR::Module& m) {
    using namespace IR;
    namespace P = Pieces;
    if (img.pie || img.symbols) separate_impossible("an option that the joined pieces do not support");
    const usize n = m.globals.size();
    Vec<u8> glob_live(n, 0), str_live(m.strings.size(), 0);
    mark_live(img, m, glob_live, str_live);

    struct Place {
        P::Section section = P::Name;
        u32 at = 0;
    };
    P::Header h{};
    h.magic = P::magic;
    h.entry = separate.kind == SeparateUnit::Runtime ? img.entry : P::nowhere;
    h.tls_info = P::nowhere;
    h.init = m.unit_init ? u32(m.unit_init->text_pos) : P::nowhere;
    h.is = (separate.cxx ? P::Header::Cxx : 0) | (separate.throws ? P::Header::Throws : 0);
    h.align[P::Text] = max(16u, img.code_align);
    h.size[P::Text] = u32(img.code_size);
    String bytes[P::n_sections];
    Vec<Place> glob_at(n), str_at(m.strings.size());
    auto room = [&](P::Section s, u32 align, usize size) {
        h.align[s] = max(h.align[s], align);
        h.size[s] = (h.size[s] + align - 1) / align * align;
        const u32 at = h.size[s];
        h.size[s] += u32(size);
        return at;
    };
    auto put = [&](P::Section s, u32 align, const void* data, usize size) {
        const u32 at = room(s, align, size);
        bytes[s].resize(at, '\0');
        bytes[s].append(static_cast<const char*>(data), size);
        return Place{s, at};
    };
    UnorderedMap<StringView, Place> pooled;
    for (usize i = 0; i < m.strings.size(); ++i) {
        if (!str_live[i]) continue;
        auto [it, fresh] = pooled.try_emplace(StringView(m.strings[i]));
        if (fresh) it->second = put(P::Const, 1, m.strings[i].c_str(), m.strings[i].size() + 1);
        str_at[i] = it->second;
    }
    Vec<u8> constant(n, 0);
    for (i32 g : m.const_pool) constant[g] = 1;
    auto made_by_join = [](const Global& g) { return checked && separate.kind == SeparateUnit::Runtime && P::joined(g.name); };
    auto elsewhere = [&](const Global& g) { return g.code || g.where == Global::Elsewhere || made_by_join(g); };
    // The variables that the checks have to know: those that a pointer can reach, and what other files can reach
    Vec<u8> lost(checked ? n : 0, 0);
    Vec<P::Object> objects;
    if (checked) {
        for (usize i = 0; i < n; ++i) {
            if (!glob_live[i]) continue;
            lost[i] |= m.globals[i].lost || m.globals[i].where == Global::Shared;
            for (const Global::Reloc& r : m.globals[i].relocs)
                if (r.global_index >= 0) lost[r.global_index] = 1;
        }
    }
    for (usize i = 0; i < n; ++i) {
        const Global& g = m.globals[i];
        if (!glob_live[i] || i32(i) == img.tcb || elsewhere(g)) continue;
        if (g.align > 4096) separate_impossible("a variable with an alignment of more than a page");
        if (g.unnamed) separate_impossible("the variable '" + g.name + "', which other files may have, too");
        if (checked && lost[i] && !g.tls) {
            // The variable, and a byte that no other one starts at
            const P::Section s = g.zero ? P::Zero : g.readonly ? P::ConstObjects : P::Data;
            const u32 at = room(s, IR::object_align(g.size, g.align), g.size + 1);
            if (!g.zero) {
                bytes[s].resize(at, '\0');
                bytes[s].append(reinterpret_cast<const char*>(g.data.data()), g.data.size()).push_back('\0');
            }
            glob_at[i] = {s, at};
            objects.push_back({.at = at, .size = g.size, .section = s});
        } else if (g.tls && !g.zero) {
            glob_at[i] = put(P::ThreadInit, g.align, g.data.data(), g.data.size());
        } else if (g.tls) {
            glob_at[i] = {P::ThreadZero, room(P::ThreadZero, g.align, g.size)};
        } else if (constant[i] || (g.readonly && !g.zero)) {
            glob_at[i] = put(P::Const, g.align, g.data.data(), g.data.size());
        } else if (g.zero) {
            glob_at[i] = {P::Zero, room(P::Zero, g.align, g.size)};
        } else {
            glob_at[i] = put(P::Data, g.align, g.data.data(), g.data.size());
        }
        if (!g.zero && tls_info(g)) h.tls_info = glob_at[i].at;
    }

    Vec<P::Symbol> symbols;
    Vec<P::Fix> fixes;
    String names;
    UnorderedMap<const void*, u32> symbol_of;
    auto name_it = [&](P::Symbol s, StringView name) {
        s.name = u32(names.size()), s.length = u32(name.size());
        names += name;
        symbols.push_back(s);
        return u32(symbols.size() - 1);
    };
    auto flags = [](bool function, bool library, bool weak) {
        return u8((function ? P::Symbol::Function : 0) | (library ? P::Symbol::Library : 0) | (weak ? P::Symbol::Weak : 0));
    };
    auto name_of = [&](const Function* f) {
        auto it = m.function_links.find(f);
        return it == m.function_links.end() ? StringView(f->name) : StringView(it->second);
    };
    auto name_of_global = [&](i32 i) {
        auto it = m.global_links.find(i);
        return it == m.global_links.end() ? StringView(m.globals[i].name) : StringView(it->second);
    };
    for (const Function* f : m.funcs)
        if (f->shared) {
            if (f->text_pos < 0) fatal("internal: a function for other files has no code: '{}'", f->name);
            const u32 at = name_it({.name = 0, .length = 0, .key = f->call_key, .at = u32(f->text_pos), .section = P::Text,
                                    .is = u8(flags(true, f->is_runtime, false) | (f->inline_only ? P::Symbol::Inline : 0))}, name_of(f));
            if (f->inline_only) symbol_of[f] = at;
        }
    for (usize i = 0; i < n; ++i)
        if (const Global& g = m.globals[i]; g.where == Global::Shared && glob_live[i]) {
            const u32 at = name_it({.name = 0, .length = 0, .key = g.many ? g.size : 0u, .at = glob_at[i].at, .section = glob_at[i].section,
                                    .is = u8(flags(false, g.library, false) | (g.many ? P::Symbol::Inline : 0))}, name_of_global(i32(i)));
            if (g.many) symbol_of[&g] = at;
        }
    auto to_function = [&](P::Fix& x, const Function* f, i64 addend) {
        if (f->text_pos >= 0 && (x.call || !f->inline_only)) {
            x.to = P::Text, x.addend = f->text_pos + addend;
            return;
        }
        if (!f->external && !f->inline_only) fatal("internal: a reference to '{}', which has no code", f->name);
        auto [it, fresh] = symbol_of.try_emplace(f);
        const bool start = separate.kind == SeparateUnit::Runtime && f->name == "__ftl_unit_main";
        if (fresh)
            it->second = name_it({.name = 0, .length = 0, .key = start ? separate_main_key : f->call_key, .at = 0, .section = P::Name,
                                  .is = flags(true, f->is_runtime, (f->attrs & FnAttr::Weak) && !f->is_runtime)},
                                 start ? StringView("main") : name_of(f));
        x.to = P::Name, x.name = it->second, x.addend = addend;
    };
    auto to_global = [&](P::Fix& x, i32 i, i64 addend) {
        const Global& g = m.globals[i];
        if (i == img.tcb) {
            x.to = P::Tcb, x.addend = addend;
        } else if (g.code) {
            to_function(x, g.code, addend);
        } else if (g.where == Global::Elsewhere || g.many || made_by_join(g)) {
            auto [it, fresh] = symbol_of.try_emplace(&g);
            if (fresh)
                it->second = name_it({.name = 0, .length = 0, .key = 0, .at = 0, .section = P::Name,
                                      .is = flags(false, g.library, false)}, name_of_global(i));
            x.to = P::Name, x.name = it->second, x.addend = addend;
        } else {
            x.to = glob_at[i].section, x.addend = glob_at[i].at + addend;
        }
    };
    fixes.reserve(img.relocs.size());
    for (const Reloc& r : img.relocs) {
        P::Fix x{.at = r.at, .in = P::Text, .kind = P::Abs32, .to = P::Text, .call = false, .name = 0, .addend = 0};
        switch (r.kind) {
            case RelocKind::CallRel32:
            case RelocKind::CallRel32Off:
                x.kind = P::Rel32, x.call = true;
                to_function(x, r.func, r.kind == RelocKind::CallRel32 ? 0 : r.addend);
                if (x.to == P::Text) {
                    const u32 rel = u32(x.addend - i64(r.at + 4));
                    std::memcpy(img.code + r.at, &rel, 4);
                    continue;
                }
                break;
            case RelocKind::Abs32Code: x.addend = r.addend; break;
            case RelocKind::Abs32:
            case RelocKind::Rel32:
            case RelocKind::TpOff32:
                x.kind = r.kind == RelocKind::Abs32 ? P::Abs32 : r.kind == RelocKind::Rel32 ? P::Rel32 : P::TpOff32;
                if (r.is_string) x.to = str_at[r.index].section, x.addend = str_at[r.index].at + r.addend;
                else to_global(x, r.index, r.addend);
                break;
            default: separate_impossible("code of a kind that the joined pieces do not support");
        }
        fixes.push_back(x);
    }
    for (usize i = 0; i < n; ++i) {
        const Global& g = m.globals[i];
        if (g.zero || !glob_live[i] || elsewhere(g)) continue;
        for (const Global::Reloc& r : g.relocs) {
            P::Fix x{.at = glob_at[i].at + r.offset, .in = glob_at[i].section, .kind = r.narrow ? P::Abs32 : P::Abs64, .to = P::Text, .call = false,
                     .name = 0, .addend = 0};
            if (r.global_index >= 0) to_global(x, r.global_index, r.addend);
            else x.to = str_at[r.string_index].section, x.addend = str_at[r.string_index].at + r.addend;
            fixes.push_back(x);
        }
    }
    for (const String& w : separate.wants)
        if (separate.kind == SeparateUnit::File)
            name_it({.name = 0, .length = 0, .key = 0, .at = 0, .section = P::Name, .is = flags(false, true, false)}, w);
    Vec<P::Listed> listed;
    if (img.debug) {
        Vec<Function*> order;
        for (Function* f : m.funcs)
            if (f->text_pos >= 0) order.push_back(f);
        stable_sort(order, [](const Function* a, const Function* b) { return a->text_pos < b->text_pos; });
        auto list = [&](StringView name, u32 at, u32 size, P::Section s) {
            listed.push_back({.name = u32(names.size()), .length = u32(name.size()), .at = at, .size = size, .section = s});
            names += name;
        };
        for (usize k = 0; k < order.size(); ++k) {
            const u32 at = u32(order[k]->text_pos);
            if (separate.kind == SeparateUnit::Runtime && order[k]->name == "main") continue;       // it only calls the program's
            list(order[k]->name, at, u32(k + 1 < order.size() ? order[k + 1]->text_pos : img.code_size) - at, P::Text);
        }
        Vec<u64> address(n, 0);
        for (usize i = 0; i < n; ++i) {
            const Global& g = m.globals[i];
            if (!glob_live[i] || i32(i) == img.tcb || elsewhere(g)) continue;
            address[i] = 1;
            if (!g.tls && !g.name.empty() && g.name[0] != '.') list(g.name, glob_at[i].at, g.size, glob_at[i].section);
        }
        Vec<DebugPlace> places;
        auto parts = dwarf_sections(img, 0, m, address, &places);
        const usize head = debug_frame_header().size();
        const bool code_only = separate.kind == SeparateUnit::Runtime;      // the library's has no lines
        static constexpr P::Section section_of[] = {P::DebugInfo, P::n_sections, P::DebugLine, P::DebugFrame};
        for (const DebugPlace& p : places) {
            P::Fix x{.at = p.at, .in = section_of[p.section], .kind = P::Abs64, .to = P::Text, .call = false, .name = 0, .addend = 0};
            if (code_only && x.in != P::DebugFrame) continue;
            if (p.to == DebugPlace::Text) std::memcpy(&x.addend, parts[p.section].second.data() + p.at, 8);
            else if (p.to == DebugPlace::Lines) x.kind = P::Abs32, x.to = P::DebugLine;
            else x.to = glob_at[p.to].section, x.addend = glob_at[p.to].at;
            if (x.in == P::DebugFrame) x.at -= u32(head);
            fixes.push_back(x);
        }
        if (!code_only) bytes[P::DebugInfo] = std::move(parts[0].second), bytes[P::DebugLine] = std::move(parts[2].second);
        if (parts.size() > 3) bytes[P::DebugFrame] = parts[3].second.substr(head);
        for (P::Section s : {P::DebugInfo, P::DebugLine, P::DebugFrame}) h.size[s] = u32(bytes[s].size());
    }
    h.symbols = u32(symbols.size()), h.fixes = u32(fixes.size()), h.listed = u32(listed.size()), h.objects = u32(objects.size());
    h.names = u32(names.size());

    String& out = P::result;
    auto raw = [](const auto* p, usize count) { return StringView(reinterpret_cast<const char*>(p), count * sizeof *p); };
    out.clear();
    usize total = sizeof h + 128 + symbols.size() * sizeof(P::Symbol) + fixes.size() * sizeof(P::Fix) + listed.size() * sizeof(P::Listed)
        + objects.size() * sizeof(P::Object) + names.size();
    for (P::Section s : P::with_bytes) total += h.size[s];
    out.reserve(total);
    auto add = [&](StringView part) {
        out += part;
        out.append((8 - out.size() % 8) % 8, '\0');
    };
    add(raw(&h, 1)), add(raw(symbols.data(), symbols.size())), add(raw(fixes.data(), fixes.size())), add(raw(listed.data(), listed.size()));
    add(raw(objects.data(), objects.size())), add(names);
    for (P::Section s : P::with_bytes) add(s == P::Text ? raw(img.code, img.code_size) : StringView(bytes[s]));
}

}
