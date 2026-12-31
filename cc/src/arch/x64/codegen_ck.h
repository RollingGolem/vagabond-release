// Included in the body of FuncGen: the checks of -fchecked. There is a table (see __FTL_CK_LEFT in check.c) with a number of 2
// bytes for each 8 bytes of memory: how many bytes the object there has from the first of them on, at most ck_most. 0 is no
// object, or one that is not entered yet. Memory without objects that was only read so far has 0xffff: that is enough for a
// read, and a negative number for a write. The table starts where GS points to.
//
// A check loads the number for its pointer, compares, and jumps to code at the end of the function if it is too small. That
// looks more closely: at where in its 8 bytes the pointer is, in the table of the ends of large objects, and at what is in front
// of the pointer. What is left then goes to __ftl_ck_slow, with a call that keeps every register.

    // A value as code that runs later finds it: registers and stack slots, each shifted, plus a symbol, plus a constant.
    struct CkValue {
        struct Term {
            i32 loc;
            u8 shift;
            bool wide;
        };
        SmallVec<Term, 4> terms;
        Inst* sym = nullptr;
        i64 disp = 0;
        bool frame = false;
    };
    struct CkCold {
        SmallVec<usize, 4> jumps;
        usize back = 0;
        CkValue addr, base, size;
        u32 site = 0;
        bool avail = false, parked = false;
        // Of a check that looked in the table, or can do so now:
        Reg result = NoReg, scratch = NoReg;
        CkValue look;    // the pointer that the table is asked for
        u8 aligned = 0;  // what is known of that, see check_aligned
        bool written = false;
        i32 need = 0;    // as many bytes as the object has to have from there on, plus how far on the address is:
        CkValue past;    // of an At check
        bool apart = false;  // of a Need check, which does not have the distance
        bool word = false;   // The number is the result.
        bool lower = false;  // Another check needs it for an access that starts in front of this one.
        bool front = false;  // The access may be in front of the pointer. See ck_look_in_front.
        bool only = false;   // It is wrong if it is not.
    };
    static constexpr int ck_gs = 0x65;
    static constexpr i32 ck_most = 0x7fff;
    static constexpr int ck_ends_prefix = 0x3E;  // no more than a mark for __ftl_ck_step_over
    Vec<CkCold> ck_cold_;

    void ck_describe(Inst* v, u8 shift, CkValue& out) {
        switch (skip_[v->id]) {
            case Fold::None: {
                i32 l = loc_[v->id];
                if (l == no_loc) fatal("internal: a check uses value %d, which has no location, in %s", v->id, codegen_fn);
                out.terms.push_back({l, shift, v->ty != Ty::I32});
                return;
            }
            case Fold::Remat:
            case Fold::Anchored:
                if (v->op == Op::Const) {
                    out.disp += i64(u64(v->imm) << shift);
                    return;
                }
                if (shift || out.sym || out.frame) break;
                if (v->op == Op::Alloca) out.frame = true, out.disp += alloca_off_[v->id];
                else if (v->op == Op::GlobalAddr || v->op == Op::StrAddr) out.sym = v;
                else break;
                return;
            case Fold::Address:
                ck_describe(v->ops[0], shift, out);
                ck_describe(v->ops[1], shift, out);
                return;
            case Fold::LowBits: ck_describe(v->ops[0], shift, out); return;
            case Fold::ScaledIndex:
                ck_describe(v->ops[0], u8(shift + (v->op == Op::Shl ? v->ops[1]->imm : std::countr_zero(u64(v->ops[1]->imm)))), out);
                return;
            default: break;
        }
        fatal("internal: a check uses value %d (%s, fold %d) in %s", v->id, op_name(v->op), int(skip_[v->id]), codegen_fn);
    }
    // May this be added to the address of a symbol, in 32 bits? A program can have a far worse index in code that never runs.
    static bool ck_near(i64 disp) { return disp > -(i64{1} << 28) && disp < i64{1} << 28; }
    // Pushes a value without changing a register.
    void ck_push(CkValue& v) {
        const Mem top{RSP, NoReg, 1, 0};
        i64 disp = v.disp;
        usize next = 0;
        auto through_rax = [&](auto&& load) {
            a_.push(RAX);
            load();
            a_.atomic_xchg(RAX, top, 8);
        };
        if (v.sym) {
            if (is_sym_imm(v.sym)) {
                const i64 near = ck_near(disp) ? disp : 0;
                a_.byte(0x68), a_.u32le(0);
                sym_imm_reloc(v.sym, near);
                disp -= near;
            } else {
                through_rax([&] {
                    MemRef r = symbol_ref(v.sym);
                    r.anchored = false, r.m.base = NoReg;
                    with_mem(r, [&](const Mem& m) { a_.lea(RAX, m); });
                });
            }
        } else if (v.frame) {
            Mem m = frame_mem(i32(disp));
            a_.push(static_cast<Reg>(m.base));
            disp = m.disp;
        } else if (v.terms.empty()) {
            if (fits_i32(disp)) a_.push_imm(i32(disp));
            else through_rax([&] { a_.mov_ri(RAX, disp, true); });
            disp = 0;
        } else {
            usize first = 0;
            for (usize k = 1; k < v.terms.size(); ++k)
                if (v.terms[k].shift > v.terms[first].shift) first = k;
            std::swap(v.terms[0], v.terms[first]);
            const CkValue::Term& t = v.terms[next++];
            if (t.loc >= 0) a_.push(static_cast<Reg>(t.loc));
            else if (t.wide) a_.push_m(spill_mem(t.loc));
            else through_rax([&] { rsp_delta_ += 8, a_.mov_rm(RAX, spill_mem(t.loc), false), rsp_delta_ -= 8; });
            if (t.shift) a_.rm({0xC1}, int(Shift::Shl), top, true), a_.byte(t.shift);
        }
        rsp_delta_ += 8;
        for (; next < v.terms.size(); ++next) {
            const CkValue::Term& t = v.terms[next];
            if (t.loc >= 0 && !t.shift) {
                a_.alu_mr(Alu::Add, top, static_cast<Reg>(t.loc), true);
                continue;
            }
            a_.push(RAX), rsp_delta_ += 8;
            if (t.loc >= 0) a_.mov_rr(RAX, static_cast<Reg>(t.loc), t.wide);
            else a_.mov_rm(RAX, spill_mem(t.loc), t.wide);
            if (t.shift) a_.shift_i(Shift::Shl, RAX, t.shift, true);
            a_.alu_mr(Alu::Add, Mem{RSP, NoReg, 1, 8}, RAX, true);
            a_.pop(RAX), rsp_delta_ -= 8;
        }
        if (disp && !fits_i32(disp)) {
            a_.push(RAX);
            a_.mov_ri(RAX, disp, true);
            a_.alu_mr(Alu::Add, Mem{RSP, NoReg, 1, 8}, RAX, true);
            a_.pop(RAX);
        } else if (disp) {
            a_.alu_mi(Alu::Add, top, i32(disp), true);
        }
    }

    void ck_push_site(u32 site) {
        if (!site) return a_.push_imm(0);
        const bool own = site >= check_own_site;
        const i32 k = i32(own ? site - check_own_site : site - 1);
        if (pie_) {
            MemRef r;
            r.sym = k, r.is_string = !own, r.local = own;
            a_.push(RAX);
            with_mem(r, [&](const Mem& m) { a_.lea(RAX, m); });
            return a_.atomic_xchg(RAX, Mem{RSP, NoReg, 1, 0}, 8);
        }
        a_.byte(0x68), a_.u32le(0);
        out_.abs.push_back({u32(a_.here() - 4), k, 0, !own, false, false, own});
    }

    // Puts a value into r and changes no other register. False: that is not possible.
    static bool ck_loads(const CkValue& v) {
        return count_if(v.terms, [](const CkValue::Term& t) { return t.shift; }) <= 1 && fits_i32(v.disp)
            && !(v.sym && (!v.terms.empty() || !ck_near(v.disp))) && !(v.frame && !v.terms.empty());
    }
    void ck_load(Reg r, const CkValue& v) {
        if (v.sym) {
            MemRef m = symbol_ref(v.sym);
            m.anchored = false, m.m.base = NoReg, m.m.disp += i32(v.disp);
            return with_mem(m, [&](const Mem& x) { a_.lea(r, x); });
        }
        if (v.frame) return a_.lea(r, frame_mem(i32(v.disp)));
        if (v.terms.empty()) return a_.mov_ri(r, v.disp, true);
        usize first = 0;
        for (usize k = 1; k < v.terms.size(); ++k)
            if (v.terms[k].shift) first = k;
        const CkValue::Term& t = v.terms[first];
        i64 disp = v.disp;
        if (t.loc < 0) {
            a_.mov_rm(r, spill_mem(t.loc), t.wide);
        } else if (v.terms.size() == 1 && !t.shift && t.wide && disp) {
            return a_.lea(r, Mem{static_cast<Reg>(t.loc), NoReg, 1, i32(disp)});
        } else {
            a_.mov_rr(r, static_cast<Reg>(t.loc), t.wide);
        }
        if (t.shift) a_.shift_i(Shift::Shl, r, t.shift, true);
        for (usize k = 0; k < v.terms.size(); ++k) {
            if (k == first) continue;
            const CkValue::Term& u = v.terms[k];
            if (u.loc >= 0) a_.alu_rr(Alu::Add, r, static_cast<Reg>(u.loc), true);
            else a_.alu_rm(Alu::Add, r, spill_mem(u.loc), true);
        }
        if (disp) a_.alu_ri(Alu::Add, r, i32(disp), true);
    }
    // The distance between two values, if it is always the same.
    static bool ck_apart(const CkValue& a, const CkValue& b, i64& distance) {
        if (a.sym != b.sym || a.frame != b.frame || a.terms.size() != b.terms.size()) return false;
        for (usize k = 0; k < a.terms.size(); ++k)
            if (a.terms[k].loc != b.terms[k].loc || a.terms[k].shift != b.terms[k].shift || a.terms[k].wide != b.terms[k].wide) return false;
        distance = a.disp - b.disp;
        return true;
    }

    // Does a check read v? Its slow path finds values in registers and stack slots only.
    bool ck_reads(const Inst* v) const {
        return any_of(uses_[v->id], [&](const Inst* u) {
            return is_check(u) || (Fold::reads_operands(skip_[u->id]) && ck_reads(u));
        });
    }
    // Does a check read o only on its slow path? Such a use does not deserve a register.
    bool cold_use(const Inst* i, const Inst* o) const {
        if (i->op != Op::Check) return false;
        auto part = [&](auto& self, const Inst* v) -> bool {
            return v == o || (Fold::reads_operands(skip_[v->id]) && any_of(v->ops, [&](const Inst* x) { return self(self, x); }));
        };
        switch (check_mode(i)) {
            case CheckMode::Full: return !part(part, i->ops[0]);
            case CheckMode::Head: return !part(part, i->ops[1]);
            case CheckMode::Word: return i->ops[2] != o;
            case CheckMode::Range: return !part(part, i->ops[2]) && !part(part, i->ops[3]);
            case CheckMode::At:
            case CheckMode::Need: return i->ops[2] != o && (i->ops.size() > 3 ? i->ops[3] != o : !part(part, i->ops[1]));
        }
        return false;
    }
    // Does a check stand for a write? See check_site.
    bool ck_writes(u32 site) const {
        if (!site) return false;
        if (site < check_own_site) return mod_.strings[site - 1].starts_with('w');
        const Vec<u8>& s = f_.local_consts[site - check_own_site];
        return StringView(reinterpret_cast<const char*>(s.data()), s.size()).find("\nw") != StringView::npos;
    }
    static bool ck_one(const CkValue& v) {
        return v.terms.size() == 1 && !v.sym && !v.frame && !v.terms[0].shift && v.terms[0].wide;
    }
    static bool ck_constant(const CkValue& v) { return v.terms.empty() && !v.sym && !v.frame; }
    static bool ck_direct(const CkValue& v) {
        return !v.sym && !v.frame && !v.terms.empty() && !any_of(v.terms, [](const CkValue::Term& t) { return t.shift || !t.wide; });
    }
    static bool ck_touches(const CkValue& v, Reg r) {
        return any_of(v.terms, [&](const CkValue::Term& t) { return t.loc == r; });
    }
    // r op= v, which is a constant or one register or slot
    void ck_with(Alu op, Reg r, const CkValue& v) {
        if (ck_constant(v)) return a_.alu_ri(op, r, i32(min<i64>(v.disp, INT32_MAX)), true);
        if (!ck_one(v) || v.disp) fatal("internal: a check has an operand that is no value in %s", codegen_fn);
        if (const i32 l = v.terms[0].loc; l >= 0) a_.alu_rr(op, r, static_cast<Reg>(l), true);
        else a_.alu_rm(op, r, spill_mem(l), true);
    }
    // r -= v, which is direct
    void ck_less(Reg r, const CkValue& v) {
        if (v.disp) a_.alu_ri(Alu::Sub, r, i32(v.disp), true);
        for (const CkValue::Term& t : v.terms)
            if (t.loc >= 0) a_.alu_rr(Alu::Sub, r, static_cast<Reg>(t.loc), true);
            else a_.alu_rm(Alu::Sub, r, spill_mem(t.loc), true);
    }
    // From an address to its entry in the table of the ends of large objects, as [r * 8]
    static void ck_table_entry(Asm& a, Reg r) {
        a.shift_i(Shift::Shr, r, 8, true);
        a.rr({0x0F, 0xBA}, 5, r, true), a.byte(40);
    }
    bool ck_written(const Inst* i) const {
        return any_of(uses_[i->id], [&](const Inst* u) { return u->op == Op::Check && ck_writes(check_site(u)); });
    }

    // r = the number that the table has for v. If only a type says that v is a multiple of 8, this looks first.
    void ck_number(Reg r, const CkValue& v, u8 known, bool writes, SmallVec<usize, 4>& jumps) {
        const bool looks = known == 3, one = ck_one(v) && v.disp % 8 == 0 && fits_i32(v.disp);
        const i32 l = one ? v.terms[0].loc : -1, disp = one ? i32(v.disp / 4) : 0;
        if (l >= 0 && looks) a_.test_ri(static_cast<Reg>(l), 7), jumps.push_back(a_.jcc(CNE));
        if (l >= 0 && bmi2_ && (looks || ck_turns(known))) {
            a_.vex_rr(3, 3, 0xF0, r, 0, l, false, true), a_.byte(3);  // rorx
            return ck_entry(r, r, disp, writes);
        }
        if (l >= 0) a_.mov_rr(r, static_cast<Reg>(l), true);
        else if (one) a_.mov_rm(r, spill_mem(v.terms[0].loc), true);
        else ck_load(r, v);
        if (l < 0 && looks) a_.test_ri(r, 7), jumps.push_back(a_.jcc(CNE));
        a_.shift_i(Shift::Shr, r, 3, true);
        ck_entry(r, r, disp, writes);
    }
    // One instruction that copies and turns the pointer by 3 bits does for a multiple of 4: the entry is at twice that, where
    // the bit that comes in at the top is lost. Any other pointer would fault. That takes long, so it has to be one that
    // nobody has, and not just one that nobody should have.
    static bool ck_turns(u8 known) { return known & check_solid && (known & 3) >= 2 && check_rest(known) % 4 == 0; }
    void ck_entry(Reg r, Reg index, i32 disp, bool writes) {
        a_.rm({0x0F, u8(writes ? 0xBF : 0xB7)}, r, Mem{r, index, 1, disp}, writes, false, ck_gs);
    }

    // The code for the case that a check does not pass. It is noted here how that finds everything.
    CkCold& ck_later(Inst* i, SmallVec<usize, 4> jumps) {
        CkCold c;
        c.jumps = std::move(jumps), c.avail = i->op == Op::Avail, c.site = c.avail ? 0 : check_site(i);
        ck_describe(i->ops[!c.avail], 0, c.base);
        if (!c.avail) ck_describe(i->ops[0], 0, c.addr);
        if (Inst* n = c.avail ? nullptr : check_var_size(i)) ck_describe(n, 0, c.size);
        else c.size.disp = check_size(i);
        c.written = ck_writes(c.site);
        c.parked = gpr_saved_ || gpr1_saved_ || gpr2_saved_;
        c.back = a_.pos();
        ck_cold_.push_back(std::move(c));
        return ck_cold_.back();
    }
    // What it needs to look up v closely, with r as a register for that. If there is none yet, it takes one that is unused.
    void ck_look(CkCold& c, Reg r, const CkValue& v, u8 known, i32 need) {
        bool saved = false;
        if (r == NoReg) r = pick_gpr_tmp(R11, gpr1_park(), saved, true, true);
        c.result = r, c.look = v, c.aligned = known, c.need = need;
        if (r == NoReg || (ck_exact(known) && !c.apart && !c.front)) return;
        const Reg first = tmp1_gpr_;
        if (first == NoReg) tmp1_gpr_ = r;
        c.scratch = pick_gpr_tmp(R11, gpr1_park(), saved, true, true);
        if (c.scratch == r) c.scratch = NoReg;
        tmp1_gpr_ = first;
    }
    // Is the number of the table exact for this pointer?
    static bool ck_exact(u8 known) { return (known & 7) == (3 | check_sure); }

    void emit_check(Inst* i) {
        switch (check_mode(i)) {
            case CheckMode::Full: return emit_ck_full(i);
            case CheckMode::Head:
            case CheckMode::At: return emit_ck_left(i);
            case CheckMode::Need: return emit_ck_need(i);
            case CheckMode::Word: return emit_ck_word(i);
            case CheckMode::Range: return emit_ck_range(i);
        }
    }
    // Head and At: is there enough behind the pointer, or behind it plus a distance?
    void emit_ck_left(Inst* i) {
        Inst *x = check_mode(i) == CheckMode::At ? i->ops[2] : nullptr, *w = x && i->ops.size() > 3 ? i->ops[3] : nullptr;
        const bool used = !uses_[i->id].empty(), writes = ck_writes(check_site(i)) || (used && ck_written(i));
        const u8 known = i->align_log;
        const i32 least = i32(check_need(i) + check_excess(known));
        CkValue addr, base, past;
        ck_describe(i->ops[0], 0, addr), ck_describe(i->ops[1], 0, base);
        if (x) ck_describe(x, 0, past);
        Reg d = used ? dest(i, STmp) : scratch1(), t = d;
        if (ck_touches(addr, d) || ck_touches(base, d) || ck_touches(past, d)) t = scratch1();
        SmallVec<usize, 4> jumps;
        const bool varies = !ck_constant(past), negative = varies && known_umax(x) > u64(INT64_MAX);
        const bool before = !varies && past.disp < 0;
        if (before && past.disp % 8 == 0 && -past.disp < ck_most / 2 && ck_loads(addr) && ck_direct(base) && ck_loads(base)) {
            // In front of the pointer: what counts is the number there, if the object goes on up to the pointer. See emit_ck_full.
            ck_number(t, addr, known, writes, jumps);
            a_.alu_ri(Alu::Cmp, t, i32(max<i64>(check_need(i), -past.disp) + check_excess(known)), true), jumps.push_back(a_.jcc(CL));
        } else if (past.disp < 0 || (!w && !ck_loads(base))) {
            jumps.push_back(a_.jmp());
        } else {
            if (negative && used) {
                const i32 l = past.terms[0].loc;
                if (l >= 0) a_.test_rr(static_cast<Reg>(l), static_cast<Reg>(l), true);
                else a_.alu_mi(Alu::Cmp, spill_mem(l), 0, true);
                jumps.push_back(a_.jcc(CS));
            }
            if (w && spilled(w)) a_.mov_rm(t, spill_mem(loc_[w->id]), true);
            else if (w) a_.mov_rr(t, reg_of(w), true);
            else ck_number(t, base, known, writes, jumps);
            if (negative && !used) {
                // As many distances are right as this leaves, and a negative one is too large.
                a_.alu_ri(Alu::Sub, t, least - 1, true), jumps.push_back(a_.jcc(CLE));
                ck_with(Alu::Cmp, t, past), jumps.push_back(a_.jcc(CBE));
            } else {
                if (varies || past.disp) ck_with(Alu::Sub, t, past);
                a_.alu_ri(Alu::Cmp, t, least, x || used || writes), jumps.push_back(a_.jcc(CL));
            }
        }
        CkCold& c = ck_later(i, std::move(jumps));
        c.word = used, c.written = writes, c.past = past, c.front = negative || before;
        c.lower = any_of(uses_[i->id], [&](const Inst* u) {
            return check_mode(u) == CheckMode::Need || check_need(u) - check_size(u) < check_need(i) - check_size(i);
        });
        ck_look(c, t, base, known, i32(check_need(i)));
        if (t != d) a_.mov_rr(d, t, true);
        if (used) finish(i, d);
    }
    // Need: the same with the distance on the other side of the comparison, where a loop has it ready.
    void emit_ck_need(Inst* i) {
        Inst* w = i->ops.size() > 3 ? i->ops[3] : nullptr;
        const u8 known = i->align_log;
        const bool writes = ck_writes(check_site(i));
        CkValue base, least;
        ck_describe(i->ops[1], 0, base), ck_describe(i->ops[2], 0, least);
        SmallVec<usize, 4> jumps;
        Reg t = NoReg;
        if (w && !spilled(w)) {
            ck_with(Alu::Cmp, reg_of(w), least), jumps.push_back(a_.jcc(CL));
        } else if (w || ck_loads(base)) {
            t = scratch1();
            if (w) a_.mov_rm(t, spill_mem(loc_[w->id]), true);
            else ck_number(t, base, known, writes, jumps);
            ck_with(Alu::Cmp, t, least), jumps.push_back(a_.jcc(CL));
        } else {
            jumps.push_back(a_.jmp());
        }
        CkCold& c = ck_later(i, std::move(jumps));
        c.apart = true;
        ck_look(c, t, base, known, i32(check_size(i)));
    }
    // Word: compares with the number that another check left.
    void emit_ck_word(Inst* i) {
        Inst* w = i->ops[2];
        const i32 least = i32(check_need(i) + check_excess(w->align_log));
        if (spilled(w)) a_.alu_mi(Alu::Cmp, spill_mem(loc_[w->id]), least, true);
        else a_.alu_ri(Alu::Cmp, reg_of(w), least, true);
        SmallVec<usize, 4> jumps;
        jumps.push_back(a_.jcc(CL));
        CkCold& c = ck_later(i, std::move(jumps));
        i64 apart = 0;
        if (check_mode(w) == CheckMode::Head && ck_apart(c.addr, c.base, apart))
            ck_look(c, NoReg, CkValue(c.base), w->align_log, i32(apart + check_size(i)));
    }
    void emit_ck_range(Inst* i) {
        Inst *x = i->ops[2], *k = i->ops[3];
        bool w = x->ty != Ty::I32;
        SmallVec<usize, 4> jumps;
        if (x->is_const() && k->is_const()) {
            if (u64(x->imm) < u64(k->imm)) return;
            jumps.push_back(a_.jmp());
        } else if (is_imm32(x) && skip_[x->id] == Fold::Remat) {
            if (spilled(k)) a_.alu_mi(Alu::Cmp, spill_mem(loc_[k->id]), i32(x->imm), w);
            else a_.alu_ri(Alu::Cmp, get_gpr(k, GTmp), i32(x->imm), w);
        } else if (is_imm32(k) && skip_[k->id] == Fold::Remat) {
            if (spilled(x)) a_.alu_mi(Alu::Cmp, spill_mem(loc_[x->id]), i32(k->imm), w);
            else a_.alu_ri(Alu::Cmp, get_gpr(x, GTmp), i32(k->imm), w);
        } else if (spilled(k)) {
            a_.alu_rm(Alu::Cmp, get_gpr(x, GTmp), spill_mem(loc_[k->id]), w);
        } else {
            Reg r = get_gpr(x, GTmp);
            a_.alu_rr(Alu::Cmp, r, get_gpr(k, STmp), w);
        }
        if (jumps.empty()) {
            // The registers that the comparison borrowed go back before the jump: a move leaves the flags alone.
            release_tmps();
            jumps.push_back(a_.jcc(is_imm32(x) && skip_[x->id] == Fold::Remat ? CBE : CAE));
        }
        CkCold& c = ck_later(i, std::move(jumps));
        if (check_var_size(i) || known_umax(x) <= u64(w ? INT64_MAX : INT32_MAX)) return;
        c.front = c.only = true;
        ck_look(c, NoReg, CkValue(c.addr), 0, i32(check_size(i)));
    }
    // An access in front of the pointer, such as to the size in front of the data of a vector: the pointer is in the same
    // object, or at its end, if that goes on up to it. No object starts where another ends.
    void emit_ck_full(Inst* i) {
        CkValue addr, base;
        ck_describe(i->ops[0], 0, addr), ck_describe(i->ops[1], 0, base);
        i64 apart = 0;
        SmallVec<usize, 4> jumps;
        const i64 n = check_size(i);
        const bool varies = !ck_apart(addr, base, apart);
        if (!n || !ck_loads(addr) || apart < -ck_most / 2 || apart > check_max_need) {
            jumps.push_back(a_.jmp());
            ck_later(i, std::move(jumps));
            return;
        }
        const Reg t = scratch1();
        const bool writes = ck_writes(check_site(i));
        u8 known = apart < 0 ? check_aligned_at(i->align_log, apart) : i->align_log;
        if (!(known & check_sure) && known != 3) known = 0;
        const i64 need = apart < 0 ? max(n, -apart) : apart + n;
        if (apart < 0) {
            ck_number(t, addr, known, writes, jumps);
            a_.alu_ri(Alu::Cmp, t, i32(need + check_excess(known)), writes);
            jumps.push_back(a_.jcc(CL));
        } else {
            jumps.push_back(a_.jmp());
        }
        CkCold& c = ck_later(i, std::move(jumps));
        c.apart = c.front = varies;
        ck_look(c, t, apart < 0 ? addr : base, known, i32(need));
    }
    // How many offsets from the pointer an access of n bytes can have. Without n: how many bytes are in front of the pointer,
    // or 0 if that takes longer to find out.
    void emit_avail(Inst* i) {
        const i64 n = check_size(i);
        const u8 known = i->align_log;
        CkValue base;
        ck_describe(i->ops[0], 0, base);
        Reg d = dest(i, STmp), t = ck_touches(base, d) ? scratch1() : d;
        SmallVec<usize, 4> jumps;
        if (!ck_loads(base) || n > ck_most / 2) {
            jumps.push_back(a_.jmp());
        } else if (!n) {
            ck_load(t, base), a_.shift_i(Shift::Shr, t, 3, true);
            for (i32 disp : {0, -2}) {
                a_.byte(ck_gs), a_.rm({0x83}, int(Alu::Cmp), Mem{t, t, 1, disp}, false, false, 0x66), a_.byte(0);
                jumps.push_back(a_.jcc(disp ? CNE : CE));
            }
            a_.alu_rr(Alu::Xor, t, t, false);
        } else if (ck_exact(known)) {
            // Room for one access, and the number is not the largest there is.
            const i32 less = i32(n + check_excess(known));
            ck_number(t, base, known, false, jumps);
            a_.alu_ri(Alu::Sub, t, less, false), a_.alu_ri(Alu::Cmp, t, ck_most - less, false);
            jumps.push_back(a_.jcc(CAE));
            a_.alu_ri(Alu::Add, t, 1, false);
        } else {
            bool saved = false;
            const Reg q = pick_gpr_tmp(R11, gpr1_park(), saved, true, true);
            if (q == NoReg || q == t) {
                jumps.push_back(a_.jmp());
            } else {
                ck_load(t, base), a_.mov_rr(q, t, false);
                a_.shift_i(Shift::Shr, t, 3, true), a_.alu_ri(Alu::And, q, 7, false);
                ck_entry(t, t, 0, false);
                a_.alu_rr(Alu::Sub, t, q, false);
                a_.alu_ri(Alu::Sub, t, i32(n), false), a_.alu_ri(Alu::Cmp, t, ck_most - 7 - i32(n), false);
                jumps.push_back(a_.jcc(CAE));
                a_.alu_ri(Alu::Add, t, 1, false);
            }
        }
        CkCold& c = ck_later(i, std::move(jumps));
        ck_look(c, t, base, known, 0);
        if (t != d) a_.mov_rr(d, t, true);
        finish(i, d);
    }
    // What the first look did not decide. Returns where this code starts.
    usize emit_ck_cold() {
        const usize start = a_.pos();
        if (!ck_cold_.empty() && (!ck_slow_ || !ck_avail_)) fatal("internal: a check in %s, without the functions that checks call", codegen_fn);
        for (CkCold& c : ck_cold_) emit_ck_cold(c);
        ck_cold_.clear();
        return start;
    }
    void emit_ck_cold(CkCold& c) {
        for (usize j : c.jumps) pos_fix_.push_back({j, a_.pos()});
        const i32 delta = rsp_delta_;
        const Reg r = c.result;
        if (c.size.terms.empty() && c.size.disp) {
            if (r != NoReg && !c.only && ck_direct(c.look) && ck_loads(c.look) && c.past.disp >= 0 && (!c.apart || ck_loads(c.addr)))
                ck_look_closely(c);
            if (c.front && (r != NoReg || !c.parked) && ck_loads(c.addr) && ck_direct(c.base) && ck_loads(c.base))
                ck_look_in_front(c);
        }
        if (c.avail && !c.size.disp && r != NoReg && ck_loads(c.base)) ck_look_behind(c);
        if (c.avail && ck_one(c.base) && !c.base.disp) {
            // Nothing is there behind a null pointer. Loops that do not run have one.
            const i32 l = c.base.terms[0].loc;
            if (l >= 0) a_.test_rr(static_cast<Reg>(l), static_cast<Reg>(l), true);
            else a_.alu_mi(Alu::Cmp, spill_mem(l), 0, true);
            usize some = a_.jcc(CNE);
            a_.alu_rr(Alu::Xor, r, r, false);
            pos_fix_.push_back({a_.jmp(), c.back});
            pos_fix_.push_back({some, a_.pos()});
        }
        if (c.parked) a_.lea(RSP, Mem{RSP, NoReg, 1, -128}), rsp_delta_ += 128;
        if (c.avail) {
            ck_push(c.base), ck_push(c.size);
            out_.calls.push_back({a_.call(), ck_avail_});
            a_.pop(r);
        } else {
            ck_push(c.addr), ck_push(c.base), ck_push(c.size), ck_push_site(c.site);
            out_.calls.push_back({a_.call(), ck_slow_});
            if (c.word) a_.pop(r), ck_left_at(c);
            else a_.lea(RSP, Mem{RSP, NoReg, 1, 8});
        }
        if (c.parked) a_.lea(RSP, Mem{RSP, NoReg, 1, 128});
        rsp_delta_ = delta;
        pos_fix_.push_back({a_.jmp(), c.back});
    }
    // How much is in front of a pointer into a large object? At least as much as from where the same object is still known to be.
    void ck_look_behind(CkCold& c) {
        const Reg r = c.result, q = c.scratch == NoReg ? ck_unused(c) : c.scratch;
        const Mem kept = red_zone(park_edge_gpr);
        if (c.scratch == NoReg) a_.mov_mr(kept, q, 8);
        ck_load(q, c.base), ck_table_entry(a_, q);
        a_.rm({0x8B}, r, Mem{NoReg, q, 8, 0}, true, false, ck_ends_prefix);
        a_.test_rr(r, r, true);
        const usize none = a_.jcc(CLE);  // negative: no address, see __ftl_ck_step_over
        SmallVec<usize, 2> found;
        for (i32 n : {65536, 4096}) {
            a_.alu_rm(Alu::Cmp, r, Mem{NoReg, q, 8, -n / 32}, true);
            const usize other = a_.jcc(CNE);
            a_.mov_ri(r, n, true), found.push_back(a_.jmp());
            pos_fix_.push_back({other, a_.pos()});
        }
        pos_fix_.push_back({none, a_.pos()});
        if (c.scratch == NoReg) a_.mov_rm(q, kept, true);
        const usize call = a_.jmp();
        for (usize j : found) pos_fix_.push_back({j, a_.pos()});
        if (c.scratch == NoReg) a_.mov_rm(q, kept, true);
        pos_fix_.push_back({a_.jmp(), c.back});
        pos_fix_.push_back({call, a_.pos()});
    }
    // Jumps back if a table says that the check passes.
    void ck_look_closely(CkCold& c) {
        const Reg r = c.result;
        const bool exact = ck_exact(c.aligned), saves = (!exact || c.apart) && c.scratch == NoReg;
        const Reg q = saves ? ck_unused(c) : c.scratch;
        const Mem kept = red_zone(park_edge_gpr);
        SmallVec<usize, 8> no;
        // r is what is left of the object behind the pointer. Is that enough?
        auto decide = [&] {
            if (c.avail) {
                a_.alu_ri(Alu::Sub, r, i32(c.size.disp - 1), true), no.push_back(a_.jcc(CLE));
            } else if (c.apart) {
                a_.alu_ri(Alu::Sub, r, c.need, true), no.push_back(a_.jcc(CL));
                ck_load(q, c.addr), ck_less(q, c.base);
                a_.alu_rr(Alu::Cmp, q, r, true);
                if (saves) a_.mov_rm(q, kept, true);
                no.push_back(a_.jcc(CA));
            } else {
                if (!ck_constant(c.past)) {
                    no.push_back(a_.jcc(CLE));
                    ck_with(Alu::Cmp, r, c.past), no.push_back(a_.jcc(CB));
                }
                if (!ck_constant(c.past) || c.past.disp) ck_with(Alu::Sub, r, c.past);
                a_.alu_ri(Alu::Cmp, r, c.need, true), no.push_back(a_.jcc(CL));
                if (const u32 more = check_excess(c.aligned); c.word && more) a_.alu_ri(Alu::Add, r, i32(more), true);
            }
            pos_fix_.push_back({a_.jmp(), c.back});
        };
        if (saves) a_.mov_mr(kept, q, 8);
        ck_load(r, c.look);
        if (!exact) a_.mov_rr(q, r, false);
        a_.shift_i(Shift::Shr, r, 3, true);
        ck_entry(r, r, 0, c.written);
        if (!exact) a_.alu_ri(Alu::And, q, 7, false);
        a_.alu_ri(Alu::Cmp, r, ck_most, false);
        usize large = a_.jcc(c.written ? CE : CAE);
        if (!exact) {
            a_.alu_rr(Alu::Sub, r, q, true);
            if (saves) a_.mov_rm(q, kept, true);
            decide();
        }
        no.push_back(a_.jmp());
        pos_fix_.push_back({large, a_.pos()});
        if (saves) a_.mov_rm(q, kept, true);
        ck_load(r, c.look), ck_table_entry(a_, r);
        a_.rm({0x8B}, r, Mem{NoReg, r, 8, 0}, true, false, ck_ends_prefix);
        ck_less(r, c.look);
        decide();
        for (usize j : no) pos_fix_.push_back({j, a_.pos()});
    }
    // The result has what the object has left at the address, and gets the number for the pointer. The access is right, but the
    // pointer may be one to before the object. Then the number only fits what comes after this access.
    void ck_left_at(const CkCold& c) {
        const i64 more = c.need - c.size.disp + check_excess(c.aligned);
        if (c.lower) a_.alu_rr(Alu::Xor, c.result, c.result, false);
        else if (more) a_.alu_ri(Alu::Add, c.result, i32(more), true);
    }
    // The same for an access in front of the pointer, as in a loop that goes backwards: it is right if its object goes on up to
    // the pointer, since no object starts where another ends.
    void ck_look_in_front(CkCold& c) {
        const bool saves_r = c.result == NoReg, saves_q = c.scratch == NoReg;
        const Reg r = saves_r ? ck_unused(c) : c.result, q = saves_q ? ck_unused(c, r) : c.scratch;
        const Mem kept_r = red_zone(park_gpr1), kept_q = red_zone(park_edge_gpr);
        SmallVec<usize, 4> no;
        auto restore = [&] {
            if (saves_r) a_.mov_rm(r, kept_r, true);
            if (saves_q) a_.mov_rm(q, kept_q, true);
        };
        auto pass = [&] {
            if (c.word) ck_left_at(c);
            restore();
            pos_fix_.push_back({a_.jmp(), c.back});
        };
        if (saves_r) a_.mov_mr(kept_r, r, 8);
        if (saves_q) a_.mov_mr(kept_q, q, 8);
        ck_load(r, c.addr), a_.mov_rr(q, r, false);
        a_.shift_i(Shift::Shr, r, 3, true);
        ck_entry(r, r, 0, c.written);
        a_.alu_ri(Alu::And, q, 7, false);
        a_.alu_ri(Alu::Cmp, r, ck_most, false);
        const usize large = a_.jcc(c.written ? CE : CAE);
        a_.alu_rr(Alu::Sub, r, q, true);
        a_.alu_ri(Alu::Cmp, r, i32(c.size.disp), true), no.push_back(a_.jcc(CL));
        // Is 0 <= base - addr <= r? The same, turned around, so that only the base has to be in registers.
        ck_load(q, c.addr), a_.alu_rr(Alu::Add, q, r, true), ck_less(q, c.base);
        a_.alu_rr(Alu::Cmp, q, r, true), no.push_back(a_.jcc(CA));
        pass();
        // A large object, or memory without objects: there the other table has the same for both.
        pos_fix_.push_back({large, a_.pos()});
        for (bool at : {true, false}) {
            const Reg to = at ? r : q;
            ck_load(to, at ? c.addr : c.base), ck_table_entry(a_, to);
            a_.rm({0x8B}, to, Mem{NoReg, to, 8, 0}, true, false, ck_ends_prefix);
        }
        a_.alu_rr(Alu::Cmp, r, q, true), no.push_back(a_.jcc(CNE));
        ck_load(q, c.addr), a_.alu_rr(Alu::Sub, r, q, true);
        a_.alu_ri(Alu::Cmp, r, i32(c.size.disp), true), no.push_back(a_.jcc(CL));
        pass();
        for (usize j : no) pos_fix_.push_back({j, a_.pos()});
        restore();
    }
    static Reg ck_unused(const CkCold& c, Reg other = NoReg) {
        for (Reg x : {RAX, RCX, RDX, RSI, RDI, R8, R9, R10})
            if (x != c.result && x != c.scratch && x != other && !ck_touches(c.addr, x) && !ck_touches(c.base, x) && !ck_touches(c.past, x) && !ck_touches(c.look, x)) return x;
        fatal("internal: no register is unused in %s", codegen_fn);
    }

    // The compiler loses track of a local variable: a pointer finds out its size from the table. Its numbers are there from the
    // start of the function to its end.
    void enter_locals(bool alive) {
        if (lost_.empty()) return;
        const bool keep = wrap_ && !r11_unused();
        const Mem kept{RSP, NoReg, 1, -8};
        if (keep) a_.mov_mr(kept, R11, 8);
        const i32 first = alloca_off_[lost_[0]->id];
        a_.lea(R11, frame_mem(first)), a_.shift_i(Shift::Shr, R11, 3, true);
        // The last instruction for one of them can write a 0 too many, where the next one starts. That comes later.
        for (usize x = lost_.size(); x-- > 0;) {
            const Inst* a = lost_[x];
            const i64 n = a->imm, k = (n + 7) / 8;
            const i32 at = (alloca_off_[a->id] - first) / 4;
            auto number = [&](i64 j) { return u32(j < k ? min<i64>(n - 8 * j, ck_most) : 0); };
            for (i64 j = 0; j < k;) {
                const Mem m{R11, R11, 1, at + i32(2 * j)};
                const bool wide = !alive && k - j >= 3;
                a_.rm({0xC7}, 0, m, wide, false, ck_gs), a_.u32le(alive ? number(j) | number(j + 1) << 16 : 0);
                j += wide ? 4 : 2;
            }
        }
        if (keep) a_.mov_rm(R11, kept, true);
    }
