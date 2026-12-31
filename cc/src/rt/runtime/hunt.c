// -fhunt: the program looks for inputs that break it, on all cores (the other half is ir/hunt.cpp). Each worker runs the program
// up to where it first looks at its input, and forks it there again and again, each time with another one. The compiler counts
// which blocks run. An input that gets somewhere new is kept, and new ones are made from those that are kept and from the words
// in the program. Nothing that the program does there reaches anybody else.
//
// HUNT_SECONDS, HUNT_GIVEN (a file with inputs), HUNT_KEEP (a file for all that is kept), HUNT_OUT (a folder for those that break
// it). HUNT_REPLAY: runs each input that was given once and says what came of it, in place of looking for more.
#define __FTL_HUNT_LONGEST 65536
#define __FTL_HUNT_KEPT 65536
#define __FTL_HUNT_BUGS 256
#define __FTL_HUNT_WORKERS 256
#define __FTL_HUNT_FILE 500
#define __FTL_HUNT_PATH "/proc/self/fd/500"
#define __FTL_HUNT_ADD(x, n) __atomic_fetch_add(&(x), n, __ATOMIC_RELAXED)
#define __FTL_HUNT_GET(x) __atomic_load_n(&(x), __ATOMIC_ACQUIRE)
#define __FTL_HUNT_PUT(x, v) __atomic_store_n(&(x), v, __ATOMIC_RELEASE)
#define __FTL_HUNT_TICKS 1057  // the instruction rdtsc

// From the compiler: how often each block ran, and the words, each with its length before it. The last one has length 0.
struct __ftl_hunt_blocks { unsigned char* hits; unsigned long places; const unsigned char* words; };
struct __ftl_hunt_blocks __ftl_hunt_table;
void __ftl_hunt_program(int c, char** v, char** e);
struct __ftl_hunt_input { unsigned long at; unsigned size, us; };  // size: and 1 more. 0: it is not there yet
struct __ftl_hunt_bug { unsigned long at; unsigned size; int done, when; char what[240]; };
struct __ftl_hunt_seat { char what[240], said[200]; int asks; unsigned long changes; };  // of a worker. asks: its program has come to its input. changes: of the heap
struct __ftl_hunt_shared {
  unsigned long tried, used, places;
  unsigned kept, bugs;
  int stop, slow, lock;
  struct __ftl_hunt_input input[__FTL_HUNT_KEPT];
  struct __ftl_hunt_bug bug[__FTL_HUNT_BUGS];
  struct __ftl_hunt_seat seat[__FTL_HUNT_WORKERS];
};
static struct __ftl_hunt_shared* __ftl_hunt_all;
static unsigned char* __ftl_hunt_bytes;
static unsigned char* __ftl_hunt_seen;
static unsigned char __ftl_hunt_now[__FTL_HUNT_LONGEST];
static unsigned char __ftl_hunt_best[__FTL_HUNT_LONGEST];
static unsigned char __ftl_hunt_try[__FTL_HUNT_LONGEST];
static int __ftl_hunt_me;
static int __ftl_hunt_child;
static long __ftl_hunt_parent;
static int __ftl_hunt_status;
static int __ftl_hunt_out = -1;  // what the program writes, when it is replayed
static int __ftl_hunt_tell;
static unsigned long __ftl_hunt_dice;
static unsigned long __ftl_hunt_begun;
static unsigned long __ftl_hunt_ticks;
static long __ftl_hunt_changes;  // of the heap, before this run
static const unsigned char* __ftl_hunt_word[65536];
static int __ftl_hunt_words;

static unsigned long __ftl_hunt_clock(void) {
  long t[2];
  __builtin_syscall(__FTL_NR_clock_gettime, 1, t);
  return (unsigned long)t[0] * 1000000 + (unsigned long)t[1] / 1000;
}
__attribute__((noreturn)) static void __ftl_hunt_quit(int code) {
  __builtin_syscall(__FTL_NR_exit_group, code);
  __builtin_unreachable();
}
static void* __ftl_hunt_map(unsigned long n) {  // for all of them
  static const char no[] = "cannot reserve addresses\n";
  long p = __builtin_syscall(__FTL_NR_mmap, 0, n, 3, 0x4021, -1, 0);
  if (p < 0 && p > -4096) __builtin_syscall(__FTL_NR_write, 2, no, sizeof no - 1), __ftl_hunt_quit(1);
  if (n >= 1UL << 30) __ftl_ck_own[__ftl_ck_owned].start = (unsigned long)p, __ftl_ck_own[__ftl_ck_owned++].size = n;
  return (void*)p;
}
static unsigned long __ftl_hunt_roll(unsigned long n) {
  unsigned long d = __ftl_hunt_dice;
  d ^= d << 13, d ^= d >> 7, d ^= d << 17;
  return __ftl_hunt_dice = d, n ? (d >> 11) % n : 0;
}
static unsigned __ftl_hunt_kept(void) {
  unsigned n = __FTL_HUNT_GET(__ftl_hunt_all->kept);
  return n < __FTL_HUNT_KEPT ? n : __FTL_HUNT_KEPT;
}
static void __ftl_hunt_keep(const unsigned char* d, unsigned n, unsigned us) {
  unsigned k = __FTL_HUNT_ADD(__ftl_hunt_all->kept, 1);
  if (k >= __FTL_HUNT_KEPT) return;
  struct __ftl_hunt_input* i = &__ftl_hunt_all->input[k];
  i->at = __FTL_HUNT_ADD(__ftl_hunt_all->used, n), i->us = us;
  memcpy(__ftl_hunt_bytes + i->at, d, n), __FTL_HUNT_PUT(i->size, n + 1);
}
// Did the last run get somewhere new? Or somewhere more often: once, twice, 3, 4, 8, 16, 32 or 128 times.
static int __ftl_hunt_fresh(int mark) {
  int is = 0;
  const unsigned char* hits = __ftl_hunt_table.hits;
  for (unsigned long k = 0; k < __ftl_hunt_table.places; k += 8) {
    if (!*(unsigned long*)(hits + k)) continue;
    for (unsigned long j = k; j < k + 8; ++j) {
      unsigned n = hits[j], b = n < 4 ? (1u << n) >> 1 : n < 8 ? 8 : n < 16 ? 16 : n < 32 ? 32 : n < 128 ? 64 : 128;
      if (!(b & ~__ftl_hunt_seen[j])) continue;
      is = 1;
      if (mark && !__atomic_fetch_or(&__ftl_hunt_seen[j], (unsigned char)b, __ATOMIC_RELAXED)) __FTL_HUNT_ADD(__ftl_hunt_all->places, 1);
    }
  }
  return is;
}

static int __ftl_hunt_late(void) { return (__ftl_hunt_status & 127) == 14 || (__ftl_hunt_status & 127) == 27; }
// 0, or what went wrong. It comes back in the child as well: *us is ~0 then
static const char* __ftl_hunt_run(const unsigned char* d, unsigned n, long limit, unsigned* us) {
  struct __ftl_hunt_seat* s = &__ftl_hunt_all->seat[__ftl_hunt_me];
  s->what[0] = s->said[0] = 0, s->changes = 0, __ftl_hunt_status = 0;
  if (__builtin_syscall(__FTL_NR_pwrite64, __FTL_HUNT_FILE, d, n, 0) != (long)n || __builtin_syscall(__FTL_NR_ftruncate, __FTL_HUNT_FILE, n)) return 0;
  __builtin_syscall(__FTL_NR_lseek, __FTL_HUNT_FILE, 0, 0), memset(__ftl_hunt_table.hits, 0, __ftl_hunt_table.places);
  unsigned long t = __ftl_hunt_clock();
  long pid = __builtin_syscall(__FTL_NR_clone, 17, 0, 0, 0, 0);
  if (!pid) {
    long after[4] = {0, 0, limit / 1000000, limit % 1000000}, late[4] = {0, 0, 5, 0};
    __builtin_syscall(__FTL_NR_setitimer, 2, after, 0), __builtin_syscall(__FTL_NR_setitimer, 0, late, 0);  // of computing, and of waiting
    __ftl_hunt_child = 1, __ftl_hunt_changes = __ftl_ck_changes, *us = ~0u;
    return 0;
  }
  if (pid < 0) return 0;
  int state = 0;
  while (__builtin_syscall(__FTL_NR_wait4, pid, &state, 0, 0) == -4) {}
  __FTL_HUNT_ADD(__ftl_hunt_all->tried, 1), *us = (unsigned)(__ftl_hunt_clock() - t), __ftl_hunt_status = state;
  int by = state & 127;
  if (!s->what[0] && by && !__ftl_hunt_late() && by != 25) snprintf(s->what, sizeof s->what, "signal %d ended it [CWE-248]", by);  // 25: it wrote too much
  return s->what[0] ? s->what : 0;
}

static unsigned __ftl_hunt_change(unsigned char* d, unsigned n) {
#define __FTL_ROLL(n) ((unsigned)__ftl_hunt_roll(n))
  for (int times = 1 << __FTL_ROLL(__FTL_ROLL(2) ? 2 : 5); times--;) {
    unsigned at = __FTL_ROLL(n + 1), room = __FTL_HUNT_LONGEST - n, some = 1 + __FTL_ROLL(__FTL_ROLL(4) ? 4 : 64), k = some < n - at ? some : n - at;
    switch (__FTL_ROLL(13)) {
      case 0: if (at < n) d[at] ^= (unsigned char)(1 << __FTL_ROLL(8)); break;
      case 1: if (at < n) d[at] = (unsigned char)__FTL_ROLL(256); break;
      case 2: if (at < n) d[at] += (unsigned char)(__FTL_ROLL(9) - 4); break;
      case 3: if (at < n) d[at] = (unsigned char)" \n\t0129-.,:;\"'\\()[]{}<>=+*/%&|!?#@$_aeAEzZ\0\xff"[__FTL_ROLL(46)]; break;
      case 4: memmove(d + at, d + at + k, n - at - k), n -= k; break;
      case 5: if (room > k) memmove(d + at + k, d + at, n - at), n += k; break;  // twice
      case 6: if (room > some) {
        unsigned char c = __FTL_ROLL(2) && at < n ? d[at] : (unsigned char)__FTL_ROLL(256);
        memmove(d + at + some, d + at, n - at), n += some;
        for (unsigned j = 0; j < some; ++j) d[at + j] = __FTL_ROLL(8) ? c : (unsigned char)__FTL_ROLL(256);
      } break;
      case 7: if (n > 8) {
        unsigned from = __FTL_ROLL(n);
        k = some < n - from ? some : n - from;
        if (at + k <= n) memmove(d + at, d + from, k);
      } break;
      case 8: {  // a part of another one, in place of the rest or in between
        const struct __ftl_hunt_input* o = &__ftl_hunt_all->input[__FTL_ROLL(__ftl_hunt_kept())];
        unsigned m = __FTL_HUNT_GET(o->size);
        if (m < 2) break;
        unsigned from = __FTL_ROLL(m - 1);
        const unsigned char* b = __ftl_hunt_bytes + o->at + from;
        k = 1 + __FTL_ROLL(m - 1 - from);
        if (__FTL_ROLL(2)) { if (at + k < __FTL_HUNT_LONGEST) memcpy(d + at, b, k), n = at + k; }
        else if (room > k) memmove(d + at + k, d + at, n - at), memcpy(d + at, b, k), n += k;
      } break;
      case 9: case 10: case 11: if (__ftl_hunt_words) {
        const unsigned char* w = __ftl_hunt_word[__FTL_ROLL((unsigned long)__ftl_hunt_words)];
        if (__FTL_ROLL(3) && room > w[0]) memmove(d + at + w[0], d + at, n - at), memcpy(d + at, w + 1, w[0]), n += w[0];
        else if (at + w[0] <= n) memcpy(d + at, w + 1, w[0]);
      } break;
      case 12: {
        static char s[32];
        static const char* const odd[] = {"0", "-1", "255", "256", "65535", "65536", "2147483647", "-2147483648", "4294967295", "9223372036854775807", "1e999", "99999999999999999999"};
        k = (unsigned)(__FTL_ROLL(2) ? snprintf(s, sizeof s, "%s", odd[__FTL_ROLL(12)]) : snprintf(s, sizeof s, "%u", __FTL_ROLL(1u << __FTL_ROLL(20))));
        unsigned to = at;
        while (to < n && d[to] >= '0' && d[to] <= '9') ++to;
        if (n - (to - at) + k < __FTL_HUNT_LONGEST) memmove(d + at + k, d + to, n - to), memcpy(d + at, s, k), n = n - (to - at) + k;
      }
    }
  }
#undef __FTL_ROLL
  return n;
}
static unsigned __ftl_hunt_next(void) {
  unsigned kept = __ftl_hunt_kept();
  const struct __ftl_hunt_input *a = &__ftl_hunt_all->input[0], *b;
  for (int k = 0; k < 3; ++k) {  // rather a new one, a short one, a quick one
    b = &__ftl_hunt_all->input[__ftl_hunt_roll(3) ? __ftl_hunt_roll(kept) : kept - 1 - __ftl_hunt_roll(kept < 32 ? kept : 32)];
    if (__FTL_HUNT_GET(b->size) && (!k || (unsigned long)b->size * (b->us + 50) < (unsigned long)a->size * (a->us + 50))) a = b;
  }
  unsigned n = __FTL_HUNT_GET(a->size) ? a->size - 1 : 0;
  memcpy(__ftl_hunt_now, __ftl_hunt_bytes + a->at, n);
  return __ftl_hunt_change(__ftl_hunt_now, n);
}

// How much of a report says where: file:line:column, or all of it.
static unsigned long __ftl_hunt_where(const char* what) {
  const char* e = strstr(what, ": runtime error: ");
  return e ? (unsigned long)(e - what) : 15 + strcspn(what + 15, "0123456789");
}
// Makes the input that did this as short and plain as possible. 1: this is a child.
static int __ftl_hunt_found(const char* what, unsigned n, long limit) {
  static char it[240];
  snprintf(it, sizeof it, "%s", what);
  unsigned long same = __ftl_hunt_where(it) + 1;
  while (__atomic_exchange_n(&__ftl_hunt_all->lock, 1, __ATOMIC_ACQUIRE)) {}
  unsigned k = 0, known = __ftl_hunt_all->bugs, us;
  while (k < known && strncmp(__ftl_hunt_all->bug[k].what, it, same)) ++k;
  known = k < known || k == __FTL_HUNT_BUGS;
  struct __ftl_hunt_bug* b = &__ftl_hunt_all->bug[k];
  if (!known) memcpy(b->what, it, sizeof it), __FTL_HUNT_PUT(__ftl_hunt_all->bugs, k + 1);
  __FTL_HUNT_PUT(__ftl_hunt_all->lock, 0);
  if (known) return 0;
  unsigned char *best = __ftl_hunt_best, *try = __ftl_hunt_try;
  unsigned long till = __ftl_hunt_clock() + 2000000;
  b->when = (int)((__ftl_hunt_clock() - __ftl_hunt_begun) / 100000);
  memcpy(best, __ftl_hunt_now, n);
#define __FTL_SAME(size) ((what = __ftl_hunt_run(try, size, limit, &us)) && !strncmp(what, it, same))
  for (unsigned cut = n / 2 ? n / 2 : 1; cut && __ftl_hunt_clock() < till;) {
    int shorter = 0;
    for (unsigned at = 0; at + cut <= n && __ftl_hunt_clock() < till;) {
      memcpy(try, best, at), memcpy(try + at, best + at + cut, n - at - cut);
      int is = __FTL_SAME(n - cut);
      if (us == ~0u) return 1;
      if (is) n -= cut, memcpy(best, try, n), shorter = 1;
      else at += cut;
    }
    if (!shorter || cut > n) cut /= 2;
  }
  for (unsigned at = 0; at < n && __ftl_hunt_clock() < till; ++at) {
    if (best[at] == 'a' || best[at] == '0' || best[at] == ' ') continue;
    memcpy(try, best, n), try[at] = best[at] >= '1' && best[at] <= '9' ? '0' : 'a';
    int is = __FTL_SAME(n);
    if (us == ~0u) return 1;
    if (is) best[at] = try[at];
  }
#undef __FTL_SAME
  b->at = __FTL_HUNT_ADD(__ftl_hunt_all->used, n), b->size = n, memcpy(__ftl_hunt_bytes + b->at, best, n), __FTL_HUNT_PUT(b->done, 1);
  return 0;
}
// For each input a line: what the program wrote, as a number, how often it took or gave back memory, how it ended, and what went wrong
static int __ftl_hunt_replay(void) {
  static unsigned char text[1 << 20];
  static char line[400];
  int late = 0;
  for (unsigned k = 0, us; k < __ftl_hunt_kept(); ++k) {
    unsigned n = __ftl_hunt_all->input[k].size - 1;
    __builtin_syscall(__FTL_NR_ftruncate, __ftl_hunt_out, 0), __builtin_syscall(__FTL_NR_lseek, __ftl_hunt_out, 0, 0);
    const char* what = __ftl_hunt_run(__ftl_hunt_bytes + __ftl_hunt_all->input[k].at, n, late < 10 ? 100000 : 10000, &us);
    if (us == ~0u) return 1;
    late += __ftl_hunt_late();
    unsigned long h = 14695981039346656037UL;
    long m = __builtin_syscall(__FTL_NR_pread64, __ftl_hunt_out, text, sizeof text, 0);
    for (long j = 0; j < m; ++j) h = (h ^ text[j]) * 1099511628211UL;
    // This leaves the heap as it is, so that every run finds the same
    __builtin_syscall(__FTL_NR_write, __ftl_hunt_tell, line, snprintf(line, sizeof line, "%lx %d %lu %s\n", h, __ftl_hunt_status, __ftl_hunt_all->seat[__ftl_hunt_me].changes, what ? what : __ftl_hunt_late() ? "it does not end" : ""));
  }
  return 0;
}
// The program wants its input. This returns in each child.
static void __ftl_hunt_serve(void) {
  __ftl_hunt_all->seat[__ftl_hunt_me].asks = 1;
  if (__ftl_hunt_out >= 0) {
    if (__ftl_hunt_replay()) return;
    __ftl_hunt_quit(0);
  }
  for (unsigned first = (unsigned)__ftl_hunt_me - 1, given = __ftl_hunt_kept(); !__FTL_HUNT_GET(__ftl_hunt_all->stop) && __builtin_syscall(__FTL_NR_getppid) == __ftl_hunt_parent; first += __FTL_HUNT_WORKERS) {
    unsigned n, us;
    if (first < given) n = __ftl_hunt_all->input[first].size - 1, memcpy(__ftl_hunt_now, __ftl_hunt_bytes + __ftl_hunt_all->input[first].at, n);  // those that were given, once
    else n = __ftl_hunt_next(), first = given;
    long limit = 50000;
    const char* what = __ftl_hunt_run(__ftl_hunt_now, n, limit, &us);
    if (us == ~0u) return;
    if (__ftl_hunt_late() && !__FTL_HUNT_ADD(__ftl_hunt_all->slow, 1)) {  // does it end at all?
      __ftl_hunt_run(__ftl_hunt_now, n, limit = 2000000, &us);
      if (us == ~0u) return;
      if (__ftl_hunt_late()) what = "endless: it was not done after 2 seconds [CWE-835]";
    }
    if (what) {
      if (__ftl_hunt_found(what, n, limit)) return;
    } else if (!__ftl_hunt_late() && __ftl_hunt_fresh(0) && __ftl_hunt_fresh(1)) __ftl_hunt_keep(__ftl_hunt_now, n, us);
  }
  __ftl_hunt_quit(0);
}

static void __ftl_hunt_stop(const char* text, long n) {
  if (!__ftl_hunt_me || !text) return;
  char* what = __ftl_hunt_all->seat[__ftl_hunt_me].what;
  while (n && text[n - 1] == '\n') --n;
  if (n > 239) n = 239;
  memcpy(what, text, (unsigned long)n), what[n] = 0;
  char* at = strstr(what, " address 0x");  // it is another one each time
  if (at) at += 8, memmove(at, at + strcspn(at, ","), strlen(at + strcspn(at, ",")) + 1);
  __ftl_hunt_quit(1);
}
static void __ftl_hunt_aborts(void) {
  static char text[400];
  long act[4] = {0};
  __builtin_syscall(__FTL_NR_rt_sigaction, 6, 0, act, 8);
  if (act[0]) return;  // the program has something to say to that
  char* said = __ftl_hunt_all->seat[__ftl_hunt_me].said;
  for (char* s = said; *s; ++s) if (*s == '\n') *s = s[1] ? ',' : 0;
  __ftl_hunt_stop(text, snprintf(text, sizeof text, "%s%sabort() was called%s%.150s [CWE-617]", __ftl_ck_at ? __ftl_ck_at + 1 : "", __ftl_ck_at ? ": runtime error: " : "", *said ? ": " : "", said));
}
// What a run may ask the system itself, for others do not notice it
static const short __ftl_hunt_fine[] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 24, 25, 28, 39, 60, 63, 78, 79, 89, 96, 97, 98, 99, 100, 102, 104, 107, 108,
  110, 131, 137, 186, 201, 204, 217, 218, 221, 228, 229, 231, 257, 262, 267, 269, 293, 302, 318, 332, 439};
// All that the program asks the system for. Every run sees the same time and the same random numbers.
__attribute__((noinline)) long __ftl_hunt_syscall(long nr, long a, long b, long c, long d, long e, long f) {
  if (!__ftl_hunt_me) return __builtin_syscall(nr, a, b, c, d, e, f);
  const char* path = nr == 2 || nr == 4 || nr == 6 || nr == 21 ? (char*)a : nr == __FTL_NR_openat || nr == 262 || nr == 332 ? (char*)b : 0;
  int input = path && !strcmp(path, __FTL_HUNT_PATH);
  int asks = !a && (nr == __FTL_NR_read || nr == __FTL_NR_pread64 || nr == 19 || nr == __FTL_NR_fstat || nr == __FTL_NR_lseek || nr == 262 || nr == 332);
  if (!__ftl_hunt_child && (input || asks || (nr == __FTL_NR_mmap && !e && !(d & 0x20)))) __ftl_hunt_serve();
  if (path && !input && (nr == 2 || nr == __FTL_NR_openat) && (nr == 2 ? b : c) & 0103) return __builtin_syscall(319, "", 0);  // a file of its own
  if (nr == __FTL_NR_write && a == 2) {
    char* said = __ftl_hunt_all->seat[__ftl_hunt_me].said;
    unsigned long n = strlen(said);
    for (long k = 0; k < c; ++k) {  // the last line, with those before it if it begins with a space
      if (n && said[n - 1] == '\n' && ((char*)b)[k] != ' ') n = 0;
      if (n < 199) said[n++] = ((char*)b)[k], said[n] = 0;
    }
    return c;
  }
  switch (nr) {
    case __FTL_NR_exit_group: __ftl_hunt_all->seat[__ftl_hunt_me].changes = (unsigned long)(__ftl_ck_changes - __ftl_hunt_changes); break;
    case 228: case 229: ((long*)b)[0] = 1700000000, ((long*)b)[1] = (long)(++__ftl_hunt_ticks % 1000000) * 1000; return 0;
    case 96: if (a) ((long*)a)[0] = 1700000000, ((long*)a)[1] = 0; return 0;
    case 201: if (a) *(long*)a = 1700000000; return 1700000000;
    case __FTL_HUNT_TICKS: return (long)(++__ftl_hunt_ticks * 1000);
    case 318: memset((void*)a, 42, (unsigned long)b); return b;
    case __FTL_NR_nanosleep: case 230: case 37: case __FTL_NR_setitimer: return 0;
    case __FTL_NR_dup: case 33: case 292: case __FTL_NR_fcntl: case __FTL_NR_chdir: return __builtin_syscall(nr, a, b, c, d, e, f);
    case __FTL_NR_tgkill: case __FTL_NR_kill:
      if (a != __builtin_syscall(__FTL_NR_getpid)) break;
      if ((nr == __FTL_NR_kill ? b : c) == 6) __ftl_hunt_aborts();
      return __builtin_syscall(nr, a, b, c);
  }
  for (unsigned long k = 0; k < sizeof __ftl_hunt_fine / sizeof *__ftl_hunt_fine; ++k)
    if (__ftl_hunt_fine[k] == nr) return __builtin_syscall(nr, a, b, c, d, e, f);
  return -13;
}

// Inputs to begin with, all in one file: for each its size, in 4 bytes, and what is in it. The same is done with those that are kept.
static void __ftl_hunt_give(const char* path) {
  unsigned n;
  int f = open(path, O_RDONLY);
  while (f >= 0 && read(f, &n, 4) == 4 && n <= __FTL_HUNT_LONGEST && read(f, __ftl_hunt_now, n) == (long)n) __ftl_hunt_keep(__ftl_hunt_now, n, 100);
  if (f >= 0) close(f);
}
static void __ftl_hunt_give_back(const char* path) {
  int f = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
  for (unsigned k = 0; f >= 0 && k < __ftl_hunt_kept(); ++k) {
    const struct __ftl_hunt_input* i = &__ftl_hunt_all->input[k];
    unsigned n = i->size - 1;
    memcpy(__ftl_hunt_now, &n, 4), memcpy(__ftl_hunt_best, __ftl_hunt_bytes + i->at, n);
    if (write(f, __ftl_hunt_now, 4) != 4 || write(f, __ftl_hunt_best, n) != (long)n) break;
  }
  if (f >= 0) close(f);
}
static void __ftl_hunt_store(const char* folder, const char* name, unsigned long at, unsigned n) {
  static char path[4096];
  snprintf(path, sizeof path, "%s/%s", folder, name), mkdir(folder, 0755);
  int f = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
  if (f < 0 || write(f, __ftl_hunt_bytes + at, n) != (long)n) printf("cannot write %s\n", path);
  if (f >= 0) close(f);
}
static void __ftl_hunt_show(const struct __ftl_hunt_bug* b, const char* folder) {
  static char name[100], used[__FTL_HUNT_BUGS][64];
  const char *from = b->what, *e = strstr(from, ": runtime error: ");
  if (!strncmp(from, "runtime error: ", 15)) from += 15;
  unsigned long n = e ? (unsigned long)(e - from) : strcspn(from, ":(["), k = 0;  // the input is called after the place
  for (unsigned long j = 0; j < n; ++j) if (from[j] == '/') from += j + 1, n -= j + 1, j = ~0UL;
  for (; k < n && k < 63; ++k) name[k] = isalnum((unsigned char)from[k]) || from[k] == '.' ? from[k] : '-';
  while (k && name[k - 1] == '-') --k;
  name[k] = 0;
  unsigned same = 1;
  for (const struct __ftl_hunt_bug* x = __ftl_hunt_all->bug; x < b; ++x) same += !strcmp(used[x - __ftl_hunt_all->bug], name);
  strcpy(used[b - __ftl_hunt_all->bug], name);
  if (same > 1) snprintf(name + k, sizeof name - k, "-%u", same);
  __ftl_hunt_store(folder, name, b->at, b->size);
  printf("%s\n    after %d.%d s, with %s/%s: \"", b->what, b->when / 10, b->when % 10, folder, name);
  for (unsigned j = 0; j < b->size && j < 60; ++j) {
    unsigned char c = __ftl_hunt_bytes[b->at + j];
    if (c < ' ' || c > 126) c == '\n' ? printf("\\n") : printf("\\x%02x", c);
    else {
      if (c == '"' || c == '\\') putchar('\\');
      putchar(c);
    }
  }
  printf("\"%s (%u byte%s)\n", b->size > 60 ? ".." : "", b->size, b->size == 1 ? "" : "s"), fflush(stdout);
}
static void __ftl_hunt_sit_down(int k, int c, char** v) {
  __ftl_hunt_dice = (unsigned long)k * 0x9e3779b97f4a7c15UL ^ __ftl_hunt_clock();
  long file = __builtin_syscall(319, "input", 0), none = __builtin_syscall(__FTL_NR_openat, -100, "/dev/null", 2, 0);
  static char size[64];
  char* data = size;  // the sixth number says how much memory it has
  long at = __builtin_syscall(__FTL_NR_openat, -100, "/proc/self/statm", 0, 0);
  __builtin_syscall(__FTL_NR_read, at, size, sizeof size - 1), __builtin_syscall(__FTL_NR_close, at);
  for (int j = 0; j < 5 && *data; ++data) j += *data == ' ';
  unsigned long most[2] = {strtoul(data, 0, 10) * 4096 + (256UL << 20), ~0UL}, longest[2] = {64UL << 20, ~0UL};
  __builtin_syscall(160, 2, most), __builtin_syscall(160, 1, longest), __builtin_syscall(__FTL_NR_prctl, 4, 0);  // memory, files, no core dumps
  int as_file = 0;
  for (int j = 1; j < c; ++j) if (!strcmp(v[j], "@@")) v[j] = (char*)__FTL_HUNT_PATH, as_file = 1;
  __builtin_syscall(33, file, __FTL_HUNT_FILE), __builtin_syscall(33, as_file ? none : file, 0);
  __builtin_syscall(33, __ftl_hunt_out >= 0 ? __ftl_hunt_out : none, 1), __builtin_syscall(33, none, 2);
  __builtin_syscall(__FTL_NR_mmap, __ftl_hunt_table.hits, (__ftl_hunt_table.places + 4095) & ~4095UL, 3, 0x31, -1, 0);
  __ftl_hunt_me = k;
}
int __ftl_hunt_main(int c, char** v, char** e) {
  char *time = getenv("HUNT_SECONDS"), *folder = getenv("HUNT_OUT"), *given = getenv("HUNT_GIVEN"), *keep = getenv("HUNT_KEEP");
  __ftl_hunt_all = (struct __ftl_hunt_shared*)__ftl_hunt_map(sizeof *__ftl_hunt_all), __ftl_hunt_bytes = (unsigned char*)__ftl_hunt_map(1UL << 34);
  __ftl_hunt_seen = (unsigned char*)__ftl_hunt_map(__ftl_hunt_table.places + 8), __ftl_hunt_begun = __ftl_hunt_clock();
  __ftl_ck_hook = __ftl_hunt_stop;
  if (given) __ftl_hunt_give(given);
  static const char* const plain[] = {"\n", "0", "a", "{}\n", "1 2\n", "a=1\n"};
  for (unsigned long k = 0; !given && k < sizeof plain / sizeof *plain; ++k) __ftl_hunt_keep((const unsigned char*)plain[k], (unsigned)strlen(plain[k]), 100);
  for (const unsigned char* w = __ftl_hunt_table.words; *w && __ftl_hunt_words < 65536; w += *w + 1) __ftl_hunt_word[__ftl_hunt_words++] = w;
  if (getenv("HUNT_REPLAY")) {
    __ftl_hunt_tell = (int)__builtin_syscall(__FTL_NR_fcntl, 1, 0, 501), __ftl_hunt_out = (int)__builtin_syscall(319, "output", 0);
    __ftl_hunt_sit_down(1, c, v), __ftl_hunt_program(c, v, e);
    return 0;
  }
  static unsigned long cpus[16];
  int n = 0, left = 0, asks = 0;
  __builtin_syscall(204, 0, sizeof cpus, cpus);
  for (int k = 0; k < 16; ++k) n += __builtin_popcountl(cpus[k]);
  if (n >= __FTL_HUNT_WORKERS) n = __FTL_HUNT_WORKERS - 1;
  static int pid[__FTL_HUNT_WORKERS];
  __ftl_hunt_parent = __builtin_syscall(__FTL_NR_getpid);
  for (int k = 1; k <= n; ++k) {
    if ((pid[k] = (int)__builtin_syscall(__FTL_NR_clone, 17, 0, 0, 0, 0))) { ++left; continue; }
    __builtin_syscall(__FTL_NR_prctl, 1, 9), signal(SIGINT, SIG_IGN), __ftl_hunt_sit_down(k, c, v);  // not without the one who asked
    exit((__ftl_hunt_program(c, v, e), 0));
  }
  unsigned shown = 0;
  for (unsigned long till = __ftl_hunt_begun + (time ? strtoul(time, 0, 10) : 10) * 1000000, last = till + 5000000; left && __ftl_hunt_clock() < last; usleep(10000)) {
    if (__ftl_hunt_clock() >= till) __FTL_HUNT_PUT(__ftl_hunt_all->stop, 1);
    for (; shown < __FTL_HUNT_GET(__ftl_hunt_all->bugs) && shown < __FTL_HUNT_BUGS && __FTL_HUNT_GET(__ftl_hunt_all->bug[shown].done); ++shown) __ftl_hunt_show(&__ftl_hunt_all->bug[shown], folder ? folder : "bugs");
    for (int k = 1; k <= n; ++k) if (pid[k] && __builtin_syscall(__FTL_NR_wait4, pid[k], 0, 1, 0) > 0) pid[k] = 0, --left;
  }
  for (int k = 1; k <= n; ++k) {
    if (pid[k]) kill(pid[k], 9);
    asks |= __ftl_hunt_all->seat[k].asks;
  }
  if (!asks) return puts("This program never asked for its input. It reads that from the standard input, or from a file whose name is written as @@."), 2;
  if (keep) __ftl_hunt_give_back(keep);
  unsigned long s = (__ftl_hunt_clock() - __ftl_hunt_begun) / 100000 + 1, tried = __ftl_hunt_all->tried;
  printf("%u bug%s. %lu inputs in %lu.%lu s, %lu a second; %lu of %lu places reached\n", shown, shown == 1 ? "" : "s", tried, s / 10, s % 10, tried * 10 / s, __ftl_hunt_all->places, __ftl_hunt_table.places);
  return shown != 0;
}
