// MIT License, see LICENSE
// What glibc offers beyond POSIX, or seldom needed parts of it, for the programs on Linux that ask for them. Each part is seen only
// by files that include one of its headers.

//@section-cr unistd.h fcntl.h sys/stat.h sys/wait.h sys/types.h sys/uio.h sys/time.h time.h signal.h sched.h stdlib.h stdio.h string.h dirent.h malloc.h sys/mman.h sys/file.h cstdlib cstdio csignal ctime cstring
#if defined(__aarch64__)
#define __FTL_SYS(x64, a64) a64##L
#else
#define __FTL_SYS(x64, a64) x64##L
#endif
int syncfs(int fd) { return (int)syscall(__FTL_SYS(306, 267), fd); }
int getcpu(unsigned* cpu, unsigned* node) { return (int)syscall(__FTL_SYS(309, 168), cpu, node, 0L); }
int setresuid(uid_t r, uid_t e, uid_t s) { return (int)syscall(__FTL_SYS(117, 147), r, e, s); }
int setresgid(gid_t r, gid_t e, gid_t s) { return (int)syscall(__FTL_SYS(119, 149), r, e, s); }
int vhangup(void) { return (int)syscall(__FTL_SYS(153, 58)); }
int acct(const char* path) { return (int)syscall(__FTL_SYS(163, 89), path); }
int mlock2(const void* p, unsigned long n, unsigned flags) { return (int)syscall(__FTL_SYS(325, 284), p, n, flags); }
int mlockall(int flags) { return (int)syscall(__FTL_SYS(151, 230), flags); }
int munlockall(void) { return (int)syscall(__FTL_SYS(152, 231)); }
int remap_file_pages(void* p, unsigned long n, int prot, unsigned long at, int flags) {
  return (int)syscall(__FTL_SYS(216, 234), p, n, prot, at, flags);
}
int pkey_alloc(unsigned flags, unsigned rights) { return (int)syscall(__FTL_SYS(330, 289), flags, rights); }
int pkey_free(int key) { return (int)syscall(__FTL_SYS(331, 290), key); }
int pkey_mprotect(void* p, unsigned long n, int prot, int key) { return (int)syscall(__FTL_SYS(329, 288), p, n, prot, key); }
int execveat(int dir, const char* path, char* const* argv, char* const* envp, int flags) {
  fflush(0);
  return (int)syscall(__FTL_SYS(322, 281), dir, path, argv, envp, flags);
}
long process_vm_readv(int pid, const struct iovec* here, unsigned long nh, const struct iovec* there, unsigned long nt, unsigned long flags) {
  return syscall(__FTL_SYS(310, 270), pid, here, nh, there, nt, flags);
}
long process_vm_writev(int pid, const struct iovec* here, unsigned long nh, const struct iovec* there, unsigned long nt, unsigned long flags) {
  return syscall(__FTL_SYS(311, 271), pid, here, nh, there, nt, flags);
}
long process_madvise(int pidfd, const struct iovec* v, unsigned long n, int advice, unsigned flags) {
  return syscall(440L, pidfd, v, n, advice, flags);
}
int process_mrelease(int pidfd, unsigned flags) { return (int)syscall(448L, pidfd, flags); }
struct statx_timestamp { long tv_sec; unsigned tv_nsec; int __reserved; };
struct statx {
  unsigned stx_mask, stx_blksize;
  unsigned long stx_attributes;
  unsigned stx_nlink, stx_uid, stx_gid;
  unsigned short stx_mode, __spare0[1];
  unsigned long stx_ino, stx_size, stx_blocks, stx_attributes_mask;
  struct statx_timestamp stx_atime, stx_btime, stx_ctime, stx_mtime;
  unsigned stx_rdev_major, stx_rdev_minor, stx_dev_major, stx_dev_minor;
  unsigned long stx_mnt_id;
  unsigned stx_dio_mem_align, stx_dio_offset_align;
  unsigned long __spare3[12];
};
int statx(int dir, const char* path, int flags, unsigned mask, struct statx* out) {
  return (int)syscall(__FTL_SYS(332, 291), dir, path, flags, mask, out);
}
struct file_handle { unsigned handle_bytes; int handle_type; unsigned char f_handle[]; };
int name_to_handle_at(int dir, const char* path, struct file_handle* h, int* mount, int flags) {
  return (int)syscall(__FTL_SYS(303, 264), dir, path, h, mount, flags);
}
int open_by_handle_at(int mount, struct file_handle* h, int flags) { return (int)syscall(__FTL_SYS(304, 265), mount, h, flags); }
struct f_owner_ex { int type; int pid; };
int tgkill(int pid, int tid, int sig) { return (int)syscall(__FTL_SYS(234, 131), pid, tid, sig); }
int clock_settime(clockid_t id, const struct timespec* ts) { return (int)syscall(__FTL_SYS(227, 112), id, ts); }
int clock_getcpuclockid(int pid, clockid_t* id) {
  long ts[2];
  clockid_t c = (int)(~(unsigned)pid << 3 | 2u);
  int e = errno;
  if (syscall(__FTL_SYS(229, 114), c, ts) < 0) {
    int r = errno == 22 ? 3 : errno;
    return errno = e, r;
  }
  return *id = c, 0;
}
int pselect(int n, fd_set* r, fd_set* w, fd_set* e, const struct timespec* t, const sigset_t* mask) {
  struct timespec left;
  if (t) left = *t;
  long m[2] = {(long)mask, 8};
  return (int)syscall(__FTL_SYS(270, 72), n, r, w, e, t ? &left : 0, m);
}
int mkfifoat(int dir, const char* path, mode_t mode) { return mknodat(dir, path, (mode & 07777) | 010000, 0); }
char* secure_getenv(const char* name) { return getauxval(23) ? 0 : getenv(name); }
char* canonicalize_file_name(const char* path) { return realpath(path, 0); }
char* get_current_dir_name(void) { return getcwd(0, 0); }
char* getwd(char* buf) {
  if (!buf) return errno = 22, (char*)0;
  return getcwd(buf, 4096);
}
int eaccess(const char* path, int mode) { return faccessat(-100, path, mode, 0x200); }
int euidaccess(const char* path, int mode) { return faccessat(-100, path, mode, 0x200); }
void swab(const void* from, void* to, ssize_t n) {
  const char* f = (const char*)from;
  char* t = (char*)to;
  for (; n > 1; n -= 2, f += 2, t += 2) {
    char a = f[0], b = f[1];
    t[0] = b, t[1] = a;
  }
}
char* ctermid(char* s) {
  static char name[9];
  return strcpy(s ? s : name, "/dev/tty");
}
int group_member(gid_t g) {
  static gid_t list[65536];
  int n = getgroups(65536, list);
  for (int i = 0; i < n; i++)
    if (list[i] == g) return 1;
  return 0;
}
int getdomainname(char* buf, unsigned long n) {
  char u[6][65];
  if (syscall(__FTL_SYS(63, 160), u) < 0) return -1;
  strncpy(buf, u[5], n);
  return 0;
}
long gethostid(void) {
  int fd = open("/etc/hostid", 02000000), id = 0;
  if (fd >= 0) {
    long r = read(fd, &id, 4);
    close(fd);
    if (r == 4) return id;
  }
  char host[65];
  unsigned char a[16];
  if (gethostname(host, sizeof host) < 0) return 0;
  struct hostent* h = gethostbyname(host);
  if (!h || h->h_length != 4) return 0;
  memcpy(a, h->h_addr_list[0], 4);
  memcpy(&id, a, 4);
  return (int)((unsigned)id << 16 | (unsigned)id >> 16);
}
int sethostid(long id) {
  int v = (int)id, fd = open("/etc/hostid", 02001101, 0644);
  if (fd < 0) return -1;
  long r = write(fd, &v, 4);
  close(fd);
  return r == 4 ? 0 : -1;
}
void* valloc(unsigned long n) { return aligned_alloc(4096, n); }
void* pvalloc(unsigned long n) { return aligned_alloc(4096, (n + 4095) & ~4095UL); }
struct mallinfo { int arena, ordblks, smblks, hblks, hblkhd, usmblks, fsmblks, uordblks, fordblks, keepcost; };
struct mallinfo2 { unsigned long arena, ordblks, smblks, hblks, hblkhd, usmblks, fsmblks, uordblks, fordblks, keepcost; };
// The library's own malloc keeps no such numbers and gives memory back by itself.
struct mallinfo mallinfo(void) {
  struct mallinfo m;
  memset(&m, 0, sizeof m);
  return m;
}
struct mallinfo2 mallinfo2(void) {
  struct mallinfo2 m;
  memset(&m, 0, sizeof m);
  return m;
}
int malloc_trim(unsigned long pad) { return (void)pad, 0; }
int mallopt(int what, int value) { return (void)what, (void)value, 1; }
void setbuffer(FILE* f, char* buf, unsigned long n) { setvbuf(f, buf, buf ? 0 : 2, n); }
void setlinebuf(FILE* f) { setvbuf(f, 0, 1, 0); }
int fgetc_unlocked(FILE* f) { return fgetc(f); }
char* fgets_unlocked(char* s, int n, FILE* f) { return fgets(s, n, f); }
int getw(FILE* f) {
  int v;
  return fread(&v, sizeof v, 1, f) == 1 ? v : -1;
}
int putw(int v, FILE* f) { return fwrite(&v, sizeof v, 1, f) == 1 ? 0 : -1; }
int fcvt_r(double v, int digits, int* point, int* sign, char* buf, unsigned long len) {
  char b[400];
  int tens = 0, whole = 0;
  *sign = 0;
  if (v - v == 0) {
    *sign = signbit(v) != 0, v = fabs(v);
    for (; digits < 0; ++digits, ++tens, v *= 0.1)
      if (v * 0.1 < 1) {
        digits = 0;
        break;
      }
  }
  int n = snprintf(b, sizeof b, "%.*f", digits > 17 ? 17 : digits < 0 ? 0 : digits, v);
  while (b[whole] >= '0' && b[whole] <= '9') ++whole;
  if ((unsigned long)(n + tens) >= len) return -1;
  *point = whole;
  if (!whole) return strcpy(buf, b), 0;
  const char* rest = b + whole + (b[whole] == '.');
  if (whole == 1 && b[0] == '0' && b[1] && v != 0)
    for (*point = whole = 0; *rest == '0'; ++rest) --*point;
  memcpy(buf, b, (unsigned long)whole), strcpy(buf + whole, rest);
  for (n = (int)strlen(buf); tens; --tens) buf[n++] = '0', ++*point;
  buf[n] = 0;
  return 0;
}
int ecvt_r(double v, int digits, int* point, int* sign, char* buf, unsigned long len) {
  char b[40];
  if (v - v != 0 && digits > 0) return fcvt_r(v, digits, point, sign, buf, len);
  if (v - v != 0) return *point = 1, *sign = 0, *buf = 0;
  *sign = signbit(v) != 0, v = fabs(v);
  if (digits > 17) digits = 17;
  snprintf(b, sizeof b, "%.*e", digits > 0 ? digits - 1 : 20, v);
  if (!len || (digits > 0 && (unsigned long)digits >= len)) return -1;
  *point = atoi(strchr(b, 'e') + 1) + 1;
  for (const char* c = b; digits > 0 && *c != 'e'; ++c)
    if (*c != '.') *buf++ = *c;
  *buf = 0;
  return 0;
}
char* ecvt(double v, int digits, int* point, int* sign) {
  static char out[20];
  return ecvt_r(v, digits, point, sign, out, sizeof out), out;
}
char* fcvt(double v, int digits, int* point, int* sign) {
  static char out[400];
  return fcvt_r(v, digits, point, sign, out, sizeof out), out;
}
long a64l(const char* s) {
  static const char d[] = "./0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
  unsigned v = 0;
  for (int i = 0; i < 6 && s[i]; i++) {
    const char* p = strchr(d, s[i]);
    if (!p) break;
    v |= (unsigned)(p - d) << 6 * i;
  }
  return (long)v;
}
char* l64a(long n) {
  static char out[7];
  unsigned v = (unsigned)n;
  int i = 0;
  if (!v) return (char*)"";
  for (; v; v >>= 6) out[i++] = "./0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"[v & 63];
  return out[i] = 0, out;
}
int rpmatch(const char* s) { return *s == 'y' || *s == 'Y' ? 1 : *s == 'n' || *s == 'N' ? 0 : -1; }
long timelocal(struct tm* t) { return mktime(t); }
int dysize(int year) { return (year % 4 == 0 && year % 100) || year % 400 == 0 ? 366 : 365; }
void* memfrob(void* p, unsigned long n) {
  for (unsigned long i = 0; i < n; i++) ((char*)p)[i] ^= 42;
  return p;
}
int sigqueue(int pid, int sig, const union sigval v) {
  siginfo_t s;
  memset(&s, 0, sizeof s);
  s.si_signo = sig, s.si_code = -1, s.si_pid = getpid(), s.si_uid = getuid(), s.si_value = v;
  return (int)syscall(__FTL_SYS(129, 138), pid, sig, &s);
}
int gsignal(int sig) { return raise(sig); }
__sighandler_t ssignal(int sig, __sighandler_t h) { return signal(sig, h); }
__sighandler_t sysv_signal(int sig, __sighandler_t h) {
  struct sigaction a, old;
  memset(&a, 0, sizeof a);
  a.sa_handler = h, a.sa_flags = (int)0xc0000000u;
  return sigaction(sig, &a, &old) < 0 ? SIG_ERR : old.sa_handler;
}
int sigisemptyset(const sigset_t* s) { return !s->__bits[0]; }
int sigandset(sigset_t* o, const sigset_t* a, const sigset_t* b) { return *o = *a, o->__bits[0] &= b->__bits[0], 0; }
int sigorset(sigset_t* o, const sigset_t* a, const sigset_t* b) { return *o = *a, o->__bits[0] |= b->__bits[0], 0; }
static int __ftl_sigmask_one(int how, int sig) {
  sigset_t s;
  sigemptyset(&s);
  return sigaddset(&s, sig) < 0 ? -1 : sigprocmask(how, &s, 0);
}
int sighold(int sig) { return __ftl_sigmask_one(0, sig); }
int sigrelse(int sig) { return __ftl_sigmask_one(1, sig); }
int sigignore(int sig) {
  struct sigaction a;
  memset(&a, 0, sizeof a);
  a.sa_handler = SIG_IGN;
  return sigaction(sig, &a, 0);
}
__sighandler_t sigset(int sig, __sighandler_t h) {
  sigset_t s, was;
  sigemptyset(&s);
  if (sigaddset(&s, sig) < 0) return SIG_ERR;
  struct sigaction a, old;
  if (h == (__sighandler_t)-3) {
    if (sigprocmask(0, &s, &was) < 0 || sigaction(sig, 0, &old) < 0) return SIG_ERR;
    return sigismember(&was, sig) ? h : old.sa_handler;
  }
  memset(&a, 0, sizeof a);
  a.sa_handler = h;
  if (sigaction(sig, &a, &old) < 0 || sigprocmask(1, &s, &was) < 0) return SIG_ERR;
  return sigismember(&was, sig) ? (__sighandler_t)-3 : old.sa_handler;
}
int sigpause(int sig) {
  sigset_t s;
  if (sigprocmask(0, 0, &s) < 0 || sigdelset(&s, sig) < 0) return -1;
  return sigsuspend(&s);
}
const char* sigdescr_np(int sig) { return sig > 0 && sig < 32 ? strsignal(sig) : 0; }
const char* sigabbrev_np(int sig) {
  static const char names[] = "HUP\0INT\0QUIT\0ILL\0TRAP\0ABRT\0BUS\0FPE\0KILL\0USR1\0SEGV\0USR2\0PIPE\0ALRM\0TERM\0STKFLT\0CHLD\0CONT\0STOP"
                              "\0TSTP\0TTIN\0TTOU\0URG\0XCPU\0XFSZ\0VTALRM\0PROF\0WINCH\0POLL\0PWR\0SYS";
  if (sig < 1 || sig > 31) return 0;
  const char* n = names;
  while (--sig) n += strlen(n) + 1;
  return n;
}
void psiginfo(const siginfo_t* i, const char* s) {
  fprintf(stderr, "%s%s%s (Signal sent by %s)\n", s && *s ? s : "", s && *s ? ": " : "", strsignal(i->si_signo),
          i->si_code == 0 ? "kill()" : i->si_code == -1 ? "sigqueue()" : i->si_code == -6 ? "tkill()" : "the kernel");
}
int readdir_r(DIR* d, struct dirent* e, struct dirent** out) {
  int was = errno;
  errno = 0;
  struct dirent* r = readdir(d);
  int err = errno;
  errno = was;
  *out = 0;
  if (r) memcpy(e, r, sizeof *e), *out = e;
  return err;
}
long telldir(DIR* d) { return d->pos ? ((struct dirent*)(d->buf + d->pos - ((struct dirent*)&d->entry)->d_reclen))->d_off : lseek(d->fd, 0, 1); }
void seekdir(DIR* d, long at) { lseek(d->fd, at, 0), d->pos = d->len = 0; }
long getdents64(int fd, void* p, unsigned long n) { return syscall(__FTL_SYS(217, 61), fd, p, n); }
char* __ftl_login(char* buf, unsigned long n) {
  // The user who owns the terminal, as the kernel noted it at the login
  char id[16];
  int fd = open("/proc/self/loginuid", 02000000);
  long k = fd < 0 ? -1 : read(fd, id, sizeof id - 1);
  if (fd >= 0) close(fd);
  if (k <= 0) return errno = 6, (char*)0;
  id[k] = 0;
  unsigned long uid = strtoul(id, 0, 10);
  if (uid == 0xffffffffUL) return errno = 6, (char*)0;
  fd = open("/etc/passwd", 02000000);
  FILE* f = fd < 0 ? 0 : fdopen(fd, "r");
  char line[1024], *r = 0;
  while (f && !r && fgets(line, sizeof line, f)) {
    char *a = strchr(line, ':'), *b = a ? strchr(a + 1, ':') : 0;
    if (!b || strtoul(b + 1, 0, 10) != uid) continue;
    *a = 0;
    if ((unsigned long)(a - line) >= n) errno = 34;
    else r = strcpy(buf, line);
    break;
  }
  if (f) fclose(f);
  return r;
}
char* getlogin(void) {
  static char name[257];
  return __ftl_login(name, sizeof name);
}
int getlogin_r(char* buf, unsigned long n) { return __ftl_login(buf, n) ? 0 : errno; }
char* cuserid(char* s) {
  static char name[257];
  char* r = __ftl_login(s ? s : name, s ? 9 : sizeof name);
  return r ? r : s ? (*s = 0, s) : 0;
}
long ulimit(int what, ...) {
  va_list ap;
  va_start(ap, what);
  long v = va_arg(ap, long);
  va_end(ap);
  struct rlimit l;
  if (what == 1 || what == 2) {
    if (what == 2) {
      l.rlim_cur = l.rlim_max = (unsigned long)v * 512;
      if (setrlimit(1, &l) < 0) return -1;
      return v;
    }
    if (getrlimit(1, &l) < 0) return -1;
    return l.rlim_cur == ~0UL ? 0x7fffffffffffffffL : (long)(l.rlim_cur / 512);
  }
  if (what == 4) return sysconf(4);
  return errno = 22, -1L;
}
