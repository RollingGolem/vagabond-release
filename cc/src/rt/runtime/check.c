// The run-time half of the memory checks of -fchecked: a heap that finds the object of any address, the tables that the
// checks look at, and the reports.
//
// The heap is 64 regions of 64 GB, one for each size of slot, so the address names the region, and a multiplication the
// slot. In a slot: 8 bytes for the table's sake or unused, the 8 bytes above, the object. Those say what kind of object it is,
// and __FTL_CK_LIVE plus its size, or that it was freed. The last byte of a slot is never part of its object, and the end of
// an object is at most the next slot's kind, so a pointer to the end still finds its own object.
//
// Two tables tell the checks of the code generator (see codegen_ck.h) how much of an object is left behind a pointer:
//   __FTL_CK_LEFT   2 bytes for each 8 bytes of memory: how many bytes the object there goes on from the first of them, at most
//                   __FTL_CK_MOST. 0 is no object, or one that is not entered yet. Small heap objects, and locals that the
//                   compiler loses track of, are entered when they are made. The others are when a check first meets them, in
//                   parts of 64 KB. Memory without objects gets a number that is enough for everything.
//   __FTL_CK_ENDS   8 bytes for each 256: the end of the object that the first of them is in, for objects that have more
//                   than __FTL_CK_MOST bytes left somewhere.
// What they do not decide goes to __ftl_ck_slow, which finds the object by the address alone.
#define __FTL_CK __builtin_ftl_checked()
#define __FTL_CK_LIVE 0x7ff00000u
#define __FTL_CK_LARGE 0xffffeu
#define __FTL_CK_FREED 0x0f4eed00u
#define __FTL_CK_MOVED 0x0a11c000u
#define __FTL_CK_PURGED 256u
#define __FTL_CK_REGION(c) (1UL << 44 | (unsigned long)(c) << 36)
#define __FTL_CK_IS_HEAP(a) ((unsigned long)(a) >> 42 == 4)
#define __FTL_CK_CLASSES 64
#define __FTL_CK_TABLED 47
#define __FTL_CK_COVERED 19
#define __FTL_CK_SMALL 888
#define __FTL_CK_ENDS (1UL << 43)
#define __FTL_CK_END(a) (((unsigned long*)__FTL_CK_ENDS)[(unsigned long)(a) >> 8])
#define __FTL_CK_LEFTS (1UL << 45)
#define __FTL_CK_LEFT(a) ((unsigned short*)__FTL_CK_LEFTS + ((unsigned long)(a) >> 3))
#define __FTL_CK_MOST 0x7fff
#define __FTL_CK_NO_END (1UL << 62)
#define __FTL_CK_KEEP 65536
#define __FTL_CK_GIVE 1048576
#define __FTL_CK_CACHE 134217728
#define __FTL_CK_MAX 0x7ffffe000UL
#define __FTL_CK_WORD(o, k) (((unsigned*)(o))[k])
enum { __FTL_CK_MALLOC = 1, __FTL_CK_NEW = 2, __FTL_CK_NEWS = 3 };
int __builtin_clzll(unsigned long x);
unsigned long __builtin_ftl_mulhi_u64(unsigned long a, unsigned long b);
void* memset(void* d, int c, unsigned long n);
void* memcpy(void* d, const void* s, unsigned long n);
unsigned long strlen(const char* s);
void __ftl_mutex_lock_slow(int* m);
void __ftl_futex_wake(volatile void* a, int n);
extern int __ftl_threaded;
extern __thread int __ftl_last_block_zeroed;
const unsigned long __ftl_ck_sizes[__FTL_CK_CLASSES] = {
  16, 32, 48, 64, 80, 96, 112, 128, 160, 192, 224, 256,
  320, 384, 448, 512, 640, 768, 896, 1280, 1536, 1792, 2048, 2304,
  2816, 3328, 3840, 4352, 5376, 6400, 7424, 8448, 10496, 12544, 14592, 16640,
  20736, 24832, 28928, 33024, 41216, 49408, 57600, 66816, 132352, 263424, 525568, 1048576,
  2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648, 4294967296,
  8589934592, 17179869184, 34359738368, 68719476736,
};
// 2^64 / size, rounded up: the high half of a product with it is the quotient for every offset in a region.
const unsigned long __ftl_ck_inverse[__FTL_CK_CLASSES] = {
  0x1000000000000000UL, 0x800000000000000UL, 0x555555555555556UL, 0x400000000000000UL,
  0x333333333333334UL, 0x2aaaaaaaaaaaaabUL, 0x24924924924924aUL, 0x200000000000000UL,
  0x19999999999999aUL, 0x155555555555556UL, 0x124924924924925UL, 0x100000000000000UL,
  0xcccccccccccccdUL, 0xaaaaaaaaaaaaabUL, 0x92492492492493UL, 0x80000000000000UL,
  0x66666666666667UL, 0x55555555555556UL, 0x4924924924924aUL, 0x33333333333334UL,
  0x2aaaaaaaaaaaabUL, 0x24924924924925UL, 0x20000000000000UL, 0x1c71c71c71c71dUL,
  0x1745d1745d1746UL, 0x13b13b13b13b14UL, 0x11111111111112UL, 0xf0f0f0f0f0f10UL,
  0xc30c30c30c30dUL, 0xa3d70a3d70a3eUL, 0x8d3dcb08d3dccUL, 0x7c1f07c1f07c2UL,
  0x63e7063e7063fUL, 0x5397829cbc14fUL, 0x47dc11f7047ddUL, 0x3f03f03f03f04UL,
  0x329161f9add3dUL, 0x2a3a0fd5c5f03UL, 0x243f6f0243f70UL, 0x1fc07f01fc080UL,
  0x1970e4f80cb88UL, 0x15390948f40ffUL, 0x123456789abceUL, 0xfb18856506deUL,
  0x7ec3184357a5UL, 0x3fb063839b7eUL, 0x1fec0c7834dfUL, 0x100000000000UL,
  0x80000000000UL, 0x40000000000UL, 0x20000000000UL, 0x10000000000UL,
  0x8000000000UL, 0x4000000000UL, 0x2000000000UL, 0x1000000000UL,
  0x800000000UL, 0x400000000UL, 0x200000000UL, 0x100000000UL,
  0x80000000UL, 0x40000000UL, 0x20000000UL, 0x10000000UL,
};
// next and end: the place of the next object that never was one, and what the place after the last of them would be.
struct __ftl_ck_bin { char* head; char* tail; long queued; char* next; char* end; };
__thread struct __ftl_ck_bin __ftl_ck_bins[__FTL_CK_CLASSES];
__thread long __ftl_ck_cached;
// What was the last object in the queue of a bin some time ago, and how many bytes this thread has freed since then.
struct __ftl_ck_mark { char* tail; long since; };
__thread struct __ftl_ck_mark __ftl_ck_marks[__FTL_CK_CLASSES];
// What threads have freed and others can have, in batches, so that nobody takes all of it. And what threads that have ended
// left of the memory for new objects: the first slot of each such rest says where it ends and what the next one is.
struct __ftl_ck_batch { char* head; char* tail; long queued; struct __ftl_ck_batch* more; };
struct __ftl_ck_region { char* top; char* committed; char* ends[2]; struct __ftl_ck_batch spare; char* rests; };
struct __ftl_ck_region __ftl_ck_regions[__FTL_CK_CLASSES];  // check_stub_heap() in arch/x64/codegen.cpp knows how large one is
_Static_assert(sizeof(struct __ftl_ck_region) == 72, "");
struct __ftl_ck_batch* __ftl_ck_unused_batches;
int __ftl_ck_heap_ready;
int __ftl_ck_lock;
#define __FTL_CK_LOCK() do { if (__FTL_LOCK4(&__ftl_ck_lock) != 0) __ftl_mutex_lock_slow(&__ftl_ck_lock); } while (0)
#define __FTL_CK_UNLOCK() do { if (__FTL_UNLOCK4(&__ftl_ck_lock) == 2) __ftl_futex_wake(&__ftl_ck_lock, 1); } while (0)
// Where in its slot, number k of class c, an object is. Objects of more than __FTL_CK_SMALL bytes, which are in the slots of
// 1 KB and more, start at a multiple of 256: then the table of their ends also knows the pointers to their first bytes.
// Only few objects of one class start at the same distance from a page, because the size of their slots is an odd multiple of
// 256. From 1 MB on, where slots have pages of their own, each of 16 slots has another distance: see __ftl_big_lead.
static inline unsigned long __ftl_ck_lead(long c, unsigned long k) {
  static const unsigned char order[16] = {1, 9, 5, 13, 3, 11, 7, 15, 2, 10, 6, 14, 4, 12, 8, 16};
  return c < __FTL_CK_COVERED ? 16 : c < __FTL_CK_TABLED ? 256 : order[k & 15] * 256UL;
}
// Where the addresses start that belong to a slot: the ones right before its object do, and the end of the last one.
static inline unsigned long __ftl_ck_first(long c) { return c < __FTL_CK_COVERED ? 9 : 241; }
// What decides the class for an object of n bytes. The slots of 1 KB to 512 KB are 256 bytes larger than that at least.
static inline unsigned long __ftl_ck_need(unsigned long n) {
  return n <= __FTL_CK_SMALL ? n + 8 : n <= 1256 ? 1024 : n <= 524288 ? n - 232 : n + 4112;
}
static inline long __ftl_ck_class(unsigned long s) {
  if (s <= 128) return (long)((s + 15) >> 4) - 1;
  int b = 63 - __builtin_clzll(s - 1);
  return b < 16 ? 8 + (b - 7) * 4 + (long)((s - 1) >> (b - 2) & 3) : 28 + b;
}
// The number of the slot that has the object of an address, or the first bytes before that object.
static inline unsigned long __ftl_ck_slot(long c, unsigned long a) {
  return __builtin_ftl_mulhi_u64(a - __ftl_ck_first(c) - __FTL_CK_REGION(c), __ftl_ck_inverse[c]);
}
// The table of the classes with slots of 1 MB and more, in the first slot of their region: size, bytes committed.
static inline unsigned long* __ftl_ck_entry(long c, char* o) {
  return (unsigned long*)__FTL_CK_REGION(c) + __ftl_ck_slot(c, (unsigned long)o) * 2;
}
static int __ftl_ck_open(char* p, long n) { return __builtin_syscall(__FTL_NR_mprotect, (long)p, n, 3) == 0; }
// The same for a part that is going to be full, in huge pages if it is large
static int __ftl_ck_open_huge(char* p, long n) {
  if (!__ftl_ck_open(p, n)) return 0;
  if (n >= 2097152) __builtin_syscall(__FTL_NR_madvise, (long)p, n, 14);
  return 1;
}
// The size of a batch.
static inline long __ftl_ck_enough(long sz) { return sz > __FTL_CK_GIVE / 8 ? 8 * sz : __FTL_CK_GIVE; }
// Gives the others these n bytes of freed objects. They become a part of the last batch if that is small, or if there is no
// memory for another one.
static void __ftl_ck_give(long c, char* head, char* tail, long n) {
  struct __ftl_ck_batch *s = &__ftl_ck_regions[c].spare, *x;
  __FTL_CK_LOCK();
  if (s->queued >= __ftl_ck_enough((long)__ftl_ck_sizes[c]) / 2) {
    if (!__ftl_ck_unused_batches) {
      long at = __builtin_syscall(__FTL_NR_mmap, 0, 65536, 3, 0x22, -1, 0);
      if (at > 0 || at < -4095) {
        x = __ftl_ck_unused_batches = (struct __ftl_ck_batch*)at;
        for (unsigned long k = 1; k < 65536 / sizeof *x; k++) x[k - 1].more = &x[k];
      }
    }
    if ((x = __ftl_ck_unused_batches)) {
      __ftl_ck_unused_batches = x->more;
      *x = *s;
      s->more = x;
      s->queued = 0;
    }
  }
  if (s->queued) *(char**)s->tail = head;
  else s->head = head;
  s->tail = tail;
  s->queued += n;
  __FTL_CK_UNLOCK();
}
// This thread has freed another batch. What it had freed before that, and has not needed since then, goes to the others.
__attribute__((noinline)) static void __ftl_ck_share(long c) {
  struct __ftl_ck_bin* b = &__ftl_ck_bins[c];
  struct __ftl_ck_mark* m = &__ftl_ck_marks[c];
  long enough = __ftl_ck_enough((long)__ftl_ck_sizes[c]);
  if (m->since < enough) return;
  long before = b->queued - m->since;
  if (m->tail && before >= enough / 2) {
    char* head = b->head;
    b->head = *(char**)m->tail;
    b->queued = m->since;
    __ftl_ck_give(c, head, m->tail, before);
  }
  m->tail = b->tail;
  m->since = 0;
}
// The opposite: adds batches to the queue of this thread until it has some object that it can use. The lock is taken.
static void __ftl_ck_get(long c) {
  struct __ftl_ck_bin* b = &__ftl_ck_bins[c];
  struct __ftl_ck_batch *s = &__ftl_ck_regions[c].spare, *x;
  while (s->queued && b->queued - (long)__ftl_ck_sizes[c] < __FTL_CK_KEEP) {
    if (b->queued) *(char**)b->tail = s->head;
    else b->head = s->head;
    b->tail = s->tail;
    b->queued += s->queued;
    if ((x = s->more)) {
      *s = *x;
      x->more = __ftl_ck_unused_batches;
      __ftl_ck_unused_batches = x;
    } else {
      s->queued = 0;
    }
    __ftl_ck_marks[c].tail = b->tail;
    __ftl_ck_marks[c].since = 0;
  }
}
// A batch may be very large, if it is all that was freed before there were other threads: gives the rest of it back.
static void __ftl_ck_split(long c) {
  struct __ftl_ck_bin* b = &__ftl_ck_bins[c];
  long sz = (long)__ftl_ck_sizes[c], enough = __ftl_ck_enough(sz), n = sz;
  if (b->queued <= 4 * enough) return;
  char *p = b->head, *tail = b->tail;
  for (; n < enough; n += sz) p = *(char**)p;
  __ftl_ck_marks[c].tail = b->tail = p;
  long rest = b->queued - n;
  b->queued = n;
  __ftl_ck_give(c, *(char**)p, tail, rest);
}
__attribute__((noinline)) static char* __ftl_ck_refill(long c, unsigned long size) {
  struct __ftl_ck_bin* b = &__ftl_ck_bins[c];
  struct __ftl_ck_region* r = &__ftl_ck_regions[c];
  long sz = (long)__ftl_ck_sizes[c];
  char* p = 0;
  __FTL_CK_LOCK();
  if (!__ftl_ck_heap_ready) {
    long at = __builtin_syscall(__FTL_NR_mmap, (long)__FTL_CK_REGION(0), 1L << 42, 0, 0x104022, -1, 0);
    if (at != (long)__FTL_CK_REGION(0)) {
      __FTL_CK_UNLOCK();
      return 0;
    }
    for (int k = 0; k < __FTL_CK_CLASSES; k++) {
      __ftl_ck_regions[k].committed = __ftl_ck_regions[k].top = (char*)__FTL_CK_REGION(k);
      __ftl_ck_regions[k].ends[0] = (char*)(__FTL_CK_ENDS + (__FTL_CK_REGION(k) >> 5));
      __ftl_ck_regions[k].ends[1] = (char*)__FTL_CK_LEFT(__FTL_CK_REGION(k));
    }
    __ftl_ck_heap_ready = 1;
  }
  if (__builtin_ftl_threads_used()) {
    __ftl_ck_get(c);
    if (b->queued - sz >= __FTL_CK_KEEP) {
      __FTL_CK_UNLOCK();
      __ftl_ck_split(c);
      return (char*)1;
    }
    if (r->rests) {
      char** rest = (char**)(b->next = r->rests);
      b->end = rest[-1], r->rests = rest[0];
      __FTL_CK_UNLOCK();
      rest[-1] = rest[0] = 0;
      return (char*)1;
    }
  }
  char* limit = (char*)(__FTL_CK_REGION(c) + (1UL << 36));
  if (c >= __FTL_CK_TABLED) {
    if (r->top == (char*)__FTL_CK_REGION(c) && __ftl_ck_open(r->top, 1L << (36 - (c - 27) + 4))) r->top += sz;
    long lead = (long)__ftl_ck_lead(c, __ftl_ck_slot(c, (unsigned long)r->top + 256));
    long n = (long)(((unsigned long)lead + size + 8 + 4095) & ~4095UL);
    if (r->top != (char*)__FTL_CK_REGION(c) && r->top + sz <= limit && __ftl_ck_open(r->top, n)) {
      p = r->top + lead;
      r->top += sz;
      __ftl_ck_entry(c, p)[1] = (unsigned long)n;
      if (n >= 2097152) __builtin_syscall(__FTL_NR_madvise, (long)(p - lead), n, 14);
    }
    __FTL_CK_UNLOCK();
    return p;
  }
  long n = sz >= 65536 ? sz : 65536 / sz * sz;
  char* top = r->top;
  // The regions differ only in high bits, so their first objects would all want the same lines of the caches, and so would
  // their entries in the table. Each region begins somewhere else.
  if (top == (char*)__FTL_CK_REGION(c)) top += (c * 2816 + sz - 1) / sz * sz;
  if (top + n >= limit) {
    __FTL_CK_UNLOCK();
    return 0;
  }
  // An object ends up to 8 bytes after its slot.
  if (top + n >= r->committed) {
    long have = r->committed - (char*)__FTL_CK_REGION(c), more = have < 65536 ? 65536 : have > 33554432 ? 33554432 : have;
    while (r->committed + more <= top + n) more *= 2;
    if (r->committed + more > limit) more = limit - r->committed;
    if (!__ftl_ck_open_huge(r->committed, more)) {
      __FTL_CK_UNLOCK();
      return 0;
    }
    r->committed += more;
  }
  if (c < __FTL_CK_COVERED && (char*)__FTL_CK_LEFT(top + n + 16) > r->ends[1]) {
    long have = r->ends[1] - (char*)__FTL_CK_LEFT(__FTL_CK_REGION(c)), more = have < 65536 ? 65536 : have > 33554432 ? 33554432 : have;
    while (r->ends[1] + more < (char*)__FTL_CK_LEFT(top + n + 16)) more *= 2;
    if (!__ftl_ck_open_huge(r->ends[1], more)) {
      __FTL_CK_UNLOCK();
      return 0;
    }
    r->ends[1] += more;
  }
  r->top = top + n;
  __FTL_CK_UNLOCK();
  b->next = top + __ftl_ck_lead(c, 0);
  b->end = b->next + n;
  return (char*)1;
}
// A large object is made where an old one was. If its memory is gone, it all goes, for then it comes back in huge pages.
__attribute__((noinline)) static void __ftl_ck_renew(long c, char* p) {
  unsigned long *e = __ftl_ck_entry(c, p), head[3];
  int gone = (__FTL_CK_WORD(p, -2) & __FTL_CK_PURGED) != 0;
  if (!gone) __ftl_ck_cached -= (long)e[1];
  if (e[1] < 2097152 || !gone) return;
  memcpy(head, p - 24, 24);
  __builtin_syscall(__FTL_NR_madvise, (long)(p - 24) & ~4095L, (long)e[1], 4);
  memcpy(p - 24, head, 24);
}
__attribute__((noinline)) static char* __ftl_ck_take_slow(long c, unsigned long n) {
  char* p = __ftl_ck_refill(c, n);
  if (p != (char*)1) {
    __ftl_last_block_zeroed = 1;
    return p;
  }
  struct __ftl_ck_bin* b = &__ftl_ck_bins[c];
  long sz = (long)__ftl_ck_sizes[c];
  if (b->queued - sz >= __FTL_CK_KEEP) {
    p = b->head;
    b->head = *(char**)p;
    b->queued -= sz;
    __ftl_last_block_zeroed = 0;
    if (c >= __FTL_CK_TABLED) __ftl_ck_renew(c, p);
    return p;
  }
  p = b->next;
  b->next += sz;
  __ftl_last_block_zeroed = 1;
  return p;
}
// Makes sure that a large object has size bytes, for the slots that were used for something smaller before.
__attribute__((noinline)) static int __ftl_ck_extend(unsigned long* e, char* o, unsigned long size) {
  char* slot = (char*)((unsigned long)(o - 16) & ~4095UL);
  unsigned long n = ((unsigned long)(o - slot) + size + 8 + 4095) & ~4095UL;
  if (n <= e[1]) return 1;
  if (!__ftl_ck_open(slot + e[1], (long)(n - e[1]))) return 0;
  if (n >= 2097152) __builtin_syscall(__FTL_NR_madvise, (long)slot, (long)n, 14);
  e[1] = n;
  return 1;
}
// The header of a large object only says that it is large.
static inline void __ftl_ck_mark(char* o, unsigned long n, unsigned kind) {
  *(unsigned long*)(o - 8) = (__FTL_CK_LIVE + (n < __FTL_CK_LARGE ? n : __FTL_CK_LARGE)) << 32 | kind;
}
// What the table says for the n bytes of a small object at o.
#define __FTL_CK_ROW(r) {888+r,880+r,872+r,864+r,856+r,848+r,840+r,832+r,824+r,816+r,808+r,800+r,792+r,784+r,776+r,768+r,760+r,752+r,744+r,736+r,728+r,720+r,712+r,704+r,696+r,688+r,680+r,672+r,664+r,656+r,648+r,640+r,632+r,624+r,616+r,608+r,600+r,592+r,584+r,576+r,568+r,560+r,552+r,544+r,536+r,528+r,520+r,512+r,504+r,496+r,488+r,480+r,472+r,464+r,456+r,448+r,440+r,432+r,424+r,416+r,408+r,400+r,392+r,384+r,376+r,368+r,360+r,352+r,344+r,336+r,328+r,320+r,312+r,304+r,296+r,288+r,280+r,272+r,264+r,256+r,248+r,240+r,232+r,224+r,216+r,208+r,200+r,192+r,184+r,176+r,168+r,160+r,152+r,144+r,136+r,128+r,120+r,112+r,104+r,96+r,88+r,80+r,72+r,64+r,56+r,48+r,40+r,32+r,24+r,16+r,8+r,r}
const unsigned short __ftl_ck_rows[8][112] = {
  __FTL_CK_ROW(0), __FTL_CK_ROW(1), __FTL_CK_ROW(2), __FTL_CK_ROW(3), __FTL_CK_ROW(4), __FTL_CK_ROW(5), __FTL_CK_ROW(6), __FTL_CK_ROW(7),
};
// The upper bits of that word in the header of a freed object: where it was freed, as the distance of the name of that place
// from this table. 0: not known.
static inline unsigned __ftl_ck_where(const char* site) {
  unsigned long d = (unsigned long)site - (unsigned long)__ftl_ck_rows + (1UL << 22);
  return d >> 23 ? 0 : (unsigned)d << 9;
}
static inline void __ftl_ck_fill(char* o, unsigned long n) {
  memcpy(__FTL_CK_LEFT(o), &__ftl_ck_rows[n & 7][111 - (n >> 3)], ((n + 7) >> 3) * 2);
}
static inline char* __ftl_ck_take(unsigned long n, unsigned kind) {
  if (n > __FTL_CK_MAX) return 0;
  __ftl_ck_changes++;
  long c = __ftl_ck_class(__ftl_ck_need(n));
  struct __ftl_ck_bin* b = &__ftl_ck_bins[c];
  long sz = (long)__ftl_ck_sizes[c];
  char* p;
  if (b->queued - sz >= __FTL_CK_KEEP) {
    p = b->head;
    b->head = *(char**)p;
    b->queued -= sz;
    __ftl_last_block_zeroed = 0;
    if (c >= __FTL_CK_TABLED) __ftl_ck_renew(c, p);
  } else if (b->next + sz <= b->end) {
    p = b->next;
    b->next += sz;
    __ftl_last_block_zeroed = 1;
  } else {
    p = __ftl_ck_take_slow(c, n);
    if (!p) return 0;
  }
  if (c >= __FTL_CK_TABLED) {
    unsigned long* e = __ftl_ck_entry(c, p);
    if (!__ftl_ck_extend(e, p, n)) return 0;
    e[0] = n;
  }
  __ftl_ck_mark(p, n, kind);
  if (n <= __FTL_CK_SMALL) __ftl_ck_fill(p, n);
  return p;
}
static void __ftl_ck_forget(unsigned short* from, unsigned short* to) {
  char *a = (char*)(((unsigned long)from + 4095) & ~4095UL), *b = (char*)((unsigned long)to & ~4095UL);
  if (b - a < 1 << 21) {  // to have it again would cost more
    memset(from, 0, (unsigned long)((char*)to - (char*)from));
    return;
  }
  memset(from, 0, (unsigned long)(a - (char*)from));
  memset(b, 0, (unsigned long)((char*)to - b));
  __builtin_syscall(__FTL_NR_madvise, (long)a, b - a, 4);
}
// The object o in the slot of p changes or goes away: takes it out of the tables. In front of the header of an object in a
// slot of 1 KB and more are two words that say what it has in them, if anything: the part that has numbers of what is left, in
// units of 8 bytes from the slot on, and the entries of the table of ends.
static inline void __ftl_ck_uncover(char* p, char* o, long c, unsigned long header) {
  if (c < __FTL_CK_COVERED) {
    memset(__FTL_CK_LEFT(o), 0, (((header >> 32) - __FTL_CK_LIVE + 7) >> 3) * 2);
    return;
  }
  unsigned long *part = (unsigned long*)(p - 24), *has = (unsigned long*)(p - 16);
  if (*part) {
    __ftl_ck_forget(__FTL_CK_LEFT(p - 16) + (*part & 0xffffffffUL), __FTL_CK_LEFT(p - 16) + (*part >> 32));
    *part = 0;
  }
  if (*has) {
    memset(&__FTL_CK_END(has) + (*has >> 32), 0, (*has & 0xffffffffUL) * 8);
    *has = 0;
  }
}
void* __ftl_ck_malloc(unsigned long n) {
  char* p = __ftl_ck_take(n, __FTL_CK_MALLOC);
  if (!p) errno = 12;
  return p;
}
char* __ftl_ck_new(long n, unsigned kind) {
  char* p = n < 0 ? 0 : __ftl_ck_take((unsigned long)n, kind);
  if (!p) __ftl_out_of_memory();
  return p;
}
char* __ftl_ck_zeroed(long n) {
  char* p = __ftl_ck_new(n, __FTL_CK_MALLOC);
  if (!__ftl_last_block_zeroed) memset(p, 0, (unsigned long)n);
  return p;
}
void* __ftl_ck_calloc(unsigned long n, unsigned long m) {
  unsigned long t = n * m;
  char* p = m && t / m != n ? 0 : __ftl_ck_take(t, __FTL_CK_MALLOC);
  if (!p) {
    errno = 12;
    return 0;
  }
  if (!__ftl_last_block_zeroed) memset(p, 0, t);
  return p;
}
void* __ftl_ck_memalign(unsigned long al, unsigned long n, unsigned kind) {
  if (al <= 16 || (al <= 256 && n > __FTL_CK_SMALL)) return __ftl_ck_take(n, kind);
  if (n > __FTL_CK_MAX - al) return 0;
  char* p = __ftl_ck_take(n + al, kind);
  if (!p) return 0;
  char* q = (char*)(((unsigned long)p + al - 1) & ~(al - 1));
  long c = (long)((unsigned long)p >> 36 & 63);
  if (n + al <= __FTL_CK_SMALL) __ftl_ck_uncover(p, p, c, *(unsigned long*)(p - 8));
  if (q != p) *(unsigned long*)(p - 8) = (unsigned long)__FTL_CK_MOVED << 32 | (unsigned)(q - p);
  __ftl_ck_mark(q, n, kind);
  if (c < __FTL_CK_COVERED) __ftl_ck_fill(q, n);
  if (c >= __FTL_CK_TABLED) __ftl_ck_entry(c, p)[0] = n;
  return q;
}

// What an address belongs to.
enum { __FTL_CK_UNKNOWN, __FTL_CK_IN_HEAP, __FTL_CK_IN_FREED, __FTL_CK_IN_NONE, __FTL_CK_IN_STACK, __FTL_CK_IN_GLOBAL };
struct __ftl_ck_object { unsigned long start, size, state, kind; char* slot; };  // all of one size, so that a copy does not wait for them
struct __ftl_ck_global { unsigned long start, size; };
// The linker fills these in: the globals that a pointer can reach which the compiler loses track of, by address.
struct __ftl_ck_global __ftl_ck_globals[1];
long __ftl_ck_globals_count;
extern unsigned long* __ftl_envp;
// Where the stack of this thread starts, and how far down it can go.
__thread unsigned long __ftl_ck_stack_top;
__thread unsigned long __ftl_ck_stack_low;
// A second stack, for large locals and for alloca. Its objects are in a list, by address. The word before each of them says
// which part of it has numbers of what is left, in units of 8 bytes.
#define __FTL_CK_LOCALS 262144
#define __FTL_CK_LOCALS_SIZE (1L << 30)
struct __ftl_ck_locals { long count; char* open; struct __ftl_ck_global at[__FTL_CK_LOCALS - 1]; };
__thread struct __ftl_ck_locals* __ftl_ck_locals;
static inline int __ftl_ck_is_local(unsigned long a) {
  struct __ftl_ck_locals* l = __ftl_ck_locals;
  return l && a >= (unsigned long)l && a - (unsigned long)l < sizeof *l + __FTL_CK_LOCALS_SIZE;
}
// Which of the n objects of a table is a in? Between them is no object.
static inline void __ftl_ck_search(struct __ftl_ck_object* o, const struct __ftl_ck_global* g, long n, unsigned long a, int state) {
  long lo = 0, hi = n;
  while (hi - lo > 1) {
    long mid = (lo + hi) / 2;
    if (g[mid].start <= a) lo = mid;
    else hi = mid;
  }
  o->state = __FTL_CK_IN_NONE, o->start = a;
  if (n && a - g[lo].start <= g[lo].size) o->start = g[lo].start, o->size = g[lo].size, o->state = state;
}
// What the kernel tells the signal handler that this thread is in, a siginfo_t and a ucontext_t: they are on the stack, but the
// table has nothing about them.
__thread unsigned long __ftl_ck_told[2];
static inline int __ftl_ck_is_told(unsigned long a) {
  return __ftl_ck_told[0] && (a - __ftl_ck_told[0] < 128 || a - __ftl_ck_told[1] < 968);
}
// Large parts of the addresses that nothing of the program is in, next to the tables: see __ftl_hunt_map
static struct __ftl_ck_global __ftl_ck_own[4];
static int __ftl_ck_owned;
static int __ftl_ck_is_own(unsigned long a) {
  if (a - __FTL_CK_ENDS < 1UL << 42 || a - __FTL_CK_LEFTS < 1UL << 45) return 1;
  for (int k = 0; k < __ftl_ck_owned; ++k)
    if (a - __ftl_ck_own[k].start < __ftl_ck_own[k].size) return 1;
  return 0;
}
static struct __ftl_ck_object __ftl_ck_find(unsigned long a) {
  struct __ftl_ck_object o;
  o.start = o.size = 0, o.state = __FTL_CK_UNKNOWN, o.kind = 0, o.slot = 0;
  if (__FTL_CK_IS_HEAP(a)) {
    long c = (long)(a >> 36 & 63);
    unsigned long base = __FTL_CK_REGION(c), sz = __ftl_ck_sizes[c];
    o.state = __FTL_CK_IN_NONE, o.start = a;
    if (a < base + __ftl_ck_first(c)) return o;
    unsigned long k = __ftl_ck_slot(c, a);
    char* p = (char*)(base + k * sz) + __ftl_ck_lead(c, k);
    if (p > __ftl_ck_regions[c].top || (c >= __FTL_CK_TABLED && !k)) return o;
    o.slot = p;
    if (__FTL_CK_WORD(p, -1) == __FTL_CK_MOVED) p += __FTL_CK_WORD(p, -2);
    unsigned tag = __FTL_CK_WORD(p, -1);
    o.kind = __FTL_CK_WORD(p, -2) & 0xff;
    if (tag >= __FTL_CK_LIVE && tag <= 0x7fffffffu) {
      o.size = c >= __FTL_CK_TABLED ? *__ftl_ck_entry(c, o.slot) : tag - __FTL_CK_LIVE;
      o.state = __FTL_CK_IN_HEAP, o.start = (unsigned long)p;
    } else if (tag == __FTL_CK_FREED && a - (unsigned long)o.slot < sz - 8) {
      // The last address of a slot, where the header of the next object is, is rather a pointer to before that object.
      o.state = __FTL_CK_IN_FREED, o.start = (unsigned long)p;
    }
    return o;
  }
  struct __ftl_ck_global* g = __ftl_ck_globals;
  long n = __ftl_ck_globals_count;
  if (n && a + 16 >= g[0].start && a <= g[n - 1].start + g[n - 1].size) {
    __ftl_ck_search(&o, g, n, a, __FTL_CK_IN_GLOBAL);
    return o;
  }
  struct __ftl_ck_locals* l = __ftl_ck_locals;
  if (__ftl_ck_is_local(a)) {
    __ftl_ck_search(&o, l->at, l->count, a, __FTL_CK_IN_STACK);
    return o;
  }
  if (a < 4096 || a >> 47 || __ftl_ck_is_told(a)) return o;
  // A local on the stack: the numbers for it tell where it is.
  const unsigned short* e = __FTL_CK_LEFT(a);
  unsigned long p = a & ~7UL;
  if (!*e && p == a && e[-1] == 8) e--, p -= 8;
  unsigned long end = *e < __FTL_CK_MOST ? p + *e : __FTL_CK_END(a);
  if (*e && *e <= __FTL_CK_MOST && end && end < __FTL_CK_NO_END && a <= end) {
    while (e[-1] == (*e + 8 < __FTL_CK_MOST ? *e + 8 : __FTL_CK_MOST)) e--, p -= 8;
    // A large one is entered in parts. Then it is not known where it starts.
    if (end - p <= 65536 || p & 65535) o.start = p, o.size = end - p, o.state = __FTL_CK_IN_STACK;
  } else if (__ftl_ck_is_own(a) || (a >= __ftl_ck_stack_low && a < __ftl_ck_stack_top && (unsigned long)&o >= __ftl_ck_stack_low && (unsigned long)&o < __ftl_ck_stack_top)) {
    o.state = __FTL_CK_IN_NONE, o.start = a;
  }
  return o;
}

// Programs also compute with pointers to in front of a buffer, or to far behind it. The table has nothing for those, so this
// remembers what was found for the last ones in the heap, for as long as nothing is made or freed.
long __ftl_ck_changes;
struct __ftl_ck_recent { unsigned long p; long when; struct __ftl_ck_object x; };
static __thread struct __ftl_ck_recent __ftl_ck_recents[64];
static struct __ftl_ck_object __ftl_ck_find_again(unsigned long p) {
  if (!__FTL_CK_IS_HEAP(p)) return __ftl_ck_find(p);
  struct __ftl_ck_recent* r = &__ftl_ck_recents[(p ^ p >> 12) & 63];
  if (r->p != p || r->when != __ftl_ck_changes) r->when = __ftl_ck_changes, r->x = __ftl_ck_find(p), r->p = p;
  return r->x;
}

// The tables can be read for every address, and can be written where that is needed: what is open for globals,
static int __ftl_ck_open_ends[2];
// for the stack of this thread, and for its second stack in both of them.
static __thread char* __ftl_ck_open_stack[3][2];
static int __ftl_ck_open_table(const struct __ftl_ck_object* x, char* from, char* to, int left) {
  if (x->state == __FTL_CK_IN_STACK) {
    char** o = __ftl_ck_open_stack[__ftl_ck_is_local(x->start) ? 1 + left : 0];
    char* first = (char*)((unsigned long)from & ~4095UL) - 65536;
    if (!o[0]) o[0] = o[1] = first;
    if (from < o[0]) {
      if (!__ftl_ck_open(first, o[0] - first)) return 0;
      o[0] = first;
    }
    if (to > o[1]) {
      char* last = (char*)(((unsigned long)to + 4095) & ~4095UL) + 65536;
      if (!__ftl_ck_open(o[1], last - o[1])) return 0;
      o[1] = last;
    }
    return 1;
  }
  if (x->state == __FTL_CK_IN_HEAP) {
    char** end = &__ftl_ck_regions[x->start >> 36 & 63].ends[left];
    if (to <= *end) return 1;
    unsigned long base = x->start & ~((1UL << 36) - 1);
    char* first = left ? (char*)__FTL_CK_LEFT(base) : (char*)&__FTL_CK_END(base);
    int ok = 1;
    __FTL_CK_LOCK();
    if (to > *end) {
      long have = *end - first, more = have < 65536 ? 65536 : have, all = 1L << (left ? 34 : 31);
      while (*end + more < to) more *= 2;
      if (have + more > all) more = all - have;
      ok = __ftl_ck_open_huge(*end, more);
      if (ok) *end += more;
    }
    __FTL_CK_UNLOCK();
    return ok;
  }
  int* open = &__ftl_ck_open_ends[left];
  if (!*open) {
    struct __ftl_ck_global* last = &__ftl_ck_globals[__ftl_ck_globals_count - 1];
    unsigned long a = __ftl_ck_globals[0].start, b = last->start + last->size;
    a = left ? (unsigned long)__FTL_CK_LEFT(a) : (unsigned long)&__FTL_CK_END(a);
    b = left ? (unsigned long)__FTL_CK_LEFT(b) + 2 : (unsigned long)&__FTL_CK_END(b) + 8;
    a &= ~4095UL;
    *open = b - a < 1UL << 26 && __ftl_ck_open((char*)a, (long)((b - a + 4095) & ~4095UL)) ? 1 : -1;
  }
  return *open > 0;
}
// Enters what is left of x, for the part of it that p is in.
__attribute__((noinline)) static void __ftl_ck_cover_left(const struct __ftl_ck_object* x, unsigned long p) {
  unsigned long from = x->start & ~7UL, end = x->start + x->size, to = end;
  if (x->size > 65536) {
    unsigned long part = p & ~65535UL;
    if (part > from) from = part;
    if (part + 65536 < to) to = part + 65536;
  }
  unsigned short *a = __FTL_CK_LEFT(from), *b = __FTL_CK_LEFT(to + 7);
  if (!__ftl_ck_open_table(x, (char*)a, (char*)b, 1)) return;
  unsigned long first = x->start, *part = 0;
  if (x->state == __FTL_CK_IN_HEAP && (first >> 36 & 63) >= __FTL_CK_COVERED) first = (unsigned long)x->slot - 16, part = (unsigned long*)(x->slot - 24);
  if (x->state == __FTL_CK_IN_STACK && __ftl_ck_is_local(first)) part = (unsigned long*)first - 1;
  if (part) {
    unsigned long lo = (from - first) >> 3, hi = (to + 7 - first) >> 3, old = *part, both;
    do {
      if (old && (old & 0xffffffffUL) < lo) lo = old & 0xffffffffUL;
      if (old && old >> 32 > hi) hi = old >> 32;
      both = hi << 32 | lo;
    } while (!__atomic_compare_exchange_n(part, &old, both, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED));
  }
  // Four numbers at a time, as long as all of them are the largest there is, or none of them.
  unsigned long left = end - from, four = __FTL_CK_MOST * 0x0001000100010001UL;
  for (; b - a >= 4 && left >= __FTL_CK_MOST + 24; a += 4, left -= 32) memcpy(a, &four, 8);
  for (; a < b && left > __FTL_CK_MOST; left -= 8) *a++ = __FTL_CK_MOST;
  four = left * 0x0001000100010001UL - 0x0018001000080000UL;
  for (; b - a >= 4 && left >= 32; a += 4, left -= 32, four -= 0x0020002000200020UL) memcpy(a, &four, 8);
  for (; a < b; left -= 8) *a++ = (unsigned short)left;
}
// Enters the end of x.
__attribute__((noinline)) static void __ftl_ck_cover_end(const struct __ftl_ck_object* x) {
  unsigned long end = x->start + x->size, *from = &__FTL_CK_END(x->start + 255), *to = &__FTL_CK_END(end) + 1;
  if (!__ftl_ck_open_table(x, (char*)from, (char*)to, 0)) return;
  if (x->state == __FTL_CK_IN_HEAP) {
    unsigned long* has = (unsigned long*)(x->slot - 16);
    *has = (unsigned long)(from - &__FTL_CK_END(has)) << 32 | (unsigned long)(to - from);
  }
  while (from < to) *from++ = end;
}
// A local variable of n bytes on the second stack goes away.
static void __ftl_ck_uncover_local(unsigned long a, unsigned long n) {
  unsigned long part = *((unsigned long*)a - 1);
  if (part) __ftl_ck_forget(__FTL_CK_LEFT(a) + (part & 0xffffffffUL), __FTL_CK_LEFT(a) + (part >> 32));
  if (n > __FTL_CK_MOST && __FTL_CK_END(a + 255)) memset(&__FTL_CK_END(a + 255), 0, (((a + n) >> 8) - ((a + 255) >> 8) + 1) * 8);
}
// The program did not get the memory at p from the compiler or from malloc: it is a string literal, or an argument of main, or
// from mmap. There are no objects, so the whole page gets a number that is enough for everything, unless objects are in it.
// If it was only read so far, the number is not enough for a write. The stack of this thread is none of that: functions are going
// to have their locals there.
__attribute__((noinline)) static void __ftl_ck_cover_unknown(unsigned long p, int write) {
  if (p < 4096 || p >> 47 || (p >= __ftl_ck_stack_low && p < __ftl_ck_stack_top) || __ftl_ck_is_told(p)) return;
  unsigned long from = p & ~4095UL, to = from + 4096, k = (unsigned long)__ftl_ck_globals_count;
  if (k && p < __ftl_ck_globals[0].start && to > __ftl_ck_globals[0].start - 16) to = (__ftl_ck_globals[0].start - 16) & ~7UL;
  unsigned long last = k ? __ftl_ck_globals[k - 1].start + __ftl_ck_globals[k - 1].size : 0;
  if (k && p >= last && from < last) from = (last + 15) & ~7UL;
  if (p >= __ftl_ck_stack_top && from < __ftl_ck_stack_top) from = (__ftl_ck_stack_top + 7) & ~7UL;
  if (p < from || p >= to) return;
  unsigned short *a = __FTL_CK_LEFT(from), *b = __FTL_CK_LEFT(to);
  unsigned long *first = &__FTL_CK_END(from + 255), *end = &__FTL_CK_END(to);
  for (unsigned short* e = a; e < b; e++)
    if (*e && *e < __FTL_CK_MOST) return;
  for (unsigned long* e = first; e < end; e++)
    if (*e && *e != __FTL_CK_NO_END) return;
  char *page = (char*)((unsigned long)a & ~4095UL), *page2 = (char*)((unsigned long)first & ~4095UL);
  if (!__ftl_ck_open(page, 4096) || (first < end && !__ftl_ck_open(page2, 4096))) return;
  while (a < b) *a++ = write ? __FTL_CK_MOST : 0xffff;
  while (first < end) *first++ = __FTL_CK_NO_END;
}
// p was found to be in x: the next check of it does not have to come here.
static inline void __ftl_ck_met(const struct __ftl_ck_object* x, unsigned long p, int write) {
  if (p >> 47) return;
  unsigned left = *__FTL_CK_LEFT(p);
  if (x->state == __FTL_CK_UNKNOWN) {
    if (!left || (write && left > __FTL_CK_MOST)) __ftl_ck_cover_unknown(p, write);
    return;
  }
  if ((x->state < __FTL_CK_IN_STACK && x->state != __FTL_CK_IN_HEAP) || p - x->start >= x->size) return;
  if (!left) __ftl_ck_cover_left(x, p);
  if (x->size > __FTL_CK_MOST && __FTL_CK_END(p) != x->start + x->size) __ftl_ck_cover_end(x);
}

static char* __ftl_ck_text(char* o, const char* s) {
  while (*s) *o++ = *s++;
  return o;
}
static char* __ftl_ck_number(char* o, unsigned long v) {
  char b[24];
  int k = 0;
  do b[k++] = (char)('0' + v % 10);
  while (v /= 10);
  while (k) *o++ = b[--k];
  return o;
}
static char* __ftl_ck_bytes(char* o, unsigned long v) {
  return __ftl_ck_text(__ftl_ck_number(o, v), v == 1 ? " byte" : " bytes");
}
static char* __ftl_ck_address(char* o, unsigned long v) {
  o = __ftl_ck_text(o, "0x");
  int k = 60;
  while (k && !(v >> k & 15)) k -= 4;
  for (; k >= 0; k -= 4) *o++ = "0123456789abcdef"[v >> k & 15];
  return o;
}
static char* __ftl_ck_object_name(char* o, const struct __ftl_ck_object* x) {
  o = __ftl_ck_text(o, x->state == __FTL_CK_IN_STACK ? "a stack object of " : x->state == __FTL_CK_IN_GLOBAL ? "a global object of " : "a heap object of ");
  return __ftl_ck_bytes(o, x->size);
}
static char* __ftl_ck_freed_at(char* o, const struct __ftl_ck_object* x) {
  unsigned at = __FTL_CK_WORD((char*)x->start, -2) >> 9;
  if (!at) return o;
  const char* s = (const char*)__ftl_ck_rows + at - (1L << 22) + 1;
  o = __ftl_ck_text(o, " at ");
  for (int k = 0; k < 500 && s[k]; k++) *o++ = s[k];
  return o;
}
void (*__ftl_ck_hook)(const char* text, long n);  // who wants to know of a report, before it is written
__attribute__((noinline, noreturn, cold)) static void __ftl_ck_stop(char* text, char* o, int cwe) {
  o = __ftl_ck_text(o, " [CWE-");
  o = __ftl_ck_text(__ftl_ck_number(o, (unsigned long)cwe), "]\n");
  if (__ftl_ck_hook) __ftl_ck_hook(text, o - text);
  __builtin_syscall(__FTL_NR_write, 2, (long)text, o - text);
  __builtin_syscall(__FTL_NR_exit_group, 1);
  __builtin_unreachable();
}
// A site is a letter, r for a read or w for a write, and then file:line:column. See __ftl_ck_each for the letter m.
// Where the program called the library: see ir/check_places.cpp
__thread const char* __ftl_ck_at;
const char* __ftl_ck_from(const char* site) {
  const char* before = __ftl_ck_at;
  __ftl_ck_at = site;
  return before;
}
void __ftl_ck_calls(const char* site) { __ftl_ck_at = site; }
static char* __ftl_ck_begin(char* o, const char* site) {
  if (!site || !site[1]) site = __ftl_ck_at;  // it was in the library
  if (site) {
    const char* s = site + 1;
    for (int k = 0; *s && k < 900; k++) *o++ = *s++;
    o = __ftl_ck_text(o, ": ");
  }
  return __ftl_ck_text(o, "runtime error: ");
}
__attribute__((noinline, noreturn, cold)) void __ftl_ck_bad_access(unsigned long a, unsigned long n, const char* site, int write,
                                                                  const struct __ftl_ck_object* x) {
  char text[1400], *o = __ftl_ck_begin(text, site);
  int cwe = write ? 787 : 125;
  const char* what = write ? "write of " : "read of ";
  if (a < 4096) {
    o = __ftl_ck_text(o, write ? "write to a null pointer" : "read from a null pointer");
    if (a) o = __ftl_ck_bytes(__ftl_ck_text(o, " plus "), a);
    __ftl_ck_stop(text, o, 476);
  }
  o = __ftl_ck_bytes(__ftl_ck_text(o, what), n);
  if (x->state == __FTL_CK_IN_FREED) {
    __ftl_ck_stop(text, __ftl_ck_freed_at(__ftl_ck_text(o, " in a heap object that was freed"), x), 416);
  }
  if (x->state == __FTL_CK_IN_NONE) {
    o = __ftl_ck_address(__ftl_ck_text(o, " at "), a);
    if (x->start != a) o = __ftl_ck_address(__ftl_ck_text(o, " through a pointer to "), x->start);
    __ftl_ck_stop(text, __ftl_ck_text(o, ", where no object is"), cwe);
  }
  unsigned long end = x->start + x->size;
  if (a < x->start) {
    o = __ftl_ck_bytes(__ftl_ck_text(o, ", "), x->start - a);
    o = __ftl_ck_text(o, " before the start of ");
  } else if (a >= end) {
    if (a > end) o = __ftl_ck_bytes(__ftl_ck_text(o, ", "), a - end);
    o = __ftl_ck_text(o, a > end ? " past the end of " : " at the end of ");
  } else {
    o = __ftl_ck_bytes(__ftl_ck_text(o, " that starts "), end - a);
    o = __ftl_ck_text(o, " before the end of ");
  }
  __ftl_ck_stop(text, __ftl_ck_object_name(o, x), cwe);
}
// Are the n bytes at a, at least one, inside of x?
static inline int __ftl_ck_inside(const struct __ftl_ck_object* x, unsigned long a, unsigned long n) {
  if (x->state == __FTL_CK_UNKNOWN) return a >= 4096;
  return x->state != __FTL_CK_IN_FREED && x->state != __FTL_CK_IN_NONE && x->size && a - x->start <= x->size && n <= x->size - (a - x->start);
}
// The memory at a is none that the program got from the compiler or from malloc, such as an argument of main. A pointer
// that is just wrong leads here too: this touches the memory, so that the report of the fault tells where the program was.
static __thread const char* __ftl_ck_touches;
static __thread unsigned long __ftl_ck_touched;
static void __ftl_ck_touch(unsigned long a, const char* site) {
  __ftl_ck_touches = site, __ftl_ck_touched = a;
  if (site && *site == 'w') __atomic_fetch_or((char*)a, 0, __ATOMIC_RELAXED);
  else (void)*(volatile char*)a;
  __ftl_ck_touches = 0;
}
unsigned long __ftl_ck_slow(unsigned long a, unsigned long base, unsigned long n, const char* site);
// A check that stands for several accesses did not pass. Its site is an m and then lines: f and a file, or the letter of an
// access, its distance from a, its size, and its line and column in the last file. This checks one after the other, so that
// the report names the first that is wrong. object is what the compiler knows of the object, see __ftl_ck_slow.
static void __ftl_ck_each(unsigned long a, unsigned long base, unsigned long object, const char* s) {
  char site[1000];
  long file = 1;
  for (s++; *s; s++) {
    char kind = *s++;
    if (kind == 'f') {
      for (file = 1; *s != '\n'; s++) if (file < 900) site[file++] = *s;
      continue;
    }
    unsigned long v[2] = {0, 0};
    for (int k = 0; k < 2; k++, s++)
      for (; *s != ','; s++) v[k] = v[k] * 10 + (unsigned long)(*s - '0');
    long o = file;
    for (; *s != '\n'; s++) if (o < 990) site[o++] = *s;
    site[0] = kind, site[o] = 0;
    __ftl_ck_slow(a + v[0], base, v[1] | object, site);
  }
}
// The precise check: may n bytes at a be accessed through a pointer made from base? Returns if so. When the compiler knows
// the object, base is its start, and the upper half of n is its size plus 1, with the highest bit set. A size from the
// program that is negative has more high bits set than that. The result is how much the object has from a on.
__attribute__((noinline)) unsigned long __ftl_ck_slow(unsigned long a, unsigned long base, unsigned long n, const char* site) {
  struct __ftl_ck_object x;
  const char* parts = site && *site == 'm' ? site : 0;
  unsigned long object = 0;
  if (n >> 63 && n >> 44 != 0xfffff) {
    x.start = base, x.size = (n >> 32 & 0x7fffffff) - 1, x.kind = 0, x.slot = 0;
    x.state = base < (unsigned long)&x ? __FTL_CK_IN_GLOBAL : __FTL_CK_IN_STACK;
    object = n >> 32 << 32, n &= 0xffffffffUL;
  } else {
    x = __ftl_ck_find_again(base);
    // The heap has no memory in front of it that is of other use.
    if (x.state == __FTL_CK_UNKNOWN && __FTL_CK_IS_HEAP(a)) x.state = __FTL_CK_IN_NONE, x.start = base;
  }
  if (!n) return 0;
  if (__ftl_ck_inside(&x, a, n)) {
    if (x.state == __FTL_CK_UNKNOWN) parts ? __ftl_ck_each(a, base, object, parts) : __ftl_ck_touch(a, site);
    __ftl_ck_met(&x, base, site && *site == 'w');
    if (a < base) __ftl_ck_met(&x, a, site && *site == 'w');
    return x.state == __FTL_CK_UNKNOWN ? __FTL_CK_NO_END : x.start + x.size - a;
  }
  if (x.state == __FTL_CK_IN_NONE || x.state == __FTL_CK_IN_FREED || (x.state == __FTL_CK_IN_HEAP && base - x.start > x.size)) {
    // The pointer is one to no object, which programs make that count from 1. The access itself decides. So it does if it is
    // in another object than the pointer and that of the pointer is gone: then the pointer is rather one to before the other.
    unsigned left = a >> 47 ? 0 : *__FTL_CK_LEFT(a);
    if (left <= __FTL_CK_MOST && left >= n + (a & 7)) return left - (a & 7);
    struct __ftl_ck_object y = __ftl_ck_find(a);
    if (y.state != __FTL_CK_UNKNOWN && __ftl_ck_inside(&y, a, n)) return y.start + y.size - a;
  }
  if (__FTL_CK_IS_HEAP(base) && !object) {  // another thread may have changed it: nothing is reported that was only remembered
    x = __ftl_ck_find(base);
    if (__ftl_ck_inside(&x, a, n)) return x.start + x.size - a;
  }
  if (!parts) __ftl_ck_bad_access(a, n, site, site && *site == 'w', &x);
  __ftl_ck_each(a, base, object, parts);
  return 0;
}
// Can p be read? The first of these bytes is the prefix that __ftl_ck_step_over looks for.
static __thread int __ftl_ck_stepped;
static int __ftl_ck_readable(unsigned long p) {
  __ftl_ck_stepped = 0;
  __asm__ volatile(".byte 0x3e, 0x8b, 0x00" : "+a"(p) : : "memory");
  return !__ftl_ck_stepped;
}
// How many offsets from p, starting at 0, an access of n bytes can have. If n is 0: how many bytes the object has before p.
__attribute__((noinline)) unsigned long __ftl_ck_avail(unsigned long p, unsigned long n) {
  struct __ftl_ck_object x = __ftl_ck_find_again(p);
  if (x.state == __FTL_CK_UNKNOWN) {
    if (p < 4096 || !__ftl_ck_readable(p)) return 0;
    __ftl_ck_met(&x, p, 0);
    return __FTL_CK_NO_END;
  }
  if (x.state == __FTL_CK_IN_FREED || x.state == __FTL_CK_IN_NONE || p - x.start > x.size) return 0;
  unsigned long left = x.start + x.size - p;
  if (left < n) return 0;
  __ftl_ck_met(&x, p, 0);
  return n ? left - n + 1 : p - x.start;
}
// The functions of the C library that find out by themselves how much they access of what the program gave to them call these.
__attribute__((noinline)) void __ftl_ck_given(const void* p, unsigned long n, int write) {
  if (!((unsigned long)p >> 47)) {
    unsigned long left = *__FTL_CK_LEFT(p);
    if (left <= __FTL_CK_MOST && left > ((unsigned long)p & 7) && n <= left - ((unsigned long)p & 7)) return;
  }
  struct __ftl_ck_object x = __ftl_ck_find((unsigned long)p);
  if (n && !__ftl_ck_inside(&x, (unsigned long)p, n)) __ftl_ck_bad_access((unsigned long)p, n, __ftl_ck_at, write, &x);
}
// printf and scanf read the argument at p next: the call has to have passed it.
__attribute__((noinline)) void __ftl_ck_argument(const void* p) {
  if (!((unsigned long)p >> 47) && *__FTL_CK_LEFT(p) - 8U <= __FTL_CK_MOST - 8U) return;
  struct __ftl_ck_object x = __ftl_ck_find((unsigned long)p);
  if (__ftl_ck_inside(&x, (unsigned long)p, 8)) return;
  char text[1400], *o = __ftl_ck_begin(text, __ftl_ck_at);
  __ftl_ck_stop(text, __ftl_ck_text(o, "the format wants more arguments than the call passes"), 685);
}
unsigned long __ftl_ck_length(const char* s) {
  __ftl_ck_given(s, 1, 0);
  unsigned long n = strlen(s);
  __ftl_ck_given(s, n + 1, 0);
  return n;
}
unsigned long __ftl_ck_wide_length(const int* s) {
  __ftl_ck_given(s, 4, 0);
  unsigned long n = 0;
  while (s[n]) n++;
  __ftl_ck_given(s, (n + 1) * 4, 0);
  return n;
}
#define __FTL_LENGTH(s) (__FTL_CK ? __ftl_ck_length(s) : strlen(s))
// strcat, with the lengths of both strings.
void* __ftl_ck_append(void* d, unsigned long at, const void* s, unsigned long n) {
  memcpy((char*)d + at, s, n);
  return d;
}
// The kind of a heap object that new made.
void* __ftl_ck_made(void* p, unsigned kind) {
  if (p && __FTL_CK_IS_HEAP(p)) __FTL_CK_WORD(p, -2) = (__FTL_CK_WORD(p, -2) & ~0xffu) | kind;
  return p;
}
// The program calls through a pointer to nothing, or to no function that takes this. Others may still be somewhere in memory.
__attribute__((noinline, cold)) void __ftl_ck_bad_call(unsigned long f, int only_null) {
  if (f && only_null) return;
  char text[1400], *o = __ftl_ck_begin(text, __ftl_ck_at);
  __ftl_ck_stop(text, __ftl_ck_text(o, f ? "call through a pointer to something that is no function with these parameters" : "call through a null pointer"), f ? 843 : 476);
}
// An element that a container does not have, also where it has room for more. For a string, the last one is the zero.
__attribute__((noinline, cold)) void __ftl_ck_bad_index(long i, long n) {
  char text[1400], *o = __ftl_ck_begin(text, __ftl_ck_at);
  if (!n) __ftl_ck_stop(text, __ftl_ck_text(o, "access to an element of something that is empty"), 129);
  o = __ftl_ck_number(__ftl_ck_text(o, i < 0 ? "index -" : "index "), i < 0 ? -(unsigned long)i : i);
  __ftl_ck_stop(text, __ftl_ck_number(__ftl_ck_text(o, " is out of range: the last one is "), n - 1), 129);
}
__attribute__((noinline, noreturn, cold)) static void __ftl_ck_bad_free(unsigned long a, unsigned kind, const char* site) {
  struct __ftl_ck_object x = __ftl_ck_find(a);
  char text[1400], *o = __ftl_ck_begin(text, site);
  static const char* const frees[] = {"free", "free", "delete", "delete[]"};
  static const char* const makes[] = {"malloc", "malloc", "new", "new[]"};
  o = __ftl_ck_text(o, frees[kind & 3]);
  if (x.state == __FTL_CK_IN_FREED && a == x.start) __ftl_ck_stop(text, __ftl_ck_freed_at(__ftl_ck_text(o, " of a heap object that was already freed"), &x), 415);
  if (x.state == __FTL_CK_IN_HEAP && a == x.start) {
    o = __ftl_ck_text(__ftl_ck_text(o, " of an object made with "), makes[x.kind & 3]);
    __ftl_ck_stop(text, o, 762);
  }
  if (x.state == __FTL_CK_IN_HEAP || x.state == __FTL_CK_IN_FREED) {
    o = __ftl_ck_bytes(__ftl_ck_text(o, " of a pointer "), a - x.start);
    o = __ftl_ck_object_name(__ftl_ck_text(o, " into "), &x);
    __ftl_ck_stop(text, o, 761);
  }
  o = __ftl_ck_text(o, x.state == __FTL_CK_IN_STACK ? " of a stack object" : x.state == __FTL_CK_IN_GLOBAL ? " of a global object"
                       : " of a pointer that is not from the heap");
  __ftl_ck_stop(text, o, 590);
}
// Is p the start of a live object of this kind? Then nobody may use it any more. What is in it stays until __ftl_ck_recycle.
// This always stays a call, because that is how the compiler sees that what it knew about objects may have changed: see find_frees.
__attribute__((noinline)) char* __ftl_ck_retire(char* p, unsigned kind, const char* site) {
  unsigned long a = (unsigned long)p;
  long c = (long)(a >> 36 & 63);
  if (!__FTL_CK_IS_HEAP(a) || (a & 15) || a - __FTL_CK_REGION(c) < __ftl_ck_first(c)) __ftl_ck_bad_free(a, kind, site);
  unsigned long sz = __ftl_ck_sizes[c], k = __ftl_ck_slot(c, a);
  char* q = (char*)(__FTL_CK_REGION(c) + k * sz) + __ftl_ck_lead(c, k);
  // Only the slots below top have memory, and of a large one maybe only the first part.
  if (q > __ftl_ck_regions[c].top || (p != q && (__FTL_CK_WORD(q, -1) != __FTL_CK_MOVED || q + __FTL_CK_WORD(q, -2) != p)))
    __ftl_ck_bad_free(a, kind, site);
  unsigned long header = *(unsigned long*)(a - 8);
  if (!kind) kind = header & 0xff;
  if ((unsigned)(header >> 32) - __FTL_CK_LIVE > __FTL_CK_LARGE || (header & 0xff) != kind) __ftl_ck_bad_free(a, kind, site);
  __ftl_ck_changes++;
  if (p != q) {
    __FTL_CK_WORD(p, -1) = __FTL_CK_FREED;
    p = q;
  }
  *(unsigned long*)(p - 8) = (unsigned long)__FTL_CK_FREED << 32 | __ftl_ck_where(site) | kind;
  __ftl_ck_uncover(p, (char*)a, c, header);
  return p;
}
void __ftl_ck_recycle(char* p) {
  long c = (long)((unsigned long)p >> 36 & 63);
  unsigned long sz = __ftl_ck_sizes[c];
  struct __ftl_ck_bin* b = &__ftl_ck_bins[c];
  if (c >= __FTL_CK_TABLED) {
    long n = (long)__ftl_ck_entry(c, p)[1];
    if (__ftl_ck_cached + n > __FTL_CK_CACHE) {
      __builtin_syscall(__FTL_NR_madvise, (long)(((unsigned long)(p - 16) & ~4095UL) + 4096), n - 4096, 4);
      __FTL_CK_WORD(p, -2) |= __FTL_CK_PURGED;
    } else {
      __ftl_ck_cached += n;
    }
  }
  if (b->queued) *(char**)b->tail = p;
  else b->head = p;
  b->tail = p;
  b->queued += (long)sz;
  if (__builtin_ftl_threads_used() && __ftl_threaded && (__ftl_ck_marks[c].since += (long)sz) >= __FTL_CK_GIVE) __ftl_ck_share(c);
}
__attribute__((noinline)) void __ftl_ck_release(char* p, unsigned kind, const char* site) { __ftl_ck_recycle(__ftl_ck_retire(p, kind, site)); }
// The C++ library frees some of what it makes with new this way, which is its own business.
void __ftl_ck_free(void* p) {
  if (p) __ftl_ck_release((char*)p, 0, __ftl_ck_at);
}
void __ftl_ck_free_at(void* p, const char* site) {
  if (p) __ftl_ck_release((char*)p, __FTL_CK_MALLOC, site);
}
void __ftl_ck_delete(void* p, unsigned kind, const char* site) {
  if (p) __ftl_ck_release((char*)p, kind, site);
}
// This thread ends.
void __ftl_ck_give_all(void) {
  for (long c = 0; c < __FTL_CK_CLASSES; c++) {
    struct __ftl_ck_bin* b = &__ftl_ck_bins[c];
    if (b->queued) __ftl_ck_give(c, b->head, b->tail, b->queued);
    b->queued = 0;
    if (b->next == b->end) continue;
    char** rest = (char**)b->next;
    rest[-1] = b->end;
    __FTL_CK_LOCK();
    rest[0] = __ftl_ck_regions[c].rests;
    __ftl_ck_regions[c].rests = b->next;
    __FTL_CK_UNLOCK();
    b->next = b->end = 0;
  }
}
unsigned long __ftl_ck_usable(void* p) {
  if (!p) return 0;
  struct __ftl_ck_object x = __ftl_ck_find((unsigned long)p);
  return x.state == __FTL_CK_IN_HEAP && x.start == (unsigned long)p ? x.size : 0;
}
void* __ftl_ck_realloc_at(void* p, unsigned long n, const char* site) {
  if (!p) return __ftl_ck_malloc(n);
  if (!n) {
    __ftl_ck_release((char*)p, __FTL_CK_MALLOC, site);
    return 0;
  }
  struct __ftl_ck_object x = __ftl_ck_find((unsigned long)p);
  if (x.state != __FTL_CK_IN_HEAP || x.start != (unsigned long)p || x.kind != __FTL_CK_MALLOC) __ftl_ck_bad_free((unsigned long)p, 0, site);
  if (n > __FTL_CK_MAX) {
    errno = 12;
    return 0;
  }
  long c = (long)((unsigned long)p >> 36 & 63);
  unsigned long sz = __ftl_ck_sizes[c];
  unsigned long room = sz - (c < __FTL_CK_COVERED ? 8 : c < __FTL_CK_TABLED ? 24 : 4112);
  if (x.slot == (char*)p && n <= room && (n >= sz / 4 || sz <= 128)) {
    __ftl_ck_changes++;
    __ftl_ck_uncover(x.slot, (char*)p, c, *(unsigned long*)((char*)p - 8));
    if (c >= __FTL_CK_TABLED) {
      unsigned long* e = __ftl_ck_entry(c, x.slot);
      if (!__ftl_ck_extend(e, x.slot, n)) {
        errno = 12;
        return 0;
      }
      e[0] = n;
    }
    __ftl_ck_mark((char*)p, n, __FTL_CK_MALLOC);
    if (c < __FTL_CK_COVERED) __ftl_ck_fill((char*)p, n);
    return p;
  }
  char* q = __ftl_ck_take(n, __FTL_CK_MALLOC);
  if (!q) {
    errno = 12;
    return 0;
  }
  memcpy(q, p, x.size < n ? x.size : n);
  __ftl_ck_release((char*)p, __FTL_CK_MALLOC, site);
  return q;
}
void* __ftl_ck_realloc(void* p, unsigned long n) { return __ftl_ck_realloc_at(p, n, 0); }

long __ftl_sig_tramp(long which);
// A look at a table faults for a pointer that no program can have. Such an instruction carries a prefix, the one for GS or one
// that means nothing (0x3e). It goes on here as if the table had a 0, so that the slow path decides.
int __ftl_ck_step_over(unsigned long* r) {
  static const unsigned char order[16] = {13, 14, 12, 11, 15, 10, 9, 8, 0, 1, 2, 3, 4, 5, 6, 7};
  const unsigned char* pc = (const unsigned char*)r[16];
  if (*pc != 0x3e && *pc != 0x65) return 0;
  int word = *++pc == 0x66;
  pc += word;
  unsigned rex = (*pc & 0xf0) == 0x40 ? *pc++ : 0u;
  unsigned op = *pc++;
  if (op == 0x0f) op = *pc++;
  unsigned m = *pc++;
  if ((op != 0x8b && op != 0xb7 && op != 0xbf && !(word && op == 0x83)) || m >> 6 == 3) return 0;
  if ((m & 7) == 4 && (*pc++ & 7) == 5 && m >> 6 == 0) pc += 4;
  if ((m & 0xc7) == 5) pc += 4;
  pc += m >> 6 == 1 ? 1 : m >> 6 == 2 ? 4 : 0;
  if (!word) {
    // No object ends at 0. For an address in the upper half, where no program has memory, the difference to that would look
    // like room, so the end is as far down as possible. Bit 55 tells: the address was shifted right by 8 for the table.
    unsigned long* to = r + order[(m >> 3 & 7) | (rex & 4) << 1];
    *to = rex & 8 && op == 0x8b ? *to >> 55 << 63 : 0;
  } else {
    pc++, r[17] = (r[17] & ~0x8d5UL) | 0x44;
  }
  r[16] = (unsigned long)pc;
  return __ftl_ck_stepped = 1;
}
// Is this a fault that only the checks have? Then the program goes on: a look at a table for a pointer that points nowhere, or
// a function that enters its locals in it, on a stack that the program made.
int __ftl_ck_goes_on(void* info, void* context) {
  unsigned long *r = (unsigned long*)((char*)context + 40), a = ((unsigned long*)info)[2];
  if (((int*)info)[2] <= 0 || a == r[16]) return 0;  // there is no code to look at
  if (__ftl_ck_step_over(r)) return 1;
  return r[20] == 14 && r[19] & 2 && a - __FTL_CK_LEFTS < 1UL << 45 && __ftl_ck_open((char*)(a & ~65535UL), 65536);
}
void __ftl_ck_fault(int sig, void* info, void* context) {
  if (__ftl_ck_goes_on(info, context)) return;
  if (((int*)info)[2] <= 0) {
    // Nothing is wrong: a program sent the signal, with raise or kill. It ends this one when the handler returns.
    unsigned long normal[4] = {0, 0x04000000UL, (unsigned long)__ftl_sig_tramp(1), 0};
    __builtin_syscall(__FTL_NR_rt_sigaction, sig, (long)normal, 0L, 8L);
    __builtin_syscall(__FTL_NR_tgkill, __builtin_syscall(__FTL_NR_getpid), __builtin_syscall(__FTL_NR_gettid), sig);
    return;
  }
  unsigned long* r = (unsigned long*)((char*)context + 40);
  unsigned long a = ((unsigned long*)info)[2], sp = r[15];
  const char* site = __ftl_ck_touches;
  char text[1400], *o = __ftl_ck_begin(text, site);
  if (r[20] == 13) {
    // An address that no memory can have: the processor does not say which.
    int write = site && *site == 'w';
    o = __ftl_ck_text(o, write ? "write to " : site ? "read from " : "use of ");
    o = __ftl_ck_text(o, "an address that cannot exist");
    if (site) o = __ftl_ck_address(__ftl_ck_text(o, ", "), __ftl_ck_touched);
    __ftl_ck_stop(text, o, write ? 787 : 125);
  }
  if (a == r[16]) {
    o = __ftl_ck_begin(text, __ftl_ck_at);
    if (a < 4096) __ftl_ck_stop(text, __ftl_ck_text(o, "call through a null pointer"), 476);
    __ftl_ck_stop(text, __ftl_ck_address(__ftl_ck_text(o, "call of something that is no function, at "), a), 822);
  }
  if (a + 65536 > sp && a < sp + 65536) __ftl_ck_stop(text, __ftl_ck_text(o, "stack overflow"), 674);
  o = __ftl_ck_text(o, r[19] & 2 ? "write to " : "read from ");
  o = a < 4096 ? __ftl_ck_text(o, "a null pointer") : __ftl_ck_address(__ftl_ck_text(o, "address "), a);
  __ftl_ck_stop(text, o, a < 4096 ? 476 : r[19] & 2 ? 787 : 125);
}
// The code generator writes these three. The first two keep every register: they are called with the arguments of
// __ftl_ck_slow and __ftl_ck_avail on the stack. The third gives the address of a signal handler that calls __ftl_ck_fault.
static inline unsigned long __ftl_ck_any(void) { return (unsigned long)__builtin_syscall(__FTL_NR_getpid); }
__attribute__((noinline)) void __ftl_ck_slow_call(void) {
  __ftl_ck_slow(__ftl_ck_any(), __ftl_ck_any(), __ftl_ck_any(), (const char*)__ftl_ck_any());
}
__attribute__((noinline)) long __ftl_ck_avail_call(void) { return (long)__ftl_ck_avail(__ftl_ck_any(), __ftl_ck_any()); }
__attribute__((noinline)) long __ftl_ck_tramp(long which) {
  if (which == 99) __ftl_ck_fault((int)__ftl_ck_any(), (void*)__ftl_ck_any(), (void*)__ftl_ck_any());
  return __builtin_syscall(__FTL_NR_getpid);
}
// A local that is large, or that alloca made.
void* __ftl_ck_stack_object(unsigned long n, unsigned long align) {
  struct __ftl_ck_locals* l = __ftl_ck_locals;
  if (!l) {
    long at = __builtin_syscall(__FTL_NR_mmap, 0, sizeof *l + __FTL_CK_LOCALS_SIZE, 0, 0x4022, -1, 0);
    if (at < 0 && at > -4096) __ftl_out_of_memory();
    __ftl_ck_locals = l = (struct __ftl_ck_locals*)at;
    if (!__ftl_ck_open((char*)l, sizeof *l)) __ftl_out_of_memory();
    l->open = (char*)(l + 1);
  }
  long k = l->count;
  char* from = k ? (char*)(l->at[k - 1].start + l->at[k - 1].size) : (char*)(l + 1);
  if (n > __FTL_CK_SMALL && align < 256) align = 256;  // see __ftl_ck_lead
  char* p = (char*)(((unsigned long)from + 9 + align - 1) & ~(align - 1));
  char text[100];
  if (k == __FTL_CK_LOCALS - 1 || n > __FTL_CK_LOCALS_SIZE || (unsigned long)(p - (char*)(l + 1)) + n + 1 > __FTL_CK_LOCALS_SIZE)
    __ftl_ck_stop(text, __ftl_ck_text(__ftl_ck_begin(text, 0), "stack overflow"), 674);
  if (p + n >= l->open) {
    long have = l->open - (char*)(l + 1), more = have < 65536 ? 65536 : have;
    while (l->open + more <= p + n) more *= 2;
    if (have + more > __FTL_CK_LOCALS_SIZE) more = __FTL_CK_LOCALS_SIZE - have;
    if (!__ftl_ck_open(l->open, more)) __ftl_out_of_memory();
    l->open += more;
  }
  struct __ftl_ck_object x = {(unsigned long)p, n, __FTL_CK_IN_STACK, 0, 0};
  l->at[k].start = (unsigned long)p, l->at[k].size = n;
  l->count = k + 1;
  *((unsigned long*)p - 1) = 0;
  if (n && n <= 65536) __ftl_ck_met(&x, x.start, 0);
  return p;
}
static inline void __ftl_ck_stack_shrink(struct __ftl_ck_locals* l, long to) {
  long k = l->count;
  while (k > to) {
    k--;
    __ftl_ck_uncover_local(l->at[k].start, l->at[k].size);
  }
  l->count = k;
}
// p is the first one that a function made, which returns.
void __ftl_ck_stack_release(void* p) {
  struct __ftl_ck_locals* l = __ftl_ck_locals;
  long k = l->count;
  while (k && l->at[k - 1].start >= (unsigned long)p) k--;
  __ftl_ck_stack_shrink(l, k);
}
void __ftl_ck_thread_exit(void) {
  char *a = (char*)((unsigned long)__FTL_CK_LEFT(__ftl_ck_stack_low) & ~4095UL);
  char *b = (char*)(((unsigned long)__FTL_CK_LEFT(__ftl_ck_stack_top) + 4095) & ~4095UL);
  __builtin_syscall(__FTL_NR_madvise, (long)a, b - a, 4);
  for (int k = 0; k < 3; k++)
    if (__ftl_ck_open_stack[k][0])
      __builtin_syscall(__FTL_NR_madvise, (long)__ftl_ck_open_stack[k][0], __ftl_ck_open_stack[k][1] - __ftl_ck_open_stack[k][0], 4);
  if (__ftl_ck_locals) __builtin_syscall(__FTL_NR_munmap, (long)__ftl_ck_locals, sizeof *__ftl_ck_locals + __FTL_CK_LOCALS_SIZE);
}
long __ftl_ck_stack_mark(void) { return __ftl_ck_locals ? __ftl_ck_locals->count : 0; }
void __ftl_ck_stack_release_to(long k) {
  if (__ftl_ck_locals && __ftl_ck_locals->count > k) __ftl_ck_stack_shrink(__ftl_ck_locals, k);
}
// longjmp leaves the functions between these two places of the stack.
void __ftl_ck_leave_frames(unsigned long from, unsigned long to) {
  if (to > __ftl_ck_stack_top || to < __ftl_ck_stack_low) return;
  // A signal handler can have a stack of its own. Then it is not known where on this one the program was.
  if (from > to || from < __ftl_ck_stack_low) from = __ftl_ck_stack_low;
  __ftl_ck_forget(__FTL_CK_LEFT(from + 7), __FTL_CK_LEFT(to));
}
char __ftl_ck_signal_stack[16384];
// The table for the memory from low to top, where functions are going to have their locals.
void __ftl_ck_stack_open(unsigned long low, unsigned long top) {
  char *a = (char*)((unsigned long)__FTL_CK_LEFT(low) & ~4095UL), *b = (char*)(((unsigned long)__FTL_CK_LEFT(top) + 4095) & ~4095UL);
  if (!__ftl_ck_open(a, b - a)) __ftl_out_of_memory();
}
// The stack of this thread
void __ftl_ck_stack_ready(unsigned long low, unsigned long top) {
  __ftl_ck_stack_top = top, __ftl_ck_stack_low = low;
  __ftl_ck_stack_open(low, top);
}
void __ftl_ck_init(void) {
  // The count of the arguments is below them, and the variables of the environment above.
  unsigned long* v = __ftl_envp - 2;
  for (unsigned long k = 0; *v != k; k++) v--;
  __builtin_syscall(__FTL_NR_mmap, __FTL_CK_ENDS, 1L << 42, 1, 0x104022, -1, 0);
  __builtin_syscall(__FTL_NR_mmap, __FTL_CK_LEFTS, 1L << 45, 1, 0x104022, -1, 0);
  __ftl_ck_stack_ready((unsigned long)v - (8UL << 20), (unsigned long)v);
  __builtin_syscall(158, 0x1001, __FTL_CK_LEFTS);  // GS is for this alone
  struct { void* at; long flags; unsigned long size; } st = {__ftl_ck_signal_stack, 0, sizeof __ftl_ck_signal_stack};
  __builtin_syscall(__FTL_NR_sigaltstack, (long)&st, 0);
  unsigned long act[4] = {(unsigned long)__ftl_ck_tramp(1), 0x4c000004UL, (unsigned long)__ftl_sig_tramp(1), 0};
  __builtin_syscall(__FTL_NR_rt_sigaction, 11, (long)act, 0, 8);
  __builtin_syscall(__FTL_NR_rt_sigaction, 7, (long)act, 0, 8);
}
