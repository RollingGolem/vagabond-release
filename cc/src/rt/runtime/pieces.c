// MIT License, see LICENSE
// Copyright (c) 2026 Rysana, Inc.

// A program that is compiled in pieces (front/sema_separate.cpp). An object with virtual functions has the address of such a
// record of its class where it otherwise has the class's number.
struct __ftl_class_way { const void* to; long by; unsigned from, how; };
struct __ftl_class_record {
  const void* id;                           // the class's type_info
  unsigned long size;
  long top;                                 // from the start of the object to the number, or -1: an int after the number says it
  const struct __ftl_class_way* ways;       // to the parts of the object. One without `to` ends them
  void (*release)(void*, unsigned long);    // the class's own operator delete
  void (*destroy)(void*);                   // the same, and it destroys the object
};
char* __ftl_class_top(const struct __ftl_class_record* r, char* at) {
  return at - (r->top >= 0 ? r->top : *(int*)(at + 4));
}
// dynamic_cast: `from` counts the classes that have their number at `at`, beginning with the one that all others contain
char* __ftl_class_cast(const struct __ftl_class_record* r, char* at, const void* to, int from) {
  for (const struct __ftl_class_way* w = r->ways; w->to; ++w)
    if (w->to == to && (w->from >> from & 1)) {
      if (!w->how) return at + w->by;
      char* top = __ftl_class_top(r, at);
      return (w->how == 1 ? top : *(char**)(top + (w->how - 2))) + w->by;
    }
  return 0;
}

// What is thrown has such a record of its type
struct __ftl_exc_way { const void* to; long how; };
struct __ftl_exc_record {
  const void* id;                           // the type_info
  const char* name;                         // for the message, if nobody catches it
  void (*destroy)(void*);
  long header;                              // how many bytes are before the object
  long what;                                // where the std::exception is in it, or -1
  struct __ftl_exc_way ways[];              // to the types whose handlers catch it. One without `to` ends them
};
// 0: not caught. Otherwise where the object is that the handler gets, plus 1. Less than 0: see `code` in Parser::finish_exceptions
long __ftl_exc_way(const struct __ftl_exc_record* r, const void* to) {
  for (const struct __ftl_exc_way* w = r->ways; w->to; ++w)
    if (w->to == to) return w->how;
  return 0;
}

// The ends of the thread's own objects, the last one first. The main thread's come before those of the static objects
struct __ftl_tls_end { void (*f)(void); struct __ftl_tls_end* next; };
static __thread struct __ftl_tls_end* __ftl_tls_ends;
void __ftl_tls_run_ends(void) {
  for (struct __ftl_tls_end* e; (e = __ftl_tls_ends);) {
    __ftl_tls_ends = e->next;
    e->f();
    free(e);
  }
}
static void __ftl_tls_exit(void) {
  __ftl_tls_run_ends();
  __ftl_run_atexit();
}
void __ftl_tls_at_end(void (*f)(void)) {
  struct __ftl_tls_end* e = (struct __ftl_tls_end*)malloc(sizeof *e);
  if (!e) abort();
  e->f = f, e->next = __ftl_tls_ends;
  __ftl_tls_ends = e;
  __ftl_atexit_hook = __ftl_tls_exit;
}
