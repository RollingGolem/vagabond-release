# Where this source comes from

This is a changed version of FTLC. FTLC is a trademark of Rysana, Inc., so what is built from here is called vagabond.

| In | What | From | License |
|---|---|---|---|
| `.` | FTLC 0.5.9, without its `.github`, its plugins and its TypeScript compiler | [rysana-os/ftlc](https://github.com/rysana-os/ftlc) `299d604` | MIT with a runtime exception: compiled programs are yours. A few math routines: Apache 2.0 with LLVM exceptions |
| `plugins/hunt/source.hpp` | The part of ftlc-format that reads C and C++. Changed: `#if 0` is a comment, and brackets that only pair in one branch of an `#if` can be looked at | [chadbrewbaker/ftlc-format](https://github.com/chadbrewbaker/ftlc-format) `02cf8f9` | MIT |

## What is changed in FTLC

- `plugins/ftlc_plugins.inc`: `scan`, `hunt` and `change`, which are built in.
- `src/product.h`: the name and version.
- `asm volatile("" : "+r"(x))` hides `x` from the optimizer, as in gcc (`asm_stmt`). FTLC looks through it.
- `std::endl` writes at once, to a file as well. FTLC waits there, and the lines before a crash or an `_exit` are lost.
- `for (x : list)`: an object that the iterator's `++`, `!=` or `*` returns is gone at the end of each turn (`range_for_over`).
  FTLC destroys it once after the loop: too seldom, and a loop without a turn destroys what was never made.
- Old C: with `-std=gnu89` or `-fpermissive`, no type means `int`, and a function need not be declared before it is called
  (`old_c`, `declares_int`, `implicit_function`), and to use a pointer for one of another type is no error. A function with the
  types of its parameters behind it can give back a pointer to a function: `int (*pick(k))() int k; {` (`knr_definition`).
- Two C files that declare a function or a variable differently: the code in each goes by its own declaration, as if it were
  compiled alone (`declare_func_impl`, `as_declared`, `c_var_view`). FTLC uses the first declaration for all of them, with
  errors, wrong results or a crash.
- A char, short or bool that a function in assembly returns, or passes to one in C, has anything in the upper bits of its register.
  They are cleared here (`in_assembly`, `called_by_assembly` in `ir/lower.cpp`). FTLC believes them.
- `std::memory_order::memory_order_relaxed` and the like, which is how C++ before C++20 can name them, and `<fpu_control.h>`.
- `malloc` puts blocks of more than 1 KB at a multiple of 32, and large ones at another distance from the start of a page each
  (`rt/runtime/malloc.c`). In FTLC they are all a multiple of 2 MB apart, where loops over several arrays take up to 4 times as
  long.
- C++ that cppcheck and z3 use. FTLC refuses all of it but the second, where it takes the wrong constructor:
  - files of one program may give a name to different things,
  - the implicit copy constructor wins over one that takes a base of the class,
  - an object that converts to a pointer can be compared with a pointer to a derived class,
  - a template called `abs` does not hide the one of `<stdlib.h>`,
  - an argument of a member template can be of a class template that nothing has used before, and convert,
  - a member of a class template can be specialized in one file and only declared in the others,
  - `using namespace` in a header counts for the files that read this header, also in a template that several files use
    (`using_visible`, FTLC's issue 1566).
- C++ that Stockfish uses: a class that converts to an enum and to other things can be compared with the enum, and
  `for (const Enum e : list)` can go over such classes (`conv` in `sema_exprs.cpp`, `range_for_body`). FTLC refuses both.
- `new` of a class with an alignment of more than 16 throws when there is no memory (`new_aligned`). FTLC writes to a null pointer.
- C++ that googletest, Catch2, spdlog and re2 use. FTLC refuses it, or takes another function than gcc:
  - a program may add to `namespace std`, and what is declared there finds the names of the library (`inside_std_`),
  - a class of the program that is called like one of the library, `unique_ptr`, inside templates of the library (`enter_class_scope`),
  - a pointer to a member function is not called like a function (`finish_call`),
  - which template an argument may be for a parameter that is a template: gcc's rules (`tt_kinds_fit`). `std::function` is one, too
    (`wrapper_template`),
  - a friend that is a template and has its body in the class: which declaration outside is the same (`friend_defines`),
  - headers bring along what gcc's bring along, `<algorithm>` for example `std::pair` (the `@section` lines in `rt/prelude`).
- Two C files may use a struct without a tag under different names (`other_struct`), and one name for an enum constant and for a
  static variable (`declare_checked`).
- A pointer that is compared with an integer is a warning in C, as with gcc (`-Wpointer-integer-compare`).
- Headers of the kernel and those of glibc that FTLC knows nothing about, as `<linux/netlink.h>`, `<elf.h>` or `<net/if.h>`, are read from
  `/usr/include` (`system_file_header`). One that is not there either is an error; for FTLC it is empty. `<sys/queue.h>` and 350 constants
  more are built in (`front/c_headers.h`).
- 78 more functions of glibc (`rt/prelude/posix_more.hpp`). A program finds a function of the library also when it declares it by
  itself in place of including the header, as the checks of configure scripts and CMake do (`open_declared_parts`).
- The handlers of `pthread_atfork` run for `fork`, no longer for `vfork` and `clone`.
- The `what()` of an exception that nothing catches can call functions that throw. FTLC's programs crash there.
- What `std::cout` writes because `std::cin` reads is there after `_exit`, `_Exit` and `quick_exit`, as after `abort`. FTLC loses it.
- A function keeps its stack frame until the last access to a variable in it. FTLC gives it back before a read through a pointer
  that another function returned, or between two accesses, and a signal can then overwrite the variable
  (`src/backend/kept_locals.cpp`).
- The compile cache also keeps functions with constants of their own and with stack protection.
- `-fprofile-use` reads the profile of a program with many `if` and `else`, too (`parse` in `ir/profile.cpp`, issue 1568).
- `-fchecked`: finds bugs, and names them with their CWE number.
  - While compiling: `src/check/` follows values through the whole program, or through one file with `-c` (`exec.h` says how),
    and looks at the shape of the code. `-Wchecked` are bugs, `-Wchecked-style` is what need not go wrong but often does.
    Copies of the compiler do that on all cores while it generates the code (`roots.cpp`).
  - What the functions of libraries do is written down by hand: those of C and POSIX in `library.cpp` and `streams.cpp`, those
    of Windows in `windows.cpp`. About others that have no body in the program nothing is known, and nothing is reported.
  - With `-fincremental` it sees each file by itself, as with `-c`. `check/separate.cpp` tells it what a file does not hold then:
    which function a pointer to one is, and what the numbers of classes stand for. For the library's functions the parser reads
    their bodies, only for the finder (`Parser::read_library_bodies`).
  - `-fsyntax-only -fwhole-program` checks several files as one program. Without the second flag each is checked by itself.
  - `-Werror` alone makes bugs errors, not suggestions (`WAdvice`). With `-w` nobody looks for bugs that nobody hears of.
  - When the program runs, it stops at a wrong access to memory, at overflow, division by zero, and wrong shifts and array indexes.
    - Loads and stores through pointers have a check, unless it is proven or an earlier one covers it (`ir/lower.cpp`,
      `ir/lower_ck.h`, `ir/check_local.cpp`, `arch/x64/codegen_ck.h`). A table says for each 8 bytes of memory how many bytes of
      an object are left there, so that a check is one load and a comparison, wherever in the object the pointer is. Heap objects,
      and locals and globals whose address the compiler loses track of, are entered in it (`ir/check_objects.cpp`,
      `rt/runtime/check.c`, `os/linux/elf.cpp`, `driver/pieces.cpp`). It starts where the register GS points to. An access in
      front of its pointer, as in a loop that goes backwards, is right if its object goes on up to the pointer. What the table
      can't decide is looked up by the address alone.
    - What is proven for the whole program has no check (`ir/check_ranges.cpp`): the range of each parameter, result and global
      variable over all calls and writes, and how much of a living object is around each pointer that is passed. What is proven stays
      as a note (`is_given`), and with `FTLC_VERIFY_KNOWN=1` the program tests every note. Nothing is assumed about the fields of heap
      objects, for a cast can write them.
    - The heap has a region of addresses for each size of objects (`rt/runtime/check.c`). They begin at different distances from the
      start of a page, or the first objects of all sizes would want the same lines of the caches. Freed memory of a size is used
      again when 64 KB of it have come together. A small object is entered in the table without leaving the code that asked for it
      (`check_stub_heap` in `arch/x64/codegen.cpp`).
    - A report of freed memory says where it was freed. What the C++ library gives back while it still copies from it is freed in two
      steps (`__ftl_free_later`).
    - A bug in what the program gave to the library is reported where the program called it (`ir/check_places.cpp`): when the library's
      code becomes a part of the program, its checks get that place, and where a call stays, it is passed along in `__ftl_ck_at`.
    - An element that a container does not have stops the program, also where the container has room for more. That is what
      `-fhardened` of FTLC looks at, and `deque`, `list`, `bitset`, `stack`, `queue`, `pop_back`, `erase` and `remove_prefix` besides
      (`__ftl_hard` in `rt/prelude`, `Parser::hard_index`). With FTLC's, `pop_back` of a vector of strings ends every program (issue 1567).
    - A call through a null pointer, or through one to something that is no function with these parameters, stops the program.
    - Pointers to structs and to pointers are taken to be aligned as their type says. For others the check does not rely on it.
    - Several accesses through one pointer look at the object once: the first check gives what is left of it as a number, and the
      others compare with that (`Settler::share_words` in `ir/check_local.cpp`). In a loop where only the pointer changes, the
      number that the table has to have is worked out in front of it (`Settler::settle_need`).
    - A call puts what it passes for `...` into an array of its own, or passes the end of an empty one (`Parser::pack_varargs`). So
      `va_arg`, `printf` and `scanf` notice when there is no argument left, and so does the finder (`Exec::not_passed`).
    - Overflow and index tests go where the possible range of a number answers them (`ir/check_ranges.cpp`). An array at the end of
      a struct that a pointer leads to ends where the object ends, as gcc and clang see it: old C makes objects larger for that
      (`Parser::ub_index`). To name a class without using its value, as in `p->constant`, is no access (`unused` in `ir/lower.cpp`).
    - Loops decide their checks once, before they start, if that pays, and have a second copy for the case that this fails
      (`ir/check_loops.cpp`).
    - Passes that move, merge or repeat code know checks (`ir/checks.h`). A load or a division stays behind the check that it relies
      on, and behind the test of its index (`ir/licm.cpp`, `runs_first` in `ir/cfg.cpp`).
- `-fhunt`: the program looks for inputs that break it. The compiler counts which blocks run and lists the words in the program
  (`ir/hunt.cpp`). At its first look at its input the program forks itself for each input, on all cores, and nothing that a copy does
  reaches anybody else (`rt/runtime/hunt.c`). `vagabond hunt` (`plugins/hunt`) builds that, and with `--repair` tries small changes for each bug.
  With `--instead=FILE=OTHER` the compiler reads `OTHER` where the program names `FILE`.
- `-fincremental`: a program is compiled file by file, and the machine code of each file is kept, in the cache or with `-c` in
  the object, so that a build after an edit takes milliseconds (`src/driver/incremental.cpp`, `src/driver/pieces.cpp`).
  `support/separate.h` says which kind of piece is being compiled. Everything in `src` that asks `separate` is part of this.
  For C++, `src/front/sema_separate.cpp` has the names by which the files find each other's functions, and
  `src/front/sema_records.cpp` what takes the place of the numbers that FTLC gives to classes when it sees the whole program.
  A function that other files can reach takes no char or short for granted: through an `int (*p)()` they pass an int (`any_caller`).
- `--change` and `vagabond change` (`plugins/change`): `-fchecked` only shows the bugs that a function has a part in which differs from
  the last commit. The parser tells it where each function is (`Change::function`), and `diag_bug_lines` asks it.
- `vagabond scan` (`plugins/scan`) compiles each source file and then each program with `--scan-child`: a header that is not there is
  empty, and its name goes to the standard error (`missing_headers_ok`), as do the names of what a file defines and what it needs.
- `va_list` is a type of its own and no `char*`, so an overload for text does not take it.
- What hardly ever runs counts a sixteenth when registers are given out (`RegAllocConfig::length`), and `-fprofile-use` takes a
  profile that has many blocks for each counter (`parse` in `ir/profile.cpp`). FTLC takes that for a broken file.
- `x ? 32 - __builtin_clz(x) : 0` and the like are two instructions, without a condition (`simplify.cpp`). Loops that count the bits of a number,
  its zeros or its width become `popcnt`, `tzcnt` or `lzcnt` in more of the ways to write them, and without a second look at 0 (`bitloop.cpp`).
- Loops that look for a byte or count some read 32 bytes at a time: string length, skip to a character, is it all ASCII, count the
  lines, where was the last `/` (`bytescan.cpp`).
- A small loop that reads a number from its bytes, or writes it as bytes, becomes one load or store inside another loop, too
  (`unroll.cpp`, `pipeline.cpp`).
- A chain of `if`s about one character becomes a small table, as a `switch` did already: hex digits, base64, `isalpha(c) ? .. : isdigit(c) ? ..`.
  Also when every arm adds what it finds to a number from before (`value_tables.cpp`). `if (c) return x; return y;` is as good as
  `return c ? x : y;` (`ifconvert.cpp`).
- Searches in arrays read whole vectors, for elements of 8 to 64 bits: with an index of any kind or a pointer, from the end, with more
  than one condition, and in two arrays at once. Where the condition is not possible in a vector (a field of a struct, a float), the
  loop looks at four elements in each round (`SearchVectorizer` in `vectorize.cpp`). `std::find`, `find_if`, `any_of` and `all_of` are
  plain loops for this.
- Loops over bytes with a choice work on whole vectors: the smallest one, lower case, a value that has to stay in a range
  (`vectorize_lanes.cpp`). `t = (t + 1) % 60` does not divide (`simplify.cpp`).
- However a loop counts, the vectorizers know it: with pointers up to an end, `while (n--)`, from the last element to the first, with an
  index without a sign, in steps of 2, 4 or 8. It is first written with one counter from 0 up (`counters.h`, `one_counter.h`).
- Small expressions take fewer operations, whatever way they are written in (`combine.cpp`, late in `pipeline.cpp`). `x - x % 8` is one
  mask, several masks and shifts of one value are one shift and one mask, `n + (16 - n % 16) % 16` is `(n + 15) & ~15`, and bytes that are
  swapped in stages are a `bswap`. Several questions become one: `a >= 16 || b >= 16` is `(a | b) >= 16`, `(x & 4) && !(x & 8)` is
  `(x & 12) == 4`, also where they decide where it goes (`condchain.cpp`, `bit_test` in `util.h`).
  - `logic.inc` has the shortest way to write every function of three bits, from `src/tools/logic.py`.
  - A choice goes when its other side has the same value there: `v != LLONG_MIN ? -v : 1ull << 63` (`value_where` in `simplify.cpp`).
    What a test or a mask says about a number is used for divisions, shifts and comparisons after it (`divide_by_what_is_said` in
    `pipeline.cpp`, `check_ranges.cpp`, `ranges.cpp`).
  - `sum > 0xffffffff` and `x > UINT_MAX - y` use the carry of the addition, and more operations use the flags of the one before
    (`arch/x64/codegen.cpp`).
- A mask that walks over the bits of a value, `while (!(x & m)) n++, m <<= 1;`, counts its zeros (`walk_value` in `bitloop.cpp`).
- An index such as `p[i - j]` is computed in 32 bits and then extended, not the other way round (`widen.cpp`).
