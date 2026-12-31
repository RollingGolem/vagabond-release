# Command line

```sh
vagabond [options] <file.c|file.cpp|file.o>...
vagabond run [options] <file> [args]...      # several files: vagabond run <files>... -- [args]...
vagabond help [<topic>]
```

Options follow GCC's spelling, so most build systems work with `CC=vagabond CXX=vagabond`. `vagabond help all` lists the main
ones.

## Output

```sh
vagabond -o app main.c util.c   # a static executable (default name: a.out)
vagabond -pie -o app main.c     # Linux: a static PIE, loaded at a random address
vagabond -fdlopen -o app main.c # Linux: a program that can open shared libraries (experimental)
vagabond -c util.c              # an object, for a later vagabond link only
vagabond -S main.c              # writes main.s, an assembly listing for reading (needs objdump)
vagabond -E main.c              # preprocess only
vagabond -MD -MF dep.d main.c   # make dependencies (also -MMD -MT -MP)
```

`-lm`, `-lpthread`, `-ldl`, `-lstdc++` need nothing; any other library: add its sources. `-ldl` alone does not
make `dlopen` work on Linux: that takes `-fdlopen` ([shared-libraries.md](shared-libraries.md)).

An object file (`-c`) and an archive of them hold the source text, absolute paths and the `-D` definitions:
treat them as source; only `vagabond` can link them. To share a program without its source, ship the linked executable.

## Speed

```sh
vagabond main.c                 # optimized: -O3 is the default
vagabond -O0 main.c             # no optimization; -g alone also picks -O0
vagabond -Os main.c             # smaller code
vagabond -j 8 main.c            # threads (default: one per core)
vagabond --cache main.c         # reuse unchanged compiles (FTLC_CACHE=1: always)
vagabond -fincremental *.cpp    # after an edit, compile only the files that changed
vagabond --pgo-train='{exe} input.txt' main.c   # profile-guided, in one step
vagabond --diff-opt main.c      # run at -O0 and -O3 and compare the output
vagabond --facts=facts.json main.c   # what the optimizer did, as JSON
```

`-fincremental` (x86-64 Linux) compiles each file by itself, all of them at once, and keeps its machine code in
the cache. The next build with the same flags compiles only the files that an edit touches and joins them with the
rest in a few milliseconds. The code is not optimized across files, and what only the whole program shows (a
declaration that differs from another file's, warnings and bugs that follow a value into another file) is not reported,
so leave it out for the program that you ship. A program that cannot be compiled file by file gets the usual build.
In C that is one with `-pie`, constructors, aliases, `asm` labels, `section` attributes or a function of the C library
that the program defines itself, and in C++ also one with its own global `operator new` or `delete`, coroutines or
`init_priority`. `FTLC_PIECES=explain` says which of these it was.

With make, ninja and cmake, put `-fincremental` where the flags for compiling are (`CFLAGS` and `CXXFLAGS`). The object that
`vagabond -c -fincremental` writes has the machine code next to the text, so the link only joins the objects and the
archive members that the program needs, and does not need the option. `-fno-incremental` at the link compiles the
same objects as one program instead, for the version that you ship. Objects of another build of the compiler, or
with other `-fchecked`, `-fhardened`, `-fstack-protector`, `-fsanitize` or `-funsigned-char` flags than the rest,
get the usual link, too; the `-O` level and `-g` may differ from file to file.

On Linux, `FTLC_UNIT_JOBS=4 vagabond -j8 -c a.c b.c c.c d.c` compiles up to four of the sources at once (largest
first), each with its share of the threads (here two); `-fsyntax-only` too. The default is one source at a time.
Diagnostics show in the order the command names the sources, and the exit status is the worst. Each source
compiling at once takes its own memory. A command that writes other files (`-o` with `-c`, `-MD`, `--fix`,
`--plugin-out`), reads standard input or names one object twice (`a/x.c b/x.c`) compiles one source at a time.

`-g` adds debug information. On x86-64 Linux at `-O0`, gdb stops at a function or a `file:line`, `bt` shows
names and lines, and locals, arguments and class members print; library types such as `std::string` show their
raw fields.

`--facts=<file>` writes one JSON object, `{"ftlc_facts": 1, "opt": 3, "functions": [...]}`, with an entry for
each function in the program: its `name`, where it is defined (`at`, as `file:line`), its size before and after
optimization (`ir_before`, `ir_after`) and in machine code (`code_bytes`), the calls it inlined (`inlined`), the
calls left and why each was not inlined (`calls`, e.g. `"callee too large (76 > 60 IR instructions)"`), its loops
and whether each was vectorized, or why not (`loops`), and whether it may throw, allocate or make a system call
(`may_throw`, `allocates`, `syscall`: `null`, or the call or instruction that does). `runtime` is `true` for the
standard library's own functions. The program is the same as without `--facts`. The file is written at the link:
with `-c` there is nothing to write.

## Language and target

```sh
vagabond -std=c17 main.c                    # C standard (default gnu23)
vagabond -std=c++26 main.cpp                # C++ is C++23; c++26 adds contracts
vagabond -I inc -D NAME=1 main.c            # headers from inc; define NAME as 1
vagabond -march=x86-64 main.c               # any x86-64 CPU (default: haswell)
vagabond -fsanitize=undefined main.c        # check for undefined behavior at run time
vagabond -fchecked main.c                   # vagabond: finds bugs while it compiles, and others stop the program. Each has a CWE number
```

## Warnings and diagnostics

```sh
vagabond -Wall -Wextra main.c       # more warnings
vagabond -Wno-sign-compare main.c   # one warning off, by the [-W...] name it prints
vagabond -Werror main.c             # warnings as errors
vagabond -fchecked -Wno-checked-style main.c   # vagabond: only the bugs, not what often leads to one
vagabond --fix main.c               # apply the suggested fixes, build nothing (--fix-dry-run: a diff)
vagabond --diagnostics-format=json main.c   # one JSON object per diagnostic
```

See [diagnostics](diagnostics.md).

