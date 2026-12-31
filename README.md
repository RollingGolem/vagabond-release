# Vagabond

Finds memory bugs in C and C++: while your program compiles, when it runs, and by looking for inputs that break it.

It is a whole compiler in one file, used like gcc. For x86-64 Linux.

```
$ vagabond -fchecked -Wno-checked-nomem demo.c -o demo
demo.c:7:11: warning: 'strcpy' writes 1 byte past the end of the memory from line 6 [CWE-122] [-Wchecked]
  7 │     strcpy(p, s);
    │           ^

demo.c:15:16: warning: this reads memory that was given back already [CWE-416] [-Wchecked]
 15 │     return name[0];
    │                ^
    note: it was freed here
 14 │     free(name);
    │         -
    note: it was allocated here
  6 │     char *p = malloc(strlen(s));
    │                     -

2 warnings
$ ./demo
demo.c:7:11: runtime error: write of 6 bytes that starts 5 bytes before the end of a heap object of 5 bytes [CWE-787]
```

## Install

Unpack the [latest release](https://github.com/RollingGolem/vagabond-release/releases/latest) and put `vagabond` on your `PATH`. It needs
nothing else, only a CPU with AVX2 (2013 or newer).

Or build it, in 10 seconds: `./compilers.sh` makes `bin/vagabond`. The compiler is written in its own C++, so the first time this
fetches the release of [FTLC](https://github.com/rysana-os/ftlc) that it is based on, and checks its SHA-256. `FTLC=g++ ./compilers.sh`
does without, in two minutes.

## Use

```sh
vagabond scan ~/some/project                          # the bugs in all of its programs, without flags or a build
vagabond scan robertdavidgraham/masscan               # the same for a repository on GitHub, or any URL
vagabond -fchecked *.c -o program                     # names bugs, and the program stops at those that are left
vagabond -fchecked -fsyntax-only -fwhole-program *.c  # only names them, and makes nothing
vagabond hunt program.c                               # looks for inputs that break it
vagabond change                                       # only the bugs in the functions that you changed since the last commit
```

With make, cmake or ninja:

```sh
make CC=vagabond CXX=vagabond CFLAGS="-fchecked -fincremental" CXXFLAGS="-fchecked -fincremental"
cmake -B build -DCMAKE_C_COMPILER=vagabond -DCMAKE_CXX_COMPILER=vagabond -DCMAKE_C_FLAGS=-fchecked -DCMAKE_CXX_FLAGS=-fchecked
```

`vagabond help`, `vagabond scan --help`, `vagabond hunt --help` and `vagabond change --help` have the rest.

### Scan

Finds out by itself where the headers are, which files make a program, and what configure would say. Most projects take less than a
second. The worst bugs come first. Bugs in tests, examples and bundled code show with `--all`. A `compile_commands.json` is used if there
is one. What does not compile is named in the end, with the headers that are missing. It exits with status 1 when there is a bug.

### While it compiles

`-fchecked` follows values through the whole program, from one function to the next. It reports memory that is overrun, used too late or
never given back, numbers that overflow, input that nobody has checked, locks, races, and 80 other kinds, each with its
[CWE](https://cwe.mitre.org) number. With `-c` or `-fincremental` it sees one file at a time.

| | |
|---|---|
| `-Wno-checked-style` | Without what need not go wrong, such as a value that nobody uses |
| `-Wno-checked-nomem` | Without what only goes wrong when there is no memory left |
| `-Werror` | Bugs are errors |
| `-fincremental` | An edit compiles only the files that it touches, in milliseconds |
| `--diagnostics-format=json` | For tools |

### When it runs

What the compiler cannot know before stops the program there: an access outside of an object or to memory that was given back, overflow,
division by zero, a wrong shift or index, an element that a container does not have. What is proven to be right has no check. Programs
take 1.1 to 1.3 times as long as with `gcc -O2`, some loops up to 5 times.

### Hunt

Builds a program that looks for inputs that break it, on all cores. The program reads the standard input, or a file whose name is written
as `@@`, or it is a fuzz target with `LLVMFuzzerTestOneInput`:

```sh
vagabond hunt parser.c                                # reads the standard input
vagabond hunt --seconds=60 tool.c -- --in @@          # reads a file
vagabond hunt --repair parser.c                       # also proposes changes that repair the bugs; --fix makes them
```

The inputs that break it go to `bugs/`. For a program that make or cmake builds, add `-fhunt` to its flags and run it. A repair is a
proposal and no proof.

### Change

`vagabond change main` shows the bugs in what is different since you left `main`. With `--check` it exits with status 1 when there is one,
for a hook or CI.

## Bugs found with its help

| Project | | |
|---|---|---|
| [dr_libs](https://github.com/mackron/dr_libs) | [#376](https://github.com/mackron/dr_libs/issues/376) Info tag of an MP3 is missed when anything precedes the first frame | fixed |
| [zpl](https://github.com/zpl-c/zpl) | [#124](https://github.com/zpl-c/zpl/issues/124) JSON that ends in a comment crashes the parser | fixed |
| | [PR #125](https://github.com/zpl-c/zpl/pull/125) Writes past the end of buffers in the number parser and `zpl_snprintf` | merged |
| [calc](https://github.com/lcn2/calc) | [#227](https://github.com/lcn2/calc/issues/227) Use after free at exit, [#228](https://github.com/lcn2/calc/issues/228) copy to a null pointer | [PR #231](https://github.com/lcn2/calc/pull/231) |
| [masscan](https://github.com/robertdavidgraham/masscan) | [#868](https://github.com/robertdavidgraham/masscan/issues/868) Wrong CIDR for ranges from 0.0.0.0, [#869](https://github.com/robertdavidgraham/masscan/issues/869) uninitialized memory in the RST filter, [#870](https://github.com/robertdavidgraham/masscan/issues/870) access before a buffer | reported |
| [JPEGDEC](https://github.com/bitbank2/JPEGDEC) | [#146](https://github.com/bitbank2/JPEGDEC/issues/146) Division by zero for valid files, [#147](https://github.com/bitbank2/JPEGDEC/issues/147) reads out of bounds | reported |
| [PNGdec](https://github.com/bitbank2/PNGdec) | [#64](https://github.com/bitbank2/PNGdec/issues/64) Endless loop for a file that is cut off | reported |
| [cc65](https://github.com/cc65/cc65) | [#3104](https://github.com/cc65/cc65/issues/3104) Endless loop at startup | reported |
| [linenoise](https://github.com/antirez/linenoise) | [#274](https://github.com/antirez/linenoise/issues/274) Endless loop when the prompt is as wide as the terminal | reported |
| [mjs](https://github.com/cesanta/mjs) | [#333](https://github.com/cesanta/mjs/issues/333) Shifts that are undefined in C, and wrong in JavaScript | reported |
| [cute_headers](https://github.com/RandyGaul/cute_headers) | [PR #465](https://github.com/RandyGaul/cute_headers/pull/465) Writes past the end of the pixels, and reads past the palette, for a damaged PNG | closed, not merged |

## Limits

- It is not always right. In projects that it had never seen, 34 of the first 105 reports that were read were wrong. Read the code before
  you report a bug to anybody.
- It links only what it compiled itself: put the sources of a library on the command line, not its `.a`. A `.so` can be opened with
  `dlopen` and `-fdlopen` ([how](cc/docs/shared-libraries.md)). To only look for bugs, the headers of a library are enough.
- C from before 1999 needs `-std=gnu89`. Nested functions and some other extensions of gcc are not supported
  ([differences to gcc](cc/docs/differences.md)).
- A running program may not notice that a pointer has left its object if it now is inside of another one, or that memory was given back if
  something new has taken its place.

More: [command line](cc/docs/command-line.md), [diagnostics](cc/docs/diagnostics.md), [additions to the library](cc/docs/library.md).

## License

MIT, and the programs that you compile are yours ([LICENSE](LICENSE)). Vagabond is a changed version of
[FTLC](https://github.com/rysana-os/ftlc) by Rysana, and reads source with a part of Chad Brewbaker's
[ftlc-format](https://github.com/chadbrewbaker/ftlc-format). [What is changed](cc/ORIGIN.md).
