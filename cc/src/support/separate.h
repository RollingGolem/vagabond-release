// MIT License, see LICENSE
// Copyright (c) 2026 Rysana, Inc.

#pragma once
#include "support/containers.h"

namespace Ftl {

// `-fincremental` compiles each file to machine code by itself, keeps that, and joins the pieces (driver/incremental.cpp).
struct SeparateUnit {
    enum Kind : u8 {
        None,       // the whole program at once
        File,       // one file: what it uses of other files and of the C library stays a name
        Runtime,    // what the files use of the C library, and the code that starts the program
    } kind = None;
    String file;
    bool cxx = false;       // the file is C++
    bool alone = false;     // the program has no other files
    bool throws = false;    // the file is C, in a program that has C++ files, too: a call may end with an exception
    Vec<String> wants;      // Runtime: the names that the files use, sorted. File: what this one uses that is no name.
    explicit operator bool() const { return kind != None; }
};
inline SeparateUnit separate;
constexpr StringView separate_long_double = "long double";
constexpr StringView separate_uncaught = "__ftl_unit_uncaught";     // what a C file calls when nobody caught an exception
constexpr u64 separate_main_key = 0x6E69616D;       // Function::call_key of a `main` that can be called with three arguments
// Something here needs the whole program at once. Does not return: the caller compiles the program that way instead.
[[noreturn]] void separate_impossible(StringView why);

}
