// What the functions of the C library and those of Windows have in common. See exec.h

#pragma once
#include "check/exec.h"

namespace Ftl::Check {

Val open_file(Exec& x, Args& a, const char* how);                              // a stream
Val open_fd(Exec& x, Args& a, const char* how, bool socket = false);           // a number
Val open_by_name(Exec& x, Args& a, const char* what, u32 w);                   // fopen
Val open_number(Exec& x, Args& a, const char* what, u32 w);                    // open
Val close_it(Exec& x, Args& a, const char* what, Resource::Kind kind);
Val replace_program(Exec& x, Args& a, const char* what, bool list, bool search);
Val input_bytes(Exec& x, Args& a, const Val& p, const Val& n, const char* what, bool count, const Val& unit);
Val bytes_out(Exec& x, Args& a, const char* what);
Val from_environment(Exec& x, Args& a);
Val quiet_ok(Exec& x, Args& a);

}
