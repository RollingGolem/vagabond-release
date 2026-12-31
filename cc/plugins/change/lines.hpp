// MIT License, see LICENSE
// AI-assisted (Claude), human review required.

// --change: -fchecked only shows the bugs in what you changed. This is what the rest of the compiler needs to know about it.
#pragma once
#include "support/diag.h"
#include "git.hpp"

namespace Ftl::Change {

struct State {
    bool on = false;          // --change
    String ref = "HEAD";
    Vec<bool> mark, cut;      // the lines that you changed, of all that the compiler read, and those after which you removed something
    Vec<Pair<u32, u32>> functions; // from .. to: the functions that you changed
    std::map<std::string, change::Lines> files; // those of the files in this program, by their whole path
    std::string root, since;  // of the repository, and the commit that the files are compared with
    bool has(u32 line) const { return line < mark.size() && mark[line]; }
    bool any(u32 from, u32 to) const { for (u32 l = from; l <= to && l < mark.size(); ++l) if (mark[l]) return true; return false; }
};
inline State& state() { static State s; return s; }

void load();                  // finds them. When that is not possible there are none, and a message says why
bool changed(u32 line);       // the same for one line, also while the program is still being read
void function(u32 from, u32 to); // there is one in these lines
bool in_changed(u32 line);    // is this line in a function that you changed? Then a bug there may be yours
int main(int argc, char** argv);

} // namespace Ftl::Change
