// A copy of this process that does a part of the work, and the line to it. The copy has all that was in memory when it was
// made, at the same addresses

#pragma once
#include "support/parallel.h"
#if !defined(__wasi__) && !defined(__ftl_windows__)
#define FTL_COPIES
#include <poll.h>
#include <signal.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>
#if defined(__linux__)
#include <sys/prctl.h>
#endif
#endif

namespace Ftl::Check {

struct Copy {
    pid_t pid = -1;
    int fd = -1;

    // Calls work with the other end of the line, in the copy. False: there is none
    template <class F>
    bool start([[maybe_unused]] F&& work) {
#ifdef FTL_COPIES
        int ends[2];
        if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, ends) != 0) return false;
        std::fflush(nullptr);
        pid = fork_process();
        if (pid == 0) {
#if defined(__linux__)
            prctl(PR_SET_PDEATHSIG, SIGKILL);  // nobody needs it any more when this process ends
#endif
            ::close(ends[0]);
            work(ends[1]);
            _exit(0);
        }
        ::close(ends[1]);
        fd = ends[0];
        if (pid > 0) return true;
        ::close(fd);
#endif
        return false;
    }
    void stop() {
#ifdef FTL_COPIES
        ::close(fd), kill(pid, SIGKILL);
        while (waitpid(pid, nullptr, 0) < 0 && errno == EINTR) {}
#endif
        pid = fd = -1;
    }

    static bool put([[maybe_unused]] int fd, [[maybe_unused]] StringView s) {
#ifdef FTL_COPIES
        while (!s.empty()) {
            const ssize_t n = send(fd, s.data(), s.size(), MSG_NOSIGNAL);
            if (n < 0 && errno == EINTR) continue;
            if (n <= 0) return false;
            s.remove_prefix(usize(n));
        }
#endif
        return true;
    }
    static bool get([[maybe_unused]] int fd, [[maybe_unused]] void* to, usize n) {
#ifdef FTL_COPIES
        for (char* at = static_cast<char*>(to); n;) {
            const ssize_t k = recv(fd, at, n, 0);
            if (k < 0 && errno == EINTR) continue;
            if (k <= 0) return false;
            at += k, n -= usize(k);
        }
#endif
        return n == 0;
    }
    // Adds what has arrived. False: the copy is gone
    static bool get_some([[maybe_unused]] int fd, [[maybe_unused]] String& to) {
#ifdef FTL_COPIES
        const usize had = to.size(), room = usize{1} << 18;
        to.resize(had + room);
        const ssize_t k = recv(fd, to.data() + had, room, 0);
        to.resize(had + usize(max<ssize_t>(k, 0)));
        return k > 0 || (k < 0 && errno == EINTR);
#else
        return false;
#endif
    }
    // Until something arrives from one of them
    static Vec<bool> wait(const Vec<int>& fds) {
        Vec<bool> any(fds.size());
#ifdef FTL_COPIES
        Vec<pollfd> all;
        for (int fd : fds) all.push_back({fd, POLLIN, 0});
        if (poll(all.data(), all.size(), -1) > 0)
            for (usize k = 0; k < all.size(); ++k) any[k] = all[k].revents != 0;
#endif
        return any;
    }
};

}
