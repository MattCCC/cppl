#include "cppl/devtools/process.hpp"

#include "cppl/devtools/files.hpp"
#include "cppl/json/json.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <chrono>
#include <cstddef>
#include <cstdio>
#include <fcntl.h>
#include <filesystem>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <string>
#include <string_view>
#include <sys/types.h>
#include <system_error>
#include <thread>
#include <vector>
// For mkstemp, and glibc defines the wait-status macros in whichever of
// <stdlib.h> and <sys/wait.h> is read first; macOS does in the latter alone.
#include <stdlib.h> // IWYU pragma: keep
#include <sys/wait.h>
#include <unistd.h>

// glibc declares `environ` in <unistd.h> when _GNU_SOURCE is defined, as it is
// for C++; POSIX leaves the declaration to the program everywhere else.
#if !(defined(__GLIBC__) && defined(__USE_GNU))
// NOLINTNEXTLINE(cppcoreguidelines-avoid-non-const-global-variables): the C library's, as POSIX declares it
extern char** environ;
#endif

namespace cppl::devtools {

namespace {

using Clock = std::chrono::steady_clock;
// glibc also declares it in <sched.h>, which the standard library reads first.
using ProcessId = pid_t; // NOLINT(misc-include-cleaner): <sys/types.h> is where POSIX puts it

std::string reason(int error) {
    return std::generic_category().message(error);
}

// The process group of the program being run, 0 when there is none.
std::atomic<ProcessId>& running_group() {
    static std::atomic<ProcessId> group{0};
    static_assert(std::atomic<ProcessId>::is_always_lock_free, "read from a signal handler");
    return group;
}

extern "C" void end_child_and_self(int signal) {
    const ProcessId group = running_group().load();
    if (group > 0) {
        ::kill(-group, SIGKILL);
    }
    static_cast<void>(::signal(signal, SIG_DFL));
    static_cast<void>(::raise(signal));
}

class Descriptor {
  public:
    Descriptor() = default;
    explicit Descriptor(int value) : value_(value) {}

    Descriptor(const Descriptor&) = delete;
    Descriptor& operator=(const Descriptor&) = delete;

    ~Descriptor() {
        close();
    }

    void reset(int value) {
        close();
        value_ = value;
    }
    void close() {
        if (value_ >= 0) {
            ::close(value_);
            value_ = -1;
        }
    }
    [[nodiscard]] int get() const {
        return value_;
    }

  private:
    int value_ = -1;
};

struct Pipe {
    Descriptor read;
    Descriptor write;

    Pipe() {
        std::array<int, 2> ends{};
        if (::pipe(ends.data()) != 0) {
            throw Failure("could not create a pipe: " + reason(errno));
        }
        read.reset(ends[0]);
        write.reset(ends[1]);
    }
};

class FileActions {
  public:
    FileActions() {
        check(posix_spawn_file_actions_init(&actions_));
    }
    FileActions(const FileActions&) = delete;
    FileActions& operator=(const FileActions&) = delete;
    ~FileActions() {
        posix_spawn_file_actions_destroy(&actions_);
    }

    void read_null() {
        check(posix_spawn_file_actions_addopen(&actions_, STDIN_FILENO, "/dev/null", O_RDONLY, 0));
    }
    void duplicate(int from, int to) {
        check(posix_spawn_file_actions_adddup2(&actions_, from, to));
    }
    void close(int descriptor) {
        check(posix_spawn_file_actions_addclose(&actions_, descriptor));
    }
    [[nodiscard]] const posix_spawn_file_actions_t* get() const {
        return &actions_;
    }

  private:
    static void check(int error) {
        if (error != 0) {
            throw Failure("could not prepare to run a program: " + reason(error));
        }
    }
    posix_spawn_file_actions_t actions_{};
};

// A process group of its own, so that what the program starts can be ended
// with it.
class OwnGroup {
  public:
    OwnGroup() {
        if (posix_spawnattr_init(&attributes_) != 0) {
            throw Failure("could not prepare to run a program");
        }
        posix_spawnattr_setflags(&attributes_, POSIX_SPAWN_SETPGROUP);
        posix_spawnattr_setpgroup(&attributes_, 0);
    }
    OwnGroup(const OwnGroup&) = delete;
    OwnGroup& operator=(const OwnGroup&) = delete;
    ~OwnGroup() {
        posix_spawnattr_destroy(&attributes_);
    }
    [[nodiscard]] const posix_spawnattr_t* get() const {
        return &attributes_;
    }

  private:
    posix_spawnattr_t attributes_{};
};

// Opens `file` on an unnamed file holding `input`, read from its start. A file
// rather than a pipe: a program that does not read its input cannot block this
// one.
void open_input(Descriptor& file, std::string_view input) {
    std::string name = (std::filesystem::temp_directory_path() / "cppl-input-XXXXXX").string();
    file.reset(::mkstemp(name.data()));
    if (file.get() < 0) {
        throw Failure("could not create a temporary file: " + reason(errno));
    }
    ::unlink(name.c_str());
    while (!input.empty()) {
        const ssize_t wrote = ::write(file.get(), input.data(), input.size());
        if (wrote < 0 && errno != EINTR) {
            throw Failure("could not write a temporary file: " + reason(errno));
        }
        input.remove_prefix(static_cast<std::size_t>(std::max<ssize_t>(wrote, 0)));
    }
    if (::lseek(file.get(), 0, SEEK_SET) != 0) {
        throw Failure("could not read a temporary file: " + reason(errno));
    }
}

int remaining(Clock::time_point deadline) {
    const auto left = std::chrono::ceil<std::chrono::milliseconds>(deadline - Clock::now()).count();
    return static_cast<int>(std::clamp<decltype(left)>(left, 0, 60'000));
}

// Reads both streams until the program has closed them. False when it had to
// be stopped first; `result.ending` then says why.
bool collect(Pipe& out, Pipe& err, Clock::time_point deadline, std::size_t limit, ProcessResult& result) {
    std::array<pollfd, 2> streams{pollfd{out.read.get(), POLLIN, 0}, pollfd{err.read.get(), POLLIN, 0}};
    std::array<std::string*, 2> texts{&result.out, &result.err};
    std::string buffer(std::size_t{1} << 16U, '\0');
    while (streams[0].fd >= 0 || streams[1].fd >= 0) {
        const int ready = ::poll(streams.data(), streams.size(), remaining(deadline));
        if (ready < 0 && errno != EINTR) {
            throw Failure("could not wait for a program's output: " + reason(errno));
        }
        if (ready <= 0) {
            if (Clock::now() >= deadline) {
                result.ending = Ending::TimedOut;
                return false;
            }
            continue;
        }
        for (std::size_t index = 0; index < streams.size(); ++index) {
            if (streams[index].fd < 0 || streams[index].revents == 0) {
                continue;
            }
            const ssize_t got = ::read(streams[index].fd, buffer.data(), buffer.size());
            if (got < 0 && errno == EINTR) {
                continue;
            }
            if (got <= 0) {
                streams[index].fd = -1; // poll skips it
                continue;
            }
            texts[index]->append(buffer, 0, static_cast<std::size_t>(got));
            if (result.out.size() + result.err.size() > limit) {
                result.ending = Ending::OutputLimit;
                return false;
            }
        }
    }
    return true;
}

// The program's wait status, or nothing once the deadline passes.
bool wait_until(ProcessId child, Clock::time_point deadline, int& status) {
    while (true) {
        const ProcessId ended = ::waitpid(child, &status, WNOHANG);
        if (ended == child) {
            return true;
        }
        if (ended < 0 && errno != EINTR) {
            throw Failure("could not wait for a program: " + reason(errno));
        }
        if (Clock::now() >= deadline) {
            return false;
        }
        std::this_thread::sleep_for(std::chrono::milliseconds(1));
    }
}

void reap(ProcessId child) {
    int status = 0;
    while (::waitpid(child, &status, 0) < 0 && errno == EINTR) {
    }
}

// Ends the program's whole group, and waits for the program itself, unless it
// was already waited for.
class Child {
  public:
    explicit Child(ProcessId id) : id_(id) {
        running_group() = id;
    }
    Child(const Child&) = delete;
    Child& operator=(const Child&) = delete;
    ~Child() {
        ::kill(-id_, SIGKILL);
        if (!waited_) {
            reap(id_);
        }
        running_group() = 0;
    }
    bool wait(Clock::time_point deadline, int& status) {
        waited_ = wait_until(id_, deadline, status);
        return waited_;
    }

  private:
    ProcessId id_;
    bool waited_ = false;
};

std::string describe(const ProcessResult& result) {
    switch (result.ending) {
        case Ending::Exited:
            return "exited";
        case Ending::Signaled:
            return "signaled";
        case Ending::TimedOut:
            return "timed_out";
        case Ending::OutputLimit:
            return "output_limit";
        case Ending::NotStarted:
            break;
    }
    return "not_started";
}

} // namespace

json::Value ProcessResult::to_json() const {
    json::Value value = json::Value::object();
    value.set("ending", describe(*this));
    const bool has_status = ending == Ending::Exited || ending == Ending::Signaled;
    value.set("status", has_status ? json::Value(status) : json::Value());
    if (!error.empty()) {
        value.set("error", well_formed_utf8(error));
    }
    value.set("stdout", well_formed_utf8(out));
    value.set("stderr", well_formed_utf8(err));
    return value;
}

ProcessResult run_process(const std::string& program, const std::vector<std::string>& arguments,
                          const ProcessOptions& options) {
    std::vector<std::string> words{program};
    words.insert(words.end(), arguments.begin(), arguments.end());
    std::vector<char*> argv;
    argv.reserve(words.size() + 1);
    for (std::string& word : words) {
        argv.push_back(word.data());
    }
    argv.push_back(nullptr);

    Pipe out;
    Pipe err;
    FileActions actions;
    Descriptor input;
    if (options.input.empty()) {
        actions.read_null();
    } else {
        open_input(input, options.input);
        actions.duplicate(input.get(), STDIN_FILENO);
        actions.close(input.get());
    }
    actions.duplicate(out.write.get(), STDOUT_FILENO);
    actions.duplicate(err.write.get(), STDERR_FILENO);
    for (const Pipe* pipe : {&out, &err}) {
        actions.close(pipe->read.get());
        actions.close(pipe->write.get());
    }
    const OwnGroup group;

    ProcessResult result;
    const Clock::time_point deadline = Clock::now() + options.timeout;
    ProcessId id = 0;
    const int started = ::posix_spawnp(&id, program.c_str(), actions.get(), group.get(), argv.data(), environ);
    if (started != 0) {
        result.error = "could not run '" + program + "': " + reason(started);
        return result;
    }
    Child child(id);
    out.write.close();
    err.write.close();

    int status = 0;
    if (!collect(out, err, deadline, options.output_limit, result)) {
        return result;
    }
    if (!child.wait(deadline, status)) {
        result.ending = Ending::TimedOut;
    } else if (WIFEXITED(status)) {
        result.ending = Ending::Exited;
        result.status = WEXITSTATUS(status);
    } else {
        result.ending = Ending::Signaled;
        result.status = WTERMSIG(status);
    }
    return result;
}

void forward_interrupts() {
    for (const int signal : {SIGINT, SIGTERM, SIGHUP}) {
        static_cast<void>(::signal(signal, end_child_and_self));
    }
}

} // namespace cppl::devtools
