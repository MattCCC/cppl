#include "cppl/driver/process.hpp"

#include <cstdio>
#include <filesystem>
#include <iostream>
#include <string>
#include <vector>

#ifdef _WIN32
#include <array>
#include <cstddef>
#include <mutex>
#include <string_view>
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#else
#include <cerrno>
#include <fcntl.h>
#include <spawn.h>
// glibc defines the wait-status macros in whichever of <stdlib.h> and
// <sys/wait.h> is read first, and a standard header has always read <stdlib.h>
// by then; macOS defines them in <sys/wait.h> alone. Both are included so each
// platform finds its own.
#include <stdlib.h> // IWYU pragma: keep
#include <sys/wait.h>
#include <system_error>
#include <unistd.h>

// glibc declares `environ` in <unistd.h> when _GNU_SOURCE is defined, as it is
// for C++; POSIX leaves the declaration to the program everywhere else.
#if !(defined(__GLIBC__) && defined(__USE_GNU))
// NOLINTNEXTLINE(cppcoreguidelines-avoid-non-const-global-variables): the C library's, as POSIX declares it
extern char** environ;
#endif
#endif

namespace cppl::driver {

namespace {

// A child writes to the streams this process shares with it, so what this
// process has written goes out first and whole, never split where a buffer
// filled around the child's own lines. Only the two the child shares: flushing
// every stream locks stdin too, which a thread blocked reading it holds, as the
// language server's reader does, so that flush would wait forever.
void flush_streams() {
    std::cout.flush();
    std::cerr.flush();
    static_cast<void>(std::fflush(stdout));
    static_cast<void>(std::fflush(stderr));
}

} // namespace

#ifdef _WIN32

namespace {

std::string describe(DWORD error) {
    std::array<char, 512> text{};
    const DWORD length = FormatMessageA(FORMAT_MESSAGE_FROM_SYSTEM | FORMAT_MESSAGE_IGNORE_INSERTS, nullptr, error, 0,
                                        text.data(), static_cast<DWORD>(text.size()), nullptr);
    if (length == 0) {
        return "error " + std::to_string(error);
    }
    std::string message(text.data(), length);
    while (!message.empty() && (message.back() == '\r' || message.back() == '\n' || message.back() == ' ')) {
        message.pop_back();
    }
    return message;
}

// Windows hands the child a single command line and the child splits it again,
// so the quoting the C runtime and CommandLineToArgvW undo has to be applied
// here exactly. Without it a path holding a space arrives as two arguments.
void append(std::string& command, const std::string& argument) {
    if (!command.empty()) {
        command.push_back(' ');
    }
    if (!argument.empty() && argument.find_first_of(" \t\n\v\"") == std::string::npos) {
        command += argument;
        return;
    }

    command.push_back('"');
    for (std::size_t index = 0; index < argument.size();) {
        std::size_t backslashes = 0;
        while (index < argument.size() && argument[index] == '\\') {
            ++backslashes;
            ++index;
        }
        if (index == argument.size()) {
            // The run ends the argument, so it precedes the closing quote and
            // must not escape it.
            command.append(backslashes * 2, '\\');
            break;
        }
        if (argument[index] == '"') {
            command.append(backslashes * 2 + 1, '\\');
        } else {
            command.append(backslashes, '\\');
        }
        command.push_back(argument[index]);
        ++index;
    }
    command.push_back('"');
}

bool usable(HANDLE handle) {
    return handle != nullptr && handle != INVALID_HANDLE_VALUE;
}

// The null device, which stands for a standard stream this process was
// started without.
HANDLE open_null_device() {
    SECURITY_ATTRIBUTES inheritable{};
    inheritable.nLength = sizeof(inheritable);
    inheritable.bInheritHandle = TRUE;
    return CreateFileA("NUL", GENERIC_READ | GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE, &inheritable,
                       OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, nullptr);
}

void set_inherited(HANDLE handle, bool inherited) {
    if (usable(handle)) {
        static_cast<void>(SetHandleInformation(handle, HANDLE_FLAG_INHERIT, inherited ? HANDLE_FLAG_INHERIT : 0));
    }
}

// A child receives every inheritable handle this process holds at the moment
// it is created, and the language server starts programs from several threads.
// A file one thread captures into would stay open in a child another thread
// started meanwhile, and could not be read back until that child ended. So the
// file is inheritable only while its own child is being created, and one child
// is created at a time.
std::mutex& creating_a_child() {
    static std::mutex one_at_a_time;
    return one_at_a_time;
}

// Windows reports the code of the exception that stopped a program where its
// exit status would be, and those codes have their two highest bits set.
constexpr DWORD kFirstExceptionCode = 0xC0000000UL;

std::string hexadecimal(DWORD value) {
    constexpr std::string_view digits = "0123456789ABCDEF";
    std::string text = "0x";
    for (int shift = 28; shift >= 0; shift -= 4) {
        text.push_back(digits[(value >> shift) & 0xFU]);
    }
    return text;
}

} // namespace

namespace {

ProcessResult spawn_and_wait(const std::string& executable, const std::vector<std::string>& arguments,
                             HANDLE stdout_handle, HANDLE stderr_handle = nullptr) {
    flush_streams();
    std::string command;
    append(command, executable);
    for (const std::string& argument : arguments) {
        append(command, argument);
    }

    PROCESS_INFORMATION process{};
    BOOL started = 0;
    DWORD failure = ERROR_SUCCESS;
    {
        const std::lock_guard<std::mutex> one_at_a_time(creating_a_child());
        set_inherited(stdout_handle, true);
        set_inherited(stderr_handle, true);

        HANDLE input = GetStdHandle(STD_INPUT_HANDLE);
        HANDLE output = usable(stdout_handle) ? stdout_handle : GetStdHandle(STD_OUTPUT_HANDLE);
        HANDLE error = usable(stderr_handle) ? stderr_handle : GetStdHandle(STD_ERROR_HANDLE);
        // Windows takes the three standard handles together or not at all, and
        // a process started without a console may lack some. The null device
        // stands for each one missing, so a stream this call redirects still
        // reaches its file.
        HANDLE absent = nullptr;
        if (!usable(input) || !usable(output) || !usable(error)) {
            absent = open_null_device();
            input = usable(input) ? input : absent;
            output = usable(output) ? output : absent;
            error = usable(error) ? error : absent;
        }

        STARTUPINFOA startup{};
        startup.cb = sizeof(startup);
        if (usable(input) && usable(output) && usable(error)) {
            startup.dwFlags = STARTF_USESTDHANDLES;
            startup.hStdInput = input;
            startup.hStdOutput = output;
            startup.hStdError = error;
        }

        // The executable is named only in the command line, where it is quoted,
        // so the search for it is unambiguous and '.exe' is supplied by Windows.
        started =
            CreateProcessA(nullptr, command.data(), nullptr, nullptr, TRUE, 0, nullptr, nullptr, &startup, &process);
        failure = GetLastError();

        if (usable(absent)) {
            CloseHandle(absent);
        }
        set_inherited(stdout_handle, false);
        set_inherited(stderr_handle, false);
    }
    if (started == 0) {
        return ProcessResult{false, -1, "could not run '" + executable + "': " + describe(failure)};
    }
    CloseHandle(process.hThread);

    if (WaitForSingleObject(process.hProcess, INFINITE) != WAIT_OBJECT_0) {
        const std::string reason = describe(GetLastError());
        CloseHandle(process.hProcess);
        return ProcessResult{true, -1, "could not wait for '" + executable + "': " + reason};
    }

    DWORD status = 0;
    const BOOL reported = GetExitCodeProcess(process.hProcess, &status);
    if (reported == 0) {
        const std::string reason = describe(GetLastError());
        CloseHandle(process.hProcess);
        return ProcessResult{true, -1, "could not read the exit status of '" + executable + "': " + reason};
    }
    CloseHandle(process.hProcess);

    if (status >= kFirstExceptionCode) {
        return ProcessResult{true, static_cast<int>(status),
                             "'" + executable + "' terminated by exception " + hexadecimal(status), true};
    }
    return ProcessResult{true, static_cast<int>(status), {}};
}

} // namespace

ProcessResult run(const std::string& executable, const std::vector<std::string>& arguments) {
    return spawn_and_wait(executable, arguments, nullptr);
}

namespace {

// Runs a program with one of its output streams written to `output_path`:
// its standard error when `errors`, else its standard output.
ProcessResult run_capturing(const std::string& executable, const std::vector<std::string>& arguments,
                            const std::filesystem::path& output_path, bool errors) {
    // Not inheritable here: `spawn_and_wait` hands it to its own child alone.
    const HANDLE file = CreateFileA(output_path.string().c_str(), GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_DELETE,
                                    nullptr, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, nullptr);
    if (!usable(file)) {
        return ProcessResult{false, -1, "could not create '" + output_path.string() + "': " + describe(GetLastError())};
    }
    const ProcessResult result =
        errors ? spawn_and_wait(executable, arguments, nullptr, file) : spawn_and_wait(executable, arguments, file);
    CloseHandle(file);
    return result;
}

} // namespace

ProcessResult run_capturing_stdout(const std::string& executable, const std::vector<std::string>& arguments,
                                   const std::filesystem::path& output_path) {
    return run_capturing(executable, arguments, output_path, false);
}

ProcessResult run_capturing_stderr(const std::string& executable, const std::vector<std::string>& arguments,
                                   const std::filesystem::path& output_path) {
    return run_capturing(executable, arguments, output_path, true);
}

#else

namespace {

std::vector<char*> build_argv(const std::string& executable, const std::vector<std::string>& arguments,
                              std::vector<std::string>& words) {
    words.reserve(arguments.size() + 1);
    words.push_back(executable);
    words.insert(words.end(), arguments.begin(), arguments.end());

    std::vector<char*> argv;
    argv.reserve(words.size() + 1);
    for (std::string& word : words) {
        argv.push_back(word.data());
    }
    argv.push_back(nullptr);
    return argv;
}

ProcessResult wait_for(pid_t child, const std::string& executable) {
    int status = 0;
    while (waitpid(child, &status, 0) < 0) {
        if (errno != EINTR) {
            return ProcessResult{true, -1,
                                 "could not wait for '" + executable + "': " + std::generic_category().message(errno)};
        }
    }
    if (WIFEXITED(status)) {
        return ProcessResult{true, WEXITSTATUS(status), {}};
    }
    if (WIFSIGNALED(status)) {
        return ProcessResult{true, 128 + WTERMSIG(status),
                             "'" + executable + "' terminated by signal " + std::to_string(WTERMSIG(status)), true};
    }
    return ProcessResult{true, -1, "'" + executable + "' ended abnormally"};
}

} // namespace

ProcessResult run(const std::string& executable, const std::vector<std::string>& arguments) {
    flush_streams();
    std::vector<std::string> words;
    const std::vector<char*> argv = build_argv(executable, arguments, words);

    pid_t child = 0;
    const int spawned = posix_spawnp(&child, executable.c_str(), nullptr, nullptr, argv.data(), environ);
    if (spawned != 0) {
        return ProcessResult{false, -1,
                             "could not run '" + executable + "': " + std::generic_category().message(spawned)};
    }
    return wait_for(child, executable);
}

namespace {

// Runs a program with the output stream `stream` written to `output_path`.
ProcessResult run_capturing(const std::string& executable, const std::vector<std::string>& arguments,
                            const std::filesystem::path& output_path, int stream) {
    flush_streams();
    std::vector<std::string> words;
    const std::vector<char*> argv = build_argv(executable, arguments, words);

    posix_spawn_file_actions_t actions{};
    if (posix_spawn_file_actions_init(&actions) != 0) {
        return ProcessResult{false, -1, "could not prepare to run '" + executable + "'"};
    }
    // O_TRUNC|O_CREAT, 0600: only this process reads it back, from a private
    // scratch directory (ScratchDirectory), so it is created owner-only.
    const int opened =
        posix_spawn_file_actions_addopen(&actions, stream, output_path.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (opened != 0) {
        posix_spawn_file_actions_destroy(&actions);
        return ProcessResult{false, -1, "could not redirect output for '" + executable + "'"};
    }

    pid_t child = 0;
    const int spawned = posix_spawnp(&child, executable.c_str(), &actions, nullptr, argv.data(), environ);
    posix_spawn_file_actions_destroy(&actions);
    if (spawned != 0) {
        return ProcessResult{false, -1,
                             "could not run '" + executable + "': " + std::generic_category().message(spawned)};
    }
    return wait_for(child, executable);
}

} // namespace

ProcessResult run_capturing_stdout(const std::string& executable, const std::vector<std::string>& arguments,
                                   const std::filesystem::path& output_path) {
    return run_capturing(executable, arguments, output_path, STDOUT_FILENO);
}

ProcessResult run_capturing_stderr(const std::string& executable, const std::vector<std::string>& arguments,
                                   const std::filesystem::path& output_path) {
    return run_capturing(executable, arguments, output_path, STDERR_FILENO);
}

#endif

} // namespace cppl::driver
