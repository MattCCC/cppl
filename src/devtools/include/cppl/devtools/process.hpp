#pragma once

#include "cppl/json/json.hpp"

#include <chrono>
#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

namespace cppl::devtools {

struct ProcessOptions {
    // What the program reads on standard input; it never reads this process's.
    std::string input;
    std::chrono::milliseconds timeout{60'000};
    std::size_t output_limit = std::size_t{2} << 20U;
};

enum class Ending : std::uint8_t {
    Exited,      // `status` is its exit status
    Signaled,    // `status` is the signal
    TimedOut,    // killed at the timeout
    OutputLimit, // killed for writing more than it may
    NotStarted,  // `error` says why
};

struct ProcessResult {
    Ending ending = Ending::NotStarted;
    int status = 0;
    std::string out;
    std::string err;
    std::string error;

    [[nodiscard]] bool succeeded() const {
        return ending == Ending::Exited && status == 0;
    }
    // Ran to its end and said no. A crash, a timeout, or a program that could
    // not be run is not an answer.
    [[nodiscard]] bool refused() const {
        return ending == Ending::Exited && status > 0 && status < 126;
    }
    [[nodiscard]] json::Value to_json() const;
};

// Runs a program, found on PATH unless it names a path, with its arguments
// passed as they are: no shell reads them. The program and everything it
// starts are killed at the timeout or the output limit.
[[nodiscard]] ProcessResult run_process(const std::string& program, const std::vector<std::string>& arguments,
                                        const ProcessOptions& options = {});

// Makes an interrupt of this process also end the program it is running, which
// is in a process group of its own and so does not receive it.
void forward_interrupts();

} // namespace cppl::devtools
