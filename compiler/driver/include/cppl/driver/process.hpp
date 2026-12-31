#pragma once

#include <filesystem>
#include <string>
#include <vector>

namespace cppl::driver {

struct ProcessResult {
    bool started = false;
    int exit_code = -1;
    std::string error;
    // The program died from a signal rather than returning a status; on
    // Windows, from an exception. Its `exit_code` is then the shell's
    // `128 + signal` convention, or the exception's code on Windows, which a
    // caller must not return as its own: doing so reports a crash this
    // process did not have, and says nothing about the one it observed.
    bool signaled = false;
};

// Runs a program with the given arguments, inheriting standard streams so that
// Clang's diagnostics reach the user exactly as Clang wrote them.
[[nodiscard]] ProcessResult run(const std::string& executable, const std::vector<std::string>& arguments);

// Runs a program with the given arguments, redirecting its standard output to
// `output_path` (truncated first) instead of inheriting the caller's. Standard
// error still reaches the caller directly. Used for tools whose result is
// their stdout stream itself (e.g. `clang-format --output-replacements-xml`),
// where inheriting stdout as `run()` does would mix that result into whatever
// else the caller's own stdout carries (for `cppl-lsp`, the JSON-RPC channel).
[[nodiscard]] ProcessResult run_capturing_stdout(const std::string& executable,
                                                 const std::vector<std::string>& arguments,
                                                 const std::filesystem::path& output_path);

// Runs a program with the given arguments, redirecting its standard error to
// `output_path` (truncated first) instead of inheriting the caller's, and
// leaving its standard output the caller's. Used for a driver whose answer is
// what it writes there, as Clang's `-###` does.
[[nodiscard]] ProcessResult run_capturing_stderr(const std::string& executable,
                                                 const std::vector<std::string>& arguments,
                                                 const std::filesystem::path& output_path);

} // namespace cppl::driver
