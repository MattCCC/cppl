#pragma once

#include "cppl/devtools/process.hpp"

#include <array>
#include <chrono>
#include <filesystem>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::devtools {

inline constexpr std::array<std::string_view, 4> kStandards = {"c++17", "c++20", "c++23", "c++26"};

// The CPPL compiler a tool was told to use, run as a user would run it.
class Compiler {
  public:
    // A path, or a name found on PATH.
    explicit Compiler(std::string program) : program_(std::move(program)) {}

    [[nodiscard]] const std::string& program() const {
        return program_;
    }
    // What `--cppl-version` prints. Throws Failure when that is not CPPL's.
    [[nodiscard]] std::string version() const;

    // Another tool of the same install: beside the compiler when that was named
    // by a path, and found on PATH otherwise.
    [[nodiscard]] std::string beside(std::string_view tool) const;

    // `cppl <command> -std=<standard> [options] <source>`.
    [[nodiscard]] ProcessResult run(const std::string& command, std::string_view standard,
                                    const std::filesystem::path& source, const std::vector<std::string>& options = {},
                                    std::chrono::milliseconds timeout = std::chrono::minutes(1)) const;

  private:
    std::string program_;
};

// How one obligation ended, as `cppl prove` and `cppl explain` print it:
// `<file>:<line>:<column>: <status> <claim> '<subject>' [obligation <id>]: <reason>`.
struct Verdict {
    std::string status; // PROVEN, TRUSTED or UNRESOLVED
    std::string claim;
    std::string subject;
    std::string reason;

    friend bool operator==(const Verdict&, const Verdict&) = default;
};

[[nodiscard]] std::vector<Verdict> verdicts(std::string_view output);

// The compile succeeded, proved something of `subject`, and nothing it had to
// show was left trusted or unresolved.
[[nodiscard]] bool proves(const ProcessResult& result, std::string_view subject);

// The compile ended by refusing, with an obligation of `subject` unresolved.
[[nodiscard]] bool refuses(const ProcessResult& result, std::string_view subject);

} // namespace cppl::devtools
