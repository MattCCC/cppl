#pragma once

// What `cppl-dev lint` and `cppl-mcp` lint: a unit the compiler checks, run as a
// process (tools/cppl-dev/README.md, "Linting"). Apart from the rules
// (cppl/devtools/lint.hpp), which read only the documents a compile wrote and
// run wherever the compiler does.

#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/lint.hpp"

#include <chrono>
#include <filesystem>
#include <string>
#include <vector>

namespace cppl::devtools::lint {

struct CheckRequest {
    std::string standard = "c++20";
    // Given to the compiler before the source, as a build would give them.
    std::vector<std::string> options;
    std::chrono::milliseconds timeout{std::chrono::minutes(5)};
};

// Runs `cppl check --cppl-json` on one source and, when it verifies,
// `cppl trust-report --cppl-json` for its report: two compiles of a unit that
// verifies, one of a unit that does not. A compile that writes no document
// gives a unit with a `failure` or a `report_failure`, never an empty result.
[[nodiscard]] Unit check_unit(const Compiler& compiler, const CheckRequest& request,
                              const std::filesystem::path& source);

} // namespace cppl::devtools::lint
