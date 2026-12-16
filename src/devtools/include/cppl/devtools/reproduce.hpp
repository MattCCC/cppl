#pragma once

#include "cppl/devtools/compiler.hpp"
#include "cppl/json/json.hpp"

#include <cstddef>
#include <filesystem>
#include <functional>
#include <string>
#include <string_view>

namespace cppl::devtools {

struct Reduction {
    std::string text;
    std::size_t lines_before = 0;
    std::size_t lines_after = 0;
    std::size_t attempts = 0;
};

// Removes lines of `source` while `keeps` holds of what is left, asking it at
// most `attempts` times (Zeller and Hildebrandt, "Simplifying and Isolating
// Failure-Inducing Input", over lines). `keeps` must hold of `source`.
[[nodiscard]] Reduction reduce_lines(const std::string& source, const std::function<bool(const std::string&)>& keeps,
                                     std::size_t attempts);

// Writes a new directory holding the source, what `cppl explain` says of it and
// how to run it again. Returns what was written. Throws Failure.
json::Value reproduce(const Compiler& compiler, std::string_view standard, const std::filesystem::path& source,
                      const std::filesystem::path& output);

// The same for the fewest lines found that leave the one obligation of
// `subject` unresolved for the same reason. The source must stand on its own.
json::Value minimize(const Compiler& compiler, std::string_view standard, const std::filesystem::path& source,
                     const std::filesystem::path& output, std::string_view subject);

} // namespace cppl::devtools
