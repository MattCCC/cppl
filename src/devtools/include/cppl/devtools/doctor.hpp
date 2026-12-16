#pragma once

#include "cppl/devtools/compiler.hpp"
#include "cppl/json/json.hpp"

#include <span>
#include <string_view>

namespace cppl::devtools {

struct Diagnosis {
    json::Value details;
    bool healthy = false;
};

// Whether this compiler accepts a function that keeps its contract and refuses
// one that does not, in each language mode given, and which of the tools
// installed with it answer. A check of an installation, not of the compiler.
[[nodiscard]] Diagnosis diagnose(const Compiler& compiler, std::span<const std::string_view> standards);

} // namespace cppl::devtools
