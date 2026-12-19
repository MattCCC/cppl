#pragma once

#include "cppl/clang/bridge.hpp"

#include <string>
#include <unordered_set>
#include <vector>

namespace cppl::clangbridge::detail {

// Alias resolution and index evaluation share one immutable scope for the
// entire translation unit. A constexpr result alone cannot discharge an
// application precondition (PURE-008), even through a default or an alias.
struct RefinementScope {
    const std::vector<Selection::Refinement>& aliases;
    std::unordered_set<std::string> guarded;

    [[nodiscard]] auto begin() const {
        return aliases.begin();
    }
    [[nodiscard]] auto end() const {
        return aliases.end();
    }
    [[nodiscard]] bool empty() const {
        return aliases.empty();
    }
};

} // namespace cppl::clangbridge::detail
