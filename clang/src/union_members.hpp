#pragma once

#include "places.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>

namespace cppl::clangbridge::detail::aggregates {

// A union is opaque at entry and exit. During a sequence of direct
// assignments, one scalar place records its current active member.
std::optional<std::size_t> activate_member(CXCursor function, CXCursor target, Locals& state);
std::optional<std::size_t> active_member(CXCursor object, CXCursor field, const Locals& state);

} // namespace cppl::clangbridge::detail::aggregates
