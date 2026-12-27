#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>

namespace cppl::clangbridge::detail {

// DEFINEDBEHAVIOR-006 through DEFINEDBEHAVIOR-008. The strict read
// bound differs from the formation bound by one element.
std::optional<std::size_t> local_array_element(CXCursor cursor, const Locals& state);
std::optional<Expr> local_address_observation(CXCursor cursor, const Locals& state);

} // namespace cppl::clangbridge::detail
