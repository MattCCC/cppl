#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"

#include <clang-c/Index.h>
#include <vector>

// The return types Clang deduced for verified functions that write none
// (deduced_results.cpp).
namespace cppl::clangbridge::detail {

// What Clang deduced for each of `functions` declared at one of the offsets
// `selection.deduced_offsets`, with the name the type has at any scope. One
// whose type Clang has not deduced, because no definition does, is left out.
[[nodiscard]] std::vector<DeducedResult> deduced_results(const std::vector<CXCursor>& functions,
                                                         const Selection& selection);

} // namespace cppl::clangbridge::detail
