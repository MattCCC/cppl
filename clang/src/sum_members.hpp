#pragma once

#include "cppl/clang/ast.hpp"
#include "lowering.hpp"
#include "places.hpp"

#include <clang-c/Index.h>
#include <optional>

// A member or an element that is a std::optional, a std::variant or a
// std::expected (SPEC.md Annex J.3-J.5, STORAGE-007): one place, written whole
// as a local of its type is.
namespace cppl::clangbridge::detail {

// The first value of the sum leaf `leaf`: the one its initializer gives, which
// Clang shows beneath a braced list as it is written, without the construction
// it makes, and the one its default constructor gives where it has none.
std::optional<Expr> initial_sum(BodyLowering& lowering, const BodyLowering::AggregateLeaf& leaf, Locals& state,
                                CXCursor at);

// The default member initializer of the sum member `field`, where it names
// nothing but constants, so that it means the same wherever the member is left
// out: `std::nullopt`, a literal, an enumerator or a braced list of one.
[[nodiscard]] std::optional<CXCursor> constant_sum_initializer(CXCursor field);

} // namespace cppl::clangbridge::detail
