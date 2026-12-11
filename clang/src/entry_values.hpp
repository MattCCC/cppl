#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <optional>

// `old(e)` in a postcondition as the bridge reads it (SPEC.md 11.4), documented
// in entry_values.cpp.
namespace cppl::clangbridge::detail {

// Whether a declaration is the projector's `$ol`, the function template it
// writes `old` as for Clang, or one of its specializations.
bool entry_marker(CXCursor declaration);

// The entry value a call of the projector's `$ol` writes, or nothing when the
// cursor is not one.
std::optional<Expr> entry_value_expression(CXCursor cursor, const Signature& signature, const Locals& locals,
                                           unsigned depth);

} // namespace cppl::clangbridge::detail
