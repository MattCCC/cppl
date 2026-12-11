#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <optional>

// `float` and `double` as the bridge reads them (SPEC.md 30), documented in
// floating.cpp.
namespace cppl::clangbridge::detail {

// The expression a floating literal, a floating operation, or a conversion
// into or out of a floating type denotes, or nothing when the cursor is none
// of them.
std::optional<Expr> floating_expression(CXCursor cursor, const Signature& signature, const Locals& locals,
                                        unsigned depth);

} // namespace cppl::clangbridge::detail
