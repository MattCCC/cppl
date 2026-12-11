#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>

// A derived object converted to a prefix base of its class (TRUST.md
// TCB-OBJ-013), documented where it is defined.
namespace cppl::clangbridge::detail {

Expr upcast_value(CXCursor cursor, CXCursor derived_cursor, const Signature& signature, const Locals& locals,
                  unsigned depth);

} // namespace cppl::clangbridge::detail
