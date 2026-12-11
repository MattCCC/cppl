#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <optional>

// A derived object converted to a base of its class whose members the class
// holds, and a cast of an object to another class of its hierarchy (TRUST.md
// TCB-OBJ-013), documented where they are defined.
namespace cppl::clangbridge::detail {

Expr upcast_value(CXCursor cursor, CXCursor derived_cursor, const Signature& signature, const Locals& locals,
                  unsigned depth);
std::optional<Expr> class_cast_value(CXCursor cursor, const Signature& signature, const Locals& locals, unsigned depth);
std::optional<Expr> implicit_upcast_value(CXCursor cursor, CXCursor derived_cursor, const Signature& signature,
                                          const Locals& locals, unsigned depth);
std::optional<Expr> undecomposed_upcast(CXCursor cursor, CXCursor derived_cursor);

} // namespace cppl::clangbridge::detail
