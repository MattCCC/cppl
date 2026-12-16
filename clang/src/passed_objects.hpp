#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <optional>

// Objects passed by value whose destruction runs a destructor the program
// provides (passed_objects.cpp, SPEC.md CLASS-020).
namespace cppl::clangbridge::detail {

// Whether `parameter` is an object of its function's own, so passed by value,
// whose destruction runs a destructor the program provides.
[[nodiscard]] bool destroyed_as_passed(CXCursor parameter);

// The value the argument at `index` of a call of `callee` initializes such a
// parameter with, where it copies an object this body tracks, and why it is
// not modeled where it is not. Nothing where the parameter is no such object
// or the argument is no copy, which is then read as any argument is.
[[nodiscard]] std::optional<Expr> passed_object(CXCursor callee, unsigned index, CXCursor argument,
                                                const Signature& signature, const Locals& locals);

// Whether every temporary a full-expression creates is destroyed without
// running code of the program's at its end, so that the cleanup Clang wraps
// the statement in has no effect to model (SPEC.md STDMODEL-023). An object
// that initializes a parameter is no temporary: its callee destroys it.
[[nodiscard]] bool temporaries_destroy_silently(CXCursor statement);

} // namespace cppl::clangbridge::detail
