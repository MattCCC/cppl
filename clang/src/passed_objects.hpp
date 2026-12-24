#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <span>

// Objects passed by value whose destruction runs a destructor the program
// provides (passed_objects.cpp, SPEC.md CLASS-020).
namespace cppl::clangbridge::detail {

// The type of a parameter written as an array, which is refused: libclang gives
// it the array type, but it is a pointer, and what it designates is no object
// of its function's own. None where neither the code of `function`, declared at
// `offset`, nor a clause of its contract among the functions `selected` names
// the parameter: nothing is read or written through it then, or stated of it.
[[nodiscard]] std::optional<Type> array_parameter(CXCursor function, CXCursor parameter, std::size_t offset,
                                                  const Selection& selection, std::span<const CXCursor> selected);

// Whether `parameter` is an object of its function's own, so passed by value,
// whose destruction runs a destructor the program provides.
[[nodiscard]] bool destroyed_as_passed(CXCursor parameter);

// A nullptr literal converted to the pointer parameter's type, or a copy
// of an object the body tracks whose destructor runs in the callee. Other
// arguments follow normal expression lowering (VERIFIED-046, CLASS-020).
[[nodiscard]] std::optional<Expr> passed_object(CXCursor callee, unsigned index, CXCursor argument,
                                                const Signature& signature, const Locals& locals);

// Whether every temporary a full-expression creates is destroyed without
// running code of the program's at its end, so that the cleanup Clang wraps
// the statement in has no effect to model (SPEC.md STDMODEL-023). An object
// that initializes a parameter is no temporary: its callee destroys it.
// When routing a throw, its exception object is checked separately.
[[nodiscard]] bool temporaries_destroy_silently(CXCursor statement, const Signature* routing = nullptr);

} // namespace cppl::clangbridge::detail
