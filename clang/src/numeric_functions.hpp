#pragma once

#include "cppl/clang/ast.hpp"
#include "library_functions.hpp"

#include <clang-c/Index.h>
#include <optional>
#include <string>

// The numeric functions and constants of the standard library over values of
// one arithmetic type (SPEC.md FLOAT-001, ARITH-001), documented in
// numeric_functions.cpp.
namespace cppl::clangbridge::detail {

// A call of `std::isnan`, `std::isinf` or `std::isfinite` of a `float` or a
// `double`, or of `std::abs` or `std::fabs` of one or of a signed integer, by
// any name `<cmath>` and `<cstdlib>` give the function, as the model of what it
// returns.
std::optional<ValueCall> numeric_call(CXCursor cursor);

// The value of a constant the standard library states by a call of no argument
// -- `std::numeric_limits<T>::max()` and the others -- or the target's compiler
// by a builtin, as `INFINITY`, `NAN` and `HUGE_VAL` are. Clang computes it from
// the declaration the call resolves to; nothing is assumed of it.
std::optional<Expr> numeric_constant(CXCursor cursor);

// The value a call of the compiler's `__builtin_expect(e, c)` returns: `e`,
// converted to `long` as Clang converted it, when `c` is a constant Clang
// computes, so that evaluating it has no effect. The expectation is a hint to
// the optimizer and changes no value.
std::optional<CXCursor> expected_value(CXCursor cursor);

// Why `call` is not one a contract clause states, where no obligation is owed
// and no value of the core is a selection between two floating ones, or nothing
// where it is.
std::optional<std::string> clause_refusal(const ValueCall& call);

// `finite`, a call of `std::isfinite` of `value`, in a contract clause: that and
// the bounds every finite value of the format lies between, which say the same.
Expr finite_in_clause(Expr finite, const Expr& value, CXCursor cursor);

} // namespace cppl::clangbridge::detail
