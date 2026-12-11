#pragma once

// A postcondition's entry values, `old(e)` (SPEC.md 11.4).

#include "cppl/vir/expr.hpp"
#include "lowering.hpp"

#include <cstddef>
#include <expected>

namespace cppl::obligations::detail {

// Whether `expression` writes `old(...)` anywhere.
[[nodiscard]] bool states_entry_values(const vir::Expr& expression);

// A postcondition of a function of `parameters` parameters, stated over them
// and then its result, made a specification over the scope its entry values
// need.
//
// With `scoped`, the result is stated over the parameters' entry values, then
// their post-state values, then the result: every parameter read outside an
// `old(...)` is the post-state value it was, and every one read inside it the
// entry value, so the core proposition it lowers to has the scope
// `ContractVerification::postcondition` documents. Without, nothing the
// function may write changes across a call, so each entry value is the value
// itself and `old(e)` is `e`.
//
// Either way, `old(...)` must not read `result` and must not be nested, and a
// node that is not a specification expression is refused: its parameters could
// not be told apart (SPEC.md 11.4).
[[nodiscard]] std::expected<vir::Expr, Failure> entry_scoped(const vir::Expr& expression, std::size_t parameters,
                                                             bool scoped);

} // namespace cppl::obligations::detail
