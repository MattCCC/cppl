#pragma once

#include "cppl/clang/ast.hpp"

#include <set>
#include <string>
#include <vector>

// Which functions of the unit a call may leave by an exception (SPEC.md
// EXCEPT-001), so that a construction one may escape is refused rather than
// verified as though it always completed (CLASS-004, CLASS-015).
namespace cppl::elaboration::detail {

// The functions of `functions`, by USR, a call may end by an exception: one
// whose body throws, one with no body this unit lowered, whose exceptions
// nothing here shows, and one that calls any of them, through dispatch too.
std::set<std::string> may_throw(const std::vector<clangbridge::Function>& functions);

// The first call `expr` makes that may run a function of `throwing`, for a
// diagnostic to name; null when it makes none.
const clangbridge::Call* first_throwing_call(const clangbridge::Expr& expr, const std::set<std::string>& throwing);

} // namespace cppl::elaboration::detail
