#pragma once

#include "cppl/clang/ast.hpp"

#include <set>
#include <string>
#include <vector>

// Which functions of the unit a call may leave by an exception (SPEC.md
// EXCEPT-001), so that a destruction one may start where nothing shows what the
// destructor is handed is refused rather than verified as though every call
// completed (CLASS-004, CLASS-005, CLASS-015).
namespace cppl::elaboration::detail {

// The functions of `functions`, by USR, a call may end by an exception: one
// whose body throws, one with no body this unit lowered, whose exceptions
// nothing here shows, and one that calls any of them, through dispatch too.
std::set<std::string> may_throw(const std::vector<clangbridge::Function>& functions);

// The first call `expr` makes that may run a function of `throwing` and whose
// exception no handler of `expr` catches, for a diagnostic to name; null when it
// makes none.
const clangbridge::Call* first_throwing_call(const clangbridge::Expr& expr, const std::set<std::string>& throwing);

// Whether `expr` ends a path by an exception, a `throw` on it. The
// exceptional continuation of a statement is not read: its sites are.
bool exits_by_exception(const clangbridge::Expr& expr);

// Whether a call of `usr` is shown not to end by an exception: it names a
// function of this unit whose body is lowered and not in `throwing`.
bool shown(const std::string& usr, const std::vector<clangbridge::Function>& functions,
           const std::set<std::string>& throwing);

// The first call `function` makes while a local whose destructor it runs is
// alive that is not shown not to end by an exception: one whose callee is not
// a function of `functions` whose body this unit lowered, or is one of
// `throwing`. Null when every such call is shown (SPEC.md CLASS-005, TRUST.md
// TCB-EXCEPT-003).
const clangbridge::Function::ExposedCall* first_unshown_exposed(const clangbridge::Function& function,
                                                                const std::vector<clangbridge::Function>& functions,
                                                                const std::set<std::string>& throwing);

// The first site of `function`'s body, outside its unsafe blocks, that may end
// it by an exception and is not shown not to: a `throw`, a `new`, a call of a
// standard-library operation not declared not to throw, or a call of a
// function not shown not to end by one. Null when there is none (SPEC.md
// EXCEPT-001, EXCEPTCONCUR-002, TRUST.md TCB-EXCEPT-002).
const clangbridge::Function::ExposedCall* first_unshown_site(const clangbridge::Function& function,
                                                             const std::vector<clangbridge::Function>& functions,
                                                             const std::set<std::string>& throwing);

// The first site in an unsafe block of `function` that may end it by an
// exception: a `throw`, a `new`, or a call not shown not to end by one. Null
// when there is none (SPEC.md EXCEPT-001, TRUST.md TCB-EXCEPT-003).
const clangbridge::Function::ExposedCall* first_unshown_unsafe(const clangbridge::Function& function,
                                                               const std::vector<clangbridge::Function>& functions,
                                                               const std::set<std::string>& throwing);

} // namespace cppl::elaboration::detail
