#pragma once

// The summaries the compile's gate admits of a function with lvalue reference
// parameters (SPEC.md MEM-069). No contract form states a capability of a
// reference, so the lowering derives the summary of each one from its type
// alone; the gate admits a program stating one only where it is exactly that
// form, after the summary MEM-065 gives the object `this` designates where the
// function is a member, so no program states a contract of its own making.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/clang/resource_program.hpp"

#include <expected>
#include <string>

namespace cppl::driver::detail {

// Nothing where the summary `lowered` states is `this`'s, where it has one,
// followed by the implicit summary of each of `lowered.references`, a class
// object's of some number of leaves; why not otherwise.
[[nodiscard]] std::expected<void, std::string> reference_summary_form(const clangbridge::ResourceProgram& lowered);

} // namespace cppl::driver::detail
