#pragma once

// The summaries the compile's gate admits of the object `this` designates
// (SPEC.md MEM-065, MEM-067). A constructor's, destructor's or member
// function's summary is derived by the lowering from its class and body, not
// from a verified contract; the gate admits a program stating one only where
// it is exactly the form its rule gives, so no program states a contract of
// its own making beyond it.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/clang/resource_program.hpp"

#include <expected>
#include <string>

namespace cppl::driver::detail {

// Nothing where the summary `lowered` states is the implicit summary of its
// kind, of an object of some number of leaves; why not otherwise.
[[nodiscard]] std::expected<void, std::string> implicit_summary_form(const clangbridge::ResourceProgram& lowered);

// Whether the implicit summary `lowered` states requires of its caller more
// than C++ requires of every call: a destructor's and a member function's
// take the object initialized whole, which C++ does not give (MSP-044); a
// constructor's takes the storage C++ gives every construction.
[[nodiscard]] bool implicit_entry_contract(const clangbridge::ResourceProgram& lowered);

} // namespace cppl::driver::detail
