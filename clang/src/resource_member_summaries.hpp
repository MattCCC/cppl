#pragma once

#include "cppl/clang/resource_program.hpp"
#include "cppl/clang/runtime_domain.hpp"
#include "resource_lowering.hpp"

#include <clang-c/Index.h>
#include <expected>
#include <string_view>

// The summaries a compile's lowering of the erased runtime unit derives of the
// constructors, destructors and member functions the unit defines (SPEC.md
// MEM-065, MEM-067). A summary of the object `this` designates is never
// stated: the lowering derives it from the class and the body. Each one a
// caller is lowered with is the one the callee's own program states, so the
// checker, which checks the callee's body and every call against the callee's
// certificate in one document, decides whether either meets it.
namespace cppl::clangbridge::detail {

// The implicit summary the program of `definition` states, by what it is:
// none for a function that is not a member or a static member function.
[[nodiscard]] ImplicitSummary resource_implicit_summary(CXCursor definition);

// Whether the compile's admission hands `definition` to the lowering: a
// function that is not a member, a static or non-static member function, a
// constructor or a destructor, each of which the lowering lowers or refuses
// by name (MEM-052, MEM-065, MEM-067).
[[nodiscard]] bool resource_admitted_definition(CXCursor definition);

// Whether the compile's admission hands a call of `callee` to the lowering: a
// constructor, a destructor called explicitly, or a member function, each of
// which the lowering lowers or refuses by name (MEM-065, MEM-067).
[[nodiscard]] bool resource_admitted_member_call(CXCursor callee);

// `stated`, the summaries the driver derived from verified contracts, with
// the implicit summary of each constructor, destructor and non-static member
// function the unit defines outside a system header whose program the
// compile's lowering makes given the summaries found so far, until no more
// is found. A summary never replaces a stated one.
[[nodiscard]] ResourceSummaries resource_unit_summaries(CXTranslationUnit unit, const ResourceSummaries& stated,
                                                        const TerminationEvidences& terminating);

// The program the compile's gate is given of the runtime definition
// `definition`: `lower_certifiable_resource_program`'s, marked with the
// implicit summary it states.
[[nodiscard]] std::expected<ResourceProgram, ResourceRefusal> lower_runtime_resource_program(
    CXCursor definition, std::string_view symbol, const ResourceSummaries& summaries,
    const TerminationEvidences& terminating);

} // namespace cppl::clangbridge::detail
