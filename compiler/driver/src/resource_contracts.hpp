#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/module.hpp"

#include <expected>
#include <functional>
#include <map>
#include <string>

namespace cppl::driver::detail {

// The summary a compile derives from the resource contract a verified
// definition of the unit states (SPEC.md MEM-059), or why it derives none,
// with where the definition names the function. The runtime definition with
// the same identity at the same place is the one the summary is stated of; the
// gate refuses any other.
struct DerivedResourceContract {
    std::string name;
    source::SourceLocation definition;
    std::expected<resource::Summary, std::string> summary;
};

// By semantic identity (USR).
using DerivedResourceContracts = std::map<std::string, DerivedResourceContract, std::less<>>;

// Every verified definition of `unit` with a pointer parameter or a resource
// clause: the clauses the bridge recorded for its body's lowering, checked to
// be the capabilities the verification of `module` reads of the same contract,
// lowered by `obligations::lower_resource_contract`. A function declared
// verified more than once, as a forward declaration and its definition are,
// has the one summary where its declarations state the same capabilities of
// the same definition (TU-003), and none where they do not. Nothing here is
// evidence: the summary is what the contract states, and the resource checker
// decides whether the body and every call meet it.
[[nodiscard]] DerivedResourceContracts derive_resource_contracts(const clangbridge::TranslationUnit& unit,
                                                                 const vir::Module& module);

} // namespace cppl::driver::detail
