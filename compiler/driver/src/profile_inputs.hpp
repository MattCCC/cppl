#pragma once

// What a unit's ordinary verification hands to the memory safety profile's
// scan of the same unit (RFC 0031): the resource summaries its verified
// definitions state.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/clang/ast.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/vir/module.hpp"
#include "resource_contracts.hpp"

#include <vector>

namespace cppl::driver::detail {

struct ProfileInputs {
    // The summaries derived from the resource contracts the unit's verified
    // definitions state (SPEC.md MEM-059); empty outside a profile.
    DerivedResourceContracts resource_contracts;
};

[[nodiscard]] ProfileInputs profile_inputs_of(const obligations::Program& program,
                                              const std::vector<obligations::ObligationResult>& results,
                                              const obligations::TrustClosure& closure, const vir::Module& module,
                                              const clangbridge::TranslationUnit& unit);

} // namespace cppl::driver::detail
