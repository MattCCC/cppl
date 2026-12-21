#pragma once

// How the law coverage of a unit is read off its VIR (cppl/driver/coverage.hpp).
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/driver/coverage.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/vir/module.hpp"

#include <vector>

namespace cppl::driver::detail {

// The coverage of the unit whose VIR is `module`, from the verdicts the kernel
// reached on `program`'s obligations. A law or a proof is PROVEN where its
// obligation is, and a contract or a proof of a law instance where `closure`,
// which the trust report is made from, lists it as a proven claim.
[[nodiscard]] LawCoverage coverage_of(const obligations::Program& program, const vir::Module& module,
                                      const std::vector<obligations::ObligationResult>& results,
                                      const obligations::TrustClosure& closure);

} // namespace cppl::driver::detail
