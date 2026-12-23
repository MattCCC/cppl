#pragma once

// Which obligations each claim of a unit stands or falls with, so a report can
// say of a law, a proof or a contract what became of it as a whole.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/artifact/evidence.hpp"
#include "cppl/driver/buffer_compile.hpp"
#include "cppl/driver/trust_report.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/vir/module.hpp"
#include "pipeline.hpp"

#include <optional>
#include <string>
#include <vector>

namespace cppl::driver::detail {

[[nodiscard]] std::optional<std::vector<ProofNode>> proof_graph(const std::string& unit,
                                                                const obligations::Program& program,
                                                                const artifact::EvidenceDocument& checked);

// The claims of `program`, in the order of their first obligations, each with
// its obligations as indices into `results`. A contract is PROVEN only where
// `closure`, which the trust report is made from, lists it as a proven claim.
[[nodiscard]] std::vector<ClaimRecord> claims_of(const obligations::Program& program, const vir::Module& module,
                                                 const std::vector<obligations::ObligationResult>& results,
                                                 const obligations::TrustClosure& closure);

// Sets `outcome.claims` from `claims_of`, and `outcome.coverage` from the same
// verdicts when `request` asks for it (PipelineRequest::record_coverage).
void record_claims(const PipelineRequest& request, const obligations::Program& program, const vir::Module& module,
                   const std::vector<obligations::ObligationResult>& results, PipelineOutcome& outcome);

} // namespace cppl::driver::detail
