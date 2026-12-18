#pragma once

#include "cppl/artifact/evidence.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"

#include <expected>
#include <optional>
#include <string>
#include <vector>

namespace cppl::driver::detail {

struct PipelineRequest;
struct PipelineOutcome;

// The evidence of what verification established, from `program` and its
// `results` with the proof term `accepted` holds for each PROVEN one
// (automation::verify): the kernel's definitions, and every proven or trusted
// obligation. Refused when any result is neither, or a proven one has no proof:
// a document never claims what the kernel did not accept. The caller can
// transfer ownership of the trees after their last use by verification.
[[nodiscard]] std::expected<artifact::EvidenceDocument, std::string> record_evidence(
    const obligations::Program& program, const std::vector<obligations::ObligationResult>& results,
    std::vector<std::optional<kernel::ProofTerm>> accepted);

// Rebuild the logical context and independently check the complete evidence
// document. Explicit assumptions remain assumptions, and a relative proof
// cannot be promoted to an unconditional proof by serialization or replay.
[[nodiscard]] std::expected<void, std::string> recheck_recorded_evidence(const artifact::EvidenceDocument& document);

// An internal opt-in build capture, separate from the proof serializer.
[[nodiscard]] bool replay_inventory_requested();
[[nodiscard]] bool replay_erasure_requested();
[[nodiscard]] std::string capture_erasure_source(const std::string& path, const frontend::TokenStream& stream,
                                                 const frontend::Syntax& syntax);
[[nodiscard]] bool capture_erased_ast(clangbridge::ParseRequest parse, const frontend::Projection& projection,
                                      const frontend::Syntax& syntax, PipelineOutcome& outcome);
[[nodiscard]] bool record_erasure(const PipelineRequest& request, const PipelineOutcome& outcome);
[[nodiscard]] std::string empty_replay_inventory();
[[nodiscard]] std::expected<std::string, std::string> record_replay_inventory(
    const obligations::Program& program, const std::vector<obligations::ObligationResult>& results);

// The evidence of a unit with nothing to verify: no definition, no obligation.
[[nodiscard]] artifact::EvidenceDocument no_evidence();

// Removes the evidence an earlier compile left at `path`, so a unit that is
// not verified this time leaves none behind claiming it was.
void withdraw_evidence(const std::string& path);

} // namespace cppl::driver::detail
