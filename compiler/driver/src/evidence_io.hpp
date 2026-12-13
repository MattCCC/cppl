#pragma once

#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"

#include <expected>
#include <optional>
#include <string>
#include <vector>

namespace cppl::driver::detail {

// The evidence of what verification established, from `program` and its
// `results` with the proof term `accepted` holds for each PROVEN one
// (automation::verify): the kernel's definitions, and every proven or trusted
// obligation. Refused when any result is neither, or a proven one has no proof:
// a document never claims what the kernel did not accept.
[[nodiscard]] std::expected<artifact::EvidenceDocument, std::string> record_evidence(
    const obligations::Program& program, const std::vector<obligations::ObligationResult>& results,
    const std::vector<std::optional<kernel::ProofTerm>>& accepted);

// An internal opt-in build capture, separate from the proof serializer.
[[nodiscard]] bool replay_inventory_requested();
[[nodiscard]] std::string empty_replay_inventory();
[[nodiscard]] std::expected<std::string, std::string> record_replay_inventory(
    const obligations::Program& program, const std::vector<obligations::ObligationResult>& results);

// The evidence of a unit with nothing to verify: no definition, no obligation.
[[nodiscard]] artifact::EvidenceDocument no_evidence();

// Removes the evidence an earlier compile left at `path`, so a unit that is
// not verified this time leaves none behind claiming it was.
void withdraw_evidence(const std::string& path);

} // namespace cppl::driver::detail
