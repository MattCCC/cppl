#include "evidence_io.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/replay_inventory.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"

#include <cstddef>
#include <cstdlib>
#include <expected>
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

artifact::EvidenceDocument no_evidence() {
    artifact::EvidenceDocument document;
    document.kernel = std::string(kernel::kKernelVersion);
    document.core = std::string(kernel::kFormalCoreVersion);
    return document;
}

bool replay_inventory_requested() {
    const char* value = std::getenv("CPPL_REPLAY_BUILD_INVENTORY");
    return value != nullptr && std::string_view(value) == "1";
}

std::string empty_replay_inventory() {
    return artifact::replay_inventory(no_evidence());
}

std::expected<std::string, std::string> record_replay_inventory(
    const obligations::Program& program, const std::vector<obligations::ObligationResult>& results) {
    if (program.obligations.size() != results.size())
        return std::unexpected("the inventory does not match the generated obligation count");
    auto context = no_evidence();
    context.definitions = program.context.definitions();
    artifact::ReplayInventory inventory(context);
    for (std::size_t i = 0; i < program.obligations.size(); ++i) {
        const auto& goal = program.obligations[i];
        const auto& result = results[i];
        if (goal.id.text() != result.obligation.id.text() || !(goal.goal == result.obligation.goal) ||
            goal.trusted != result.verdict.is_trusted() || (!goal.trusted && !result.verdict.is_proven()))
            return std::unexpected("the inventory encountered an unresolved or substituted obligation");
        artifact::EvidenceObligation entry;
        entry.id = goal.id.text();
        entry.origin = obligations::describe(goal.origin);
        entry.subject = goal.subject;
        entry.location = {goal.range.begin.file, goal.range.begin.line, goal.range.begin.column};
        entry.goal = goal.goal;
        for (const auto& premise : result.verdict.premises())
            entry.premises.push_back({premise.name, premise.proposition});
        inventory.append(std::move(entry), goal.trusted);
    }
    // These have no generated obligation. Their actual check already ran in
    // generation; enumerate them separately from the evidence recorder.
    for (const auto& written : program.proofs) {
        if (!written.law || written.closes_law)
            continue;
        artifact::EvidenceObligation entry;
        entry.id = "proof:" + written.name;
        entry.origin = "proof of a law instance";
        entry.subject = written.name;
        entry.location = {written.range.begin.file, written.range.begin.line, written.range.begin.column};
        entry.goal = written.goal;
        for (const auto& premise : written.assumptions)
            entry.premises.push_back({premise.name, premise.proposition});
        inventory.append(std::move(entry), false);
    }
    return inventory.text();
}

std::expected<artifact::EvidenceDocument, std::string> record_evidence(
    const obligations::Program& program, const std::vector<obligations::ObligationResult>& results,
    const std::vector<std::optional<kernel::ProofTerm>>& accepted) {
    if (accepted.size() != results.size() || results.size() != program.obligations.size()) {
        return std::unexpected(std::string("the accepted evidence does not match the verified obligations"));
    }
    artifact::EvidenceDocument document = no_evidence();
    document.definitions = program.context.definitions();
    document.obligations.reserve(results.size());
    for (std::size_t index = 0; index < results.size(); ++index) {
        const obligations::ObligationResult& result = results[index];
        const obligations::Obligation& obligation = result.obligation;
        const auto& expected = program.obligations[index];
        if (obligation.id.text() != expected.id.text() || !(obligation.goal == expected.goal) ||
            obligation.origin != expected.origin || obligation.subject != expected.subject ||
            result.verdict.is_trusted() != expected.trusted ||
            (result.verdict.is_trusted() && accepted[index].has_value())) {
            return std::unexpected(std::string("the evidence result does not match the generated obligation"));
        }
        artifact::EvidenceObligation recorded;
        if (result.verdict.is_proven() && accepted[index].has_value()) {
            recorded.proof = accepted[index];
            for (const obligations::TrustedPremise& premise : result.verdict.premises()) {
                recorded.premises.push_back(artifact::EvidencePremise{premise.name, premise.proposition});
            }
        } else if (!result.verdict.is_trusted()) {
            return std::unexpected("obligation " + obligation.id.text() + " is " +
                                   obligations::describe(result.verdict.status()) +
                                   " and has no evidence the kernel accepted");
        }
        recorded.id = obligation.id.text();
        recorded.origin = obligations::describe(obligation.origin);
        recorded.subject = obligation.subject;
        recorded.location = artifact::EvidenceLocation{obligation.range.begin.file, obligation.range.begin.line,
                                                       obligation.range.begin.column};
        recorded.strategy = result.strategy;
        recorded.goal = obligation.goal;
        document.obligations.push_back(std::move(recorded));
    }
    // A proof of one law instance has no obligation of its own: the kernel
    // checked it where it was lowered, and the trust report counts it as a
    // claim, so its evidence is rechecked like an obligation's.
    for (const obligations::WrittenProof& written : program.proofs) {
        if (!written.law.has_value() || written.closes_law) {
            continue;
        }
        artifact::EvidenceObligation recorded;
        recorded.id = "proof:" + written.name;
        recorded.origin = "proof of a law instance";
        recorded.subject = written.name;
        recorded.location =
            artifact::EvidenceLocation{written.range.begin.file, written.range.begin.line, written.range.begin.column};
        recorded.strategy = "written proof '" + written.name + "'";
        recorded.goal = written.goal;
        for (const obligations::TrustedPremise& premise : written.assumptions) {
            recorded.premises.push_back(artifact::EvidencePremise{premise.name, premise.proposition});
        }
        recorded.proof = written.term;
        document.obligations.push_back(std::move(recorded));
    }
    return document;
}

void withdraw_evidence(const std::string& path) {
    std::error_code ignored;
    std::filesystem::remove(path, ignored);
    if (replay_inventory_requested())
        std::filesystem::remove(path + ".inventory", ignored);
}

} // namespace cppl::driver::detail
