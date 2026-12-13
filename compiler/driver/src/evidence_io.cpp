#include "evidence_io.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"

#include <cstddef>
#include <expected>
#include <filesystem>
#include <optional>
#include <string>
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
}

} // namespace cppl::driver::detail
