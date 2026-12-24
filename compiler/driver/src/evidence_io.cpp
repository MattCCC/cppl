#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/replay_inventory.hpp"
#include "cppl/driver/record.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/vir/ids.hpp"

#include <cstddef>
#include <cstdlib>
#include <expected>
#include <filesystem>
#include <map>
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
    // NOLINTNEXTLINE(concurrency-mt-unsafe): nothing in this program writes the environment.
    const char* value = std::getenv("CPPL_REPLAY_BUILD_INVENTORY");
    return value != nullptr && std::string_view(value) == "1";
}

bool replay_erasure_requested() {
    // NOLINTNEXTLINE(concurrency-mt-unsafe): nothing in this program writes the environment.
    const char* value = std::getenv("CPPL_REPLAY_BUILD_ERASURE");
    return value != nullptr && std::string_view(value) == "1";
}

std::string empty_replay_inventory() {
    return artifact::replay_inventory(no_evidence());
}

// Compare the actual ordered premise identities, not merely their printed
// names or their propositions. A relative verdict is not a source of claims.
static bool same_premises(const std::vector<obligations::TrustedPremise>& a,
                          const std::vector<obligations::TrustedPremise>& b) {
    if (a.size() != b.size())
        return false;
    for (std::size_t i = 0; i < a.size(); ++i) {
        if (a[i].law != b[i].law || a[i].name != b[i].name || a[i].identity != b[i].identity ||
            a[i].location != b[i].location || a[i].proposition != b[i].proposition || a[i].direct != b[i].direct)
            return false;
    }
    return true;
}

static bool same_uses(const std::vector<obligations::ProofUse>& a, const std::vector<obligations::ProofUse>& b) {
    if (a.size() != b.size())
        return false;
    for (std::size_t i = 0; i < a.size(); ++i) {
        if (a[i].name != b[i].name || a[i].location != b[i].location || a[i].law != b[i].law)
            return false;
    }
    return true;
}

// The resolved LawId alone does not identify a trusted proposition. Bind
// every premise to the actual declaration, including its full digest and
// source location. Duplicate trusted declarations are ambiguous, not a way
// to select a different premise with the same resolved ID.
class TrustedDeclarations {
  public:
    explicit TrustedDeclarations(const obligations::Program& program) {
        for (const auto& obligation : program.obligations) {
            if (!obligation.trusted)
                continue;
            const auto law = obligations::explicit_assumption(obligation);
            if (!law || !laws_.emplace(*law, &obligation).second)
                valid_ = false;
        }
    }
    [[nodiscard]] bool valid() const noexcept {
        return valid_;
    }
    [[nodiscard]] bool admits(const std::vector<obligations::TrustedPremise>& premises) const {
        if (!valid_)
            return false;
        for (const auto& premise : premises) {
            const auto found = laws_.find(premise.law);
            if (found == laws_.end())
                return false;
            const auto& law = *found->second;
            if (premise.name != law.subject || premise.identity != law.id || premise.location != law.range.begin ||
                premise.proposition != law.goal)
                return false;
        }
        return true;
    }

  private:
    std::map<vir::LawId, const obligations::Obligation*> laws_;
    bool valid_ = true;
};

// Independently derive the proof authority and the premises it can use from
// the generated program. In particular, automation cannot introduce trusted
// premises, and neither a written proof nor evidence another unit recorded can
// silently be replaced.
struct ClaimAuthority {
    const kernel::ProofTerm* written = nullptr;
    const std::vector<obligations::TrustedPremise>* premises = nullptr;
};

static std::expected<ClaimAuthority, std::string> claim_authority(const obligations::Program& program,
                                                                  const obligations::Obligation& goal) {
    static const std::vector<obligations::TrustedPremise> none;
    const auto* written = program.proof_for(goal);
    if (goal.trusted) {
        if (written || goal.evidence || goal.refusal || !goal.assumptions.empty())
            return std::unexpected("trusted obligation has incompatible proof authority");
        return ClaimAuthority{nullptr, &none};
    }
    if (goal.refusal || (!written && program.proof_refused(goal)))
        return std::unexpected("a refused written proof cannot be published");
    if (goal.evidence)
        return ClaimAuthority{&*goal.evidence, &goal.assumptions};
    if (written)
        return ClaimAuthority{&written->term, &written->assumptions};
    if (const auto* recorded = program.recorded_law(goal); recorded != nullptr && goal.assumptions.empty())
        return ClaimAuthority{&recorded->term, &recorded->assumptions};
    if (!goal.assumptions.empty() || goal.origin == obligations::Origin::ImpossiblePath ||
        goal.origin == obligations::Origin::OmittedCase)
        return std::unexpected("obligation requires written evidence");
    return ClaimAuthority{nullptr, &none};
}

// Display IDs are truncated; never use them to authenticate the association
// between an obligation and the verification result produced for it.
static bool same_generated_obligation(const obligations::Obligation& a, const obligations::Obligation& b) {
    return a.id == b.id && a.goal == b.goal && a.origin == b.origin && a.subject == b.subject && a.range == b.range &&
           a.law == b.law && a.proof == b.proof && a.trusted == b.trusted && a.evidence == b.evidence &&
           same_premises(a.assumptions, b.assumptions) && same_uses(a.uses, b.uses) && a.refusal == b.refusal &&
           a.explanation == b.explanation && a.binder_names == b.binder_names && a.binder_causes == b.binder_causes &&
           a.schema == b.schema && a.local_schema == b.local_schema && a.schema_origin == b.schema_origin;
}

std::expected<std::string, std::string> record_replay_inventory(
    const obligations::Program& program, const std::vector<obligations::ObligationResult>& results) {
    if (program.obligations.size() != results.size())
        return std::unexpected("the inventory does not match the generated obligation count");
    const TrustedDeclarations declarations(program);
    if (!declarations.valid())
        return std::unexpected("ambiguous trusted law declarations");
    auto context = no_evidence();
    context.definitions = program.context.definitions();
    artifact::ReplayInventory inventory(context);
    for (std::size_t i = 0; i < program.obligations.size(); ++i) {
        const auto& goal = program.obligations[i];
        const auto& result = results[i];
        if (!same_generated_obligation(goal, result.obligation) || goal.trusted != result.verdict.is_trusted() ||
            (!goal.trusted && !result.verdict.is_proven()))
            return std::unexpected("the inventory encountered an unresolved or substituted obligation");
        auto authority = claim_authority(program, goal);
        if (!authority || !declarations.admits(*authority->premises) ||
            !same_premises(*authority->premises, result.verdict.premises()))
            return std::unexpected("the inventory verdict differs from the generated proof authority");
        artifact::EvidenceObligation entry;
        entry.id = goal.schema.empty() ? goal.id.text() : artifact::schema_id(goal.schema, goal.id.digest.to_hex());
        entry.origin = obligations::describe(goal.origin);
        entry.subject = goal.subject;
        entry.location = {goal.range.begin.file, goal.range.begin.line, goal.range.begin.column};
        entry.goal = goal.goal;
        entry.schema = goal.schema;
        for (const auto& premise : *authority->premises)
            entry.premises.push_back({premise.name, premise.proposition});
        inventory.append(std::move(entry), goal.trusted);
    }
    // These have no generated obligation. Their actual check already ran in
    // generation; enumerate them separately from the evidence recorder.
    for (const auto& written : program.proofs) {
        if (!written.law || written.closes_law)
            continue;
        if (!declarations.admits(written.assumptions))
            return std::unexpected("written proof names an undeclared or substituted trusted premise");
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
    std::vector<std::optional<kernel::ProofTerm>> accepted) {
    if (accepted.size() != results.size() || results.size() != program.obligations.size()) {
        return std::unexpected(std::string("the accepted evidence does not match the verified obligations"));
    }
    const TrustedDeclarations declarations(program);
    if (!declarations.valid())
        return std::unexpected("ambiguous trusted law declarations");
    artifact::EvidenceDocument document = no_evidence();
    document.definitions = program.context.definitions();
    document.obligations.reserve(results.size());
    for (std::size_t index = 0; index < results.size(); ++index) {
        const obligations::ObligationResult& result = results[index];
        const obligations::Obligation& obligation = result.obligation;
        const auto& expected = program.obligations[index];
        if (!same_generated_obligation(obligation, expected) || result.verdict.is_trusted() != expected.trusted ||
            (result.verdict.is_trusted() && accepted[index].has_value())) {
            return std::unexpected(std::string("the evidence result does not match the generated obligation"));
        }
        auto authority = claim_authority(program, expected);
        if (!authority || !declarations.admits(*authority->premises) ||
            !same_premises(*authority->premises, result.verdict.premises()))
            return std::unexpected("the evidence verdict differs from the generated proof authority");
        artifact::EvidenceObligation recorded;
        const std::optional<kernel::ProofTerm>& accepted_proof = accepted[index];
        if (result.verdict.is_proven() && accepted_proof.has_value()) {
            const kernel::ProofTerm& proof = *accepted_proof;
            if (authority->written && *authority->written != proof)
                return std::unexpected("the emitted proof differs from the written evidence");
            // Recheck the exact proof that will be serialized in the final
            // context. A verdict alone cannot authenticate a substituted proof.
            const auto checked =
                kernel::check(program.context, obligations::relative_to(*authority->premises, expected.goal), proof,
                              kernel::CoreLimits{});
            if (!checked || !checked->matches_context(program.context))
                return std::unexpected("the emitted proof is not accepted in the final context");
            recorded.proof = std::move(accepted[index]);
            for (const obligations::TrustedPremise& premise : *authority->premises) {
                recorded.premises.push_back(artifact::EvidencePremise{premise.name, premise.proposition});
            }
        } else if (!result.verdict.is_trusted()) {
            return std::unexpected("obligation " + obligation.id.text() + " is " +
                                   obligations::describe(result.verdict.status()) +
                                   " and has no evidence the kernel accepted");
        }
        recorded.id = obligation.schema.empty() ? obligation.id.text()
                                                : artifact::schema_id(obligation.schema, obligation.id.digest.to_hex());
        recorded.origin = obligations::describe(obligation.origin);
        recorded.subject = obligation.subject;
        recorded.location = artifact::EvidenceLocation{obligation.range.begin.file, obligation.range.begin.line,
                                                       obligation.range.begin.column};
        recorded.strategy = result.strategy;
        recorded.goal = obligation.goal;
        recorded.schema = obligation.schema;
        document.obligations.push_back(std::move(recorded));
    }
    // A proof of one law instance has no obligation of its own: the kernel
    // checked it where it was lowered, and the trust report counts it as a
    // claim, so its evidence is rechecked like an obligation's.
    for (const obligations::WrittenProof& written : program.proofs) {
        if (!written.law.has_value() || written.closes_law) {
            continue;
        }
        if (!declarations.admits(written.assumptions))
            return std::unexpected("written proof names an undeclared or substituted trusted premise");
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
        const auto checked = kernel::check(program.context, obligations::relative_to(written.assumptions, written.goal),
                                           written.term, kernel::CoreLimits{});
        if (!checked || !checked->matches_context(program.context))
            return std::unexpected("the emitted written proof is not accepted in the final context");
        recorded.proof = written.term;
        document.obligations.push_back(std::move(recorded));
    }
    return document;
}

std::expected<void, std::string> recheck_recorded_evidence(const artifact::EvidenceDocument& document) {
    const auto replayed = artifact::recheck(document);
    if (replayed.refused) {
        return std::unexpected(*replayed.refused);
    }
    if (replayed.obligations.size() != document.obligations.size()) {
        return std::unexpected("the independent logical recheck did not cover the complete evidence document");
    }
    for (std::size_t index = 0; index < document.obligations.size(); ++index) {
        const auto& entry = document.obligations[index];
        const auto& result = replayed.obligations[index];
        const auto expected = !entry.proof             ? artifact::RecheckStatus::Trusted
                              : entry.premises.empty() ? artifact::RecheckStatus::Proven
                                                       : artifact::RecheckStatus::ProvenRelative;
        if (result.status != expected) {
            return std::unexpected("logical evidence " + entry.id +
                                   " did not reproduce its expected judgment: " + result.detail);
        }
    }
    return {};
}

void withdraw_evidence(const std::string& path) {
    std::error_code ignored;
    std::filesystem::remove(path, ignored);
    if (replay_inventory_requested())
        std::filesystem::remove(path + ".inventory", ignored);
    if (replay_erasure_requested()) {
        std::filesystem::remove(path + ".erasure", ignored);
        std::filesystem::remove(path + ".source", ignored);
    }
}

} // namespace cppl::driver::detail
