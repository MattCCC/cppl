#include "law_exchange.hpp"

#include "cppl/artifact/interface.hpp"
#include "cppl/artifact/portable.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/source/digest.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

namespace {

// What the evidence of a law says it is evidence of.
constexpr std::string_view kLawOrigin = "law";

// The identity of what a law states: its proposition and every definition that
// depends on, by name and content, whatever numbers this unit gave them.
std::optional<source::Digest> statement_of(const kernel::Context& context, const kernel::Proposition& goal) {
    const std::optional<std::string> question = artifact::portable_question(context, goal);
    return question.has_value() ? std::optional(source::hash_bytes(*question)) : std::nullopt;
}

} // namespace

std::vector<artifact::LawRecord> exported_laws(const obligations::Program& program,
                                               const std::vector<obligations::ObligationResult>& results,
                                               const std::vector<std::optional<kernel::ProofTerm>>& accepted) {
    std::vector<artifact::LawRecord> laws;
    for (std::size_t index = 0; index < results.size() && index < accepted.size(); ++index) {
        const obligations::ObligationResult& result = results[index];
        const obligations::Obligation& law = result.obligation;
        const std::optional<kernel::ProofTerm>& proof = accepted[index];
        if (law.origin != obligations::Origin::LawProposition || !result.verdict.is_proven() ||
            !result.verdict.premises().empty() || !proof.has_value() || result.strategy == "definitional-equality") {
            continue;
        }
        const std::optional<source::Digest> statement = statement_of(program.context, law.goal);
        if (!statement.has_value()) {
            continue;
        }
        // How the proof was found is this unit's to say, not the next one's.
        std::optional<std::string> evidence = artifact::write_portable(
            program.context, law.goal,
            artifact::PortableEvidence{statement->to_hex(), std::string(kLawOrigin), law.subject, {}, {}, *proof});
        if (evidence.has_value()) {
            artifact::record_law(laws, artifact::LawRecord{*statement, law.subject, std::move(*evidence)});
        }
    }
    return laws;
}

ImportedLaws::ImportedLaws(const std::vector<obligations::ImportedLaw>& laws) {
    for (const obligations::ImportedLaw& law : laws) {
        laws_.emplace(law.record.statement.to_hex(), law);
    }
}

std::vector<automation::Evidence> ImportedLaws::candidates(const kernel::Context& context,
                                                           const kernel::Proposition& goal) const {
    std::vector<automation::Evidence> offered;
    const std::optional<source::Digest> statement = statement_of(context, goal);
    if (!statement.has_value()) {
        return offered;
    }
    const std::string identity = statement->to_hex();
    const auto [first, last] = laws_.equal_range(identity);
    for (auto found = first; found != last; ++found) {
        const artifact::LawRecord& record = found->second.record;
        auto evidence = artifact::read_portable(record.evidence, context, goal);
        // Evidence of something else, or resting on a premise, is none.
        if (!evidence.has_value() || evidence->id != identity || evidence->origin != kLawOrigin ||
            evidence->subject != record.name || !evidence->strategy.empty() || !evidence->premises.empty()) {
            continue;
        }
        offered.push_back(automation::Evidence{
            std::move(evidence->proof), "evidence recorded in '" + artifact::displayed(found->second.origin) + "'"});
    }
    return offered;
}

} // namespace cppl::driver::detail
