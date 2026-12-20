#include "cppl/obligations/law_exchange.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/interface.hpp"
#include "cppl/artifact/portable.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/source/digest.hpp"
#include "law_evidence.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::obligations {

std::vector<artifact::LawRecord> exported_laws(const Program& program, const std::vector<ObligationResult>& results,
                                               const std::vector<std::optional<kernel::ProofTerm>>& accepted) {
    std::vector<artifact::LawRecord> laws;
    for (std::size_t index = 0; index < results.size() && index < accepted.size(); ++index) {
        const ObligationResult& result = results[index];
        const Obligation& law = result.obligation;
        const std::optional<kernel::ProofTerm>& proof = accepted[index];
        if (law.origin != Origin::LawProposition || !result.verdict.is_proven() || !proof.has_value() ||
            law.local_schema || (law.schema.empty() && result.strategy == "definitional-equality")) {
            continue;
        }
        if (!law.schema.empty()) {
            // A candidate for the identical local declaration. Edges must
            // resolve against the consumer's independently checked prefix.
            // SCHEMA-012. The consumer must prove all four side conditions locally.
            const bool candidate_ready =
                law.schema.starts_with("schema1 (scalar ")
                    ? artifact::scalar_theorem(law.schema)
                    : law.schema.starts_with("schema1 (numeric ") || artifact::uniform_schema_proof(law.goal, *proof);
            if (result.verdict.premises().empty() && law.assumptions.empty() && candidate_ready) {
                artifact::EvidenceDocument candidate;
                candidate.kernel = kernel::kKernelVersion;
                candidate.core = kernel::kFormalCoreVersion;
                candidate.obligations.push_back({artifact::schema_id(law.schema, law.id.digest.to_hex()),
                                                 "law proposition",
                                                 law.subject,
                                                 {},
                                                 {},
                                                 law.goal,
                                                 {},
                                                 *proof,
                                                 law.schema});
                auto bytes = artifact::write_evidence(candidate);
                if (!bytes.empty())
                    artifact::record_law(laws, {law.id.digest, law.subject, std::move(bytes)});
            }
            continue;
        }
        const std::optional<source::Digest> statement = detail::generation::stated_identity(program.context, law.goal);
        if (!statement.has_value()) {
            continue;
        }
        // The proof supposes exactly these, the first outermost, and is none of
        // the law without them (SPEC.md TRUSTED-002).
        std::vector<artifact::EvidencePremise> premises;
        premises.reserve(result.verdict.premises().size());
        for (const TrustedPremise& premise : result.verdict.premises()) {
            premises.push_back(artifact::EvidencePremise{premise.name, premise.proposition});
        }
        // How the proof was found is this unit's to say, not the next one's.
        std::optional<std::string> evidence =
            artifact::write_portable(program.context, law.goal,
                                     artifact::PortableEvidence{statement->to_hex(),
                                                                std::string(detail::generation::kLawOrigin),
                                                                law.subject,
                                                                std::move(premises),
                                                                {},
                                                                *proof});
        if (evidence.has_value()) {
            artifact::record_law(laws, artifact::LawRecord{*statement, law.subject, std::move(*evidence)});
        }
    }
    return laws;
}

} // namespace cppl::obligations
