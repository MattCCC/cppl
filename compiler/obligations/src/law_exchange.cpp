#include "cppl/obligations/law_exchange.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/interface.hpp"
#include "cppl/artifact/portable.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/source/digest.hpp"
#include "law_evidence.hpp"

#include <cstddef>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::obligations {
namespace {

// A law that the unit may record.
struct Recordable {
    artifact::LawRecord record;
    // It stands in the source file of the unit, not in a header.
    bool own = false;
    // The claims that the certificate of a mathematical law names, by their
    // places among those that may be recorded.
    std::vector<std::size_t> needs{};
    // A later claim of the same law names this one: it is a step of the proof.
    bool step = false;
};

// SPEC: SCHEMA-100, TU-004
// What an interface records is bounded. The laws of the unit's own file come
// first, since no other unit has them with their proofs, as every unit that
// includes a header has its laws. A mathematical law is recorded with the
// claims that its proof names or not at all: no other unit could use it.
std::vector<artifact::LawRecord> selected(std::vector<Recordable> laws) {
    std::vector<artifact::LawRecord> recorded;
    std::vector<bool> taken(laws.size());
    std::size_t held = 0;
    const auto take = [&](std::size_t law) {
        std::vector<std::size_t> group;
        std::vector<std::size_t> open{law};
        std::vector<bool> seen(taken);
        std::size_t size = 0;
        while (!open.empty()) {
            const std::size_t next = open.back();
            open.pop_back();
            if (seen[next]) {
                continue;
            }
            seen[next] = true;
            group.push_back(next);
            size += laws[next].record.evidence.size();
            open.insert(open.end(), laws[next].needs.begin(), laws[next].needs.end());
        }
        if (held + size > artifact::kMaxLawEvidenceBytes || recorded.size() + group.size() > artifact::kMaxLaws) {
            return;
        }
        for (const std::size_t next : group) {
            if (artifact::record_law(recorded, std::move(laws[next].record))) {
                held += recorded.back().evidence.size();
            }
        }
        taken = std::move(seen);
    };
    for (const bool own : {true, false}) {
        for (std::size_t law = 0; law < laws.size(); ++law) {
            if (laws[law].own == own && !laws[law].step && !taken[law]) {
                take(law);
            }
        }
    }
    return recorded;
}

} // namespace

std::vector<artifact::LawRecord> exported_laws(const Program& program, const std::vector<ObligationResult>& results,
                                               const std::vector<std::optional<kernel::ProofTerm>>& accepted,
                                               std::string_view unit) {
    std::vector<Recordable> laws;
    std::map<std::string, std::size_t> claims;
    for (std::size_t index = 0; index < results.size() && index < accepted.size(); ++index) {
        const ObligationResult& result = results[index];
        const Obligation& law = result.obligation;
        const std::optional<kernel::ProofTerm>& proof = accepted[index];
        if (law.origin != Origin::LawProposition || !result.verdict.is_proven() || !proof.has_value() ||
            law.local_schema || (law.schema.empty() && result.strategy == "definitional-equality")) {
            continue;
        }
        const bool own = law.range.begin.file == unit;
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
                                                 proof,
                                                 law.schema});
                auto bytes = artifact::write_evidence(candidate);
                if (!bytes.empty()) {
                    Recordable claim{{law.id.digest, law.subject, std::move(bytes)}, own};
                    if (const auto certificate = artifact::decode_schema(law.schema)) {
                        for (const artifact::NamedClaim& named : artifact::named_claims(*certificate)) {
                            if (const auto known = claims.find(named.identity); known != claims.end()) {
                                claim.needs.push_back(known->second);
                                laws[known->second].step |= laws[known->second].record.name == law.subject;
                            }
                        }
                    }
                    claims.emplace(law.id.digest.to_hex(), laws.size());
                    laws.push_back(std::move(claim));
                }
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
            laws.push_back({artifact::LawRecord{*statement, law.subject, std::move(*evidence)}, own});
        }
    }
    return selected(std::move(laws));
}

std::string untaken_claim(const Imports& imports, std::string_view name) {
    const ImportedLaw* claim = nullptr;
    for (const ImportedLaw& law : imports.laws) {
        if (law.record.name != name) {
            continue;
        }
        const auto document = artifact::read_evidence(law.record.evidence);
        if (!document || document->obligations.size() != 1 || document->obligations.front().schema.empty() ||
            artifact::scalar_theorem(document->obligations.front().schema)) {
            return {};
        }
        claim = &law;
    }
    if (claim == nullptr) {
        return {};
    }
    return "'" + artifact::displayed(claim->origin) + "' holds a claim of a mathematical law '" + std::string(name) +
           "', but this law states something else or is read as C++. A law that names a premise or states its "
           "conclusion through an @def is a mathematical one (SPEC.md SCHEMA-008, SCHEMA-100)";
}

} // namespace cppl::obligations
