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
#include "cppl/source/location.hpp"
#include "law_evidence.hpp"

#include <algorithm>
#include <cstddef>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::obligations {
namespace {

// A law that an interface may record. Without evidence it is one that no reader
// would accept the evidence of.
struct Recordable {
    artifact::LawRecord record;
    source::SourceLocation location{};
    // It stands in the source file of the unit, not in a header.
    bool own = false;
    // The claims that the certificate of a mathematical law names, by their
    // places among those that may be recorded.
    std::vector<std::size_t> needs{};
    // A later claim of the same law names this one: it is a step of the proof.
    bool step = false;
};

// Finds the claims that `certificate`, the one of the law at `place`, names
// among `laws`, where `claims` has their identities.
void name_claims(std::vector<Recordable>& laws, std::size_t place, std::string_view certificate,
                 const std::map<std::string, std::size_t>& claims) {
    const auto read = artifact::decode_schema(certificate);
    if (!read) {
        return;
    }
    Recordable& claim = laws[place];
    for (const artifact::NamedClaim& named : artifact::named_claims(*read)) {
        if (const auto known = claims.find(named.identity); known != claims.end()) {
            claim.needs.push_back(known->second);
            laws[known->second].step |= laws[known->second].record.name == claim.record.name;
        }
    }
}

// SPEC: SCHEMA-100, TU-004
// What an interface records is bounded. The laws of the unit's own file come
// first, since no other unit has them with their proofs, as every unit that
// includes a header has its laws. A mathematical law is recorded with the
// claims that its proof names or not at all: no other unit could use it.
ExportedLaws selected(const std::vector<Recordable>& laws) {
    ExportedLaws exported;
    std::vector<bool> taken(laws.size());
    const auto take = [&](std::size_t law) {
        std::vector<const artifact::LawRecord*> group;
        std::vector<std::size_t> open{law};
        std::vector<bool> seen(taken);
        while (!open.empty()) {
            const std::size_t next = open.back();
            open.pop_back();
            if (seen[next]) {
                continue;
            }
            seen[next] = true;
            group.push_back(&laws[next].record);
            open.insert(open.end(), laws[next].needs.begin(), laws[next].needs.end());
        }
        if (artifact::record_laws(exported.recorded, group)) {
            taken = std::move(seen);
        } else {
            exported.omitted.push_back({laws[law].record.name, laws[law].location, laws[law].own});
        }
    };
    for (const bool own : {true, false}) {
        for (std::size_t law = 0; law < laws.size(); ++law) {
            if (laws[law].own == own && !laws[law].step && !taken[law]) {
                take(law);
            }
        }
    }
    return exported;
}

} // namespace

ExportedLaws exported_laws(const Program& program, const std::vector<ObligationResult>& results,
                           const std::vector<std::optional<kernel::ProofTerm>>& accepted, std::string_view unit) {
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
        const source::SourceLocation& at = law.range.begin;
        const bool own = at.file == unit;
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
                laws.push_back({{law.id.digest, law.subject, artifact::write_evidence(candidate)}, at, own});
                name_claims(laws, laws.size() - 1, law.schema, claims);
                claims.emplace(law.id.digest.to_hex(), laws.size() - 1);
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
        laws.push_back({{*statement, law.subject, std::move(evidence).value_or(std::string{})}, at, own});
    }
    return selected(laws);
}

ExportedLaws joined_laws(const std::vector<const artifact::Interface*>& units) {
    std::vector<Recordable> laws;
    std::map<std::string, std::size_t> claims;
    for (const artifact::Interface* unit : units) {
        for (const artifact::LawRecord& law : unit->laws) {
            if (claims.emplace(law.statement.to_hex(), laws.size()).second) {
                laws.push_back({law});
            }
        }
    }
    for (std::size_t law = 0; law < laws.size(); ++law) {
        const auto document = artifact::read_evidence(laws[law].record.evidence);
        if (document && document->obligations.size() == 1) {
            name_claims(laws, law, document->obligations.front().schema, claims);
        }
    }
    ExportedLaws joined = selected(laws);
    std::set<std::string_view> held;
    for (const artifact::LawRecord& law : joined.recorded) {
        held.insert(law.name);
    }
    for (const artifact::Interface* unit : units) {
        for (const std::string& name : unit->omitted) {
            if (!held.contains(name)) {
                joined.omitted.push_back({name});
            }
        }
    }
    return joined;
}

void record_exported(artifact::Interface& recorded, ExportedLaws laws) {
    recorded.laws = std::move(laws.recorded);
    for (LeftOutLaw& law : laws.omitted) {
        recorded.omitted.push_back(std::move(law.name));
    }
}

std::string omitted_law(const Imports& imports, std::string_view name) {
    const auto omitted = std::ranges::find(imports.omitted, name, &OmittedLaw::name);
    if (omitted == imports.omitted.end()) {
        return {};
    }
    return "'" + artifact::displayed(omitted->origin) + "' leaves out the law '" + std::string(name) +
           "': " + artifact::law_bounds();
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
        return omitted_law(imports, name);
    }
    return "'" + artifact::displayed(claim->origin) + "' holds a claim of a mathematical law '" + std::string(name) +
           "', but this law states something else or is read as C++. A law that names a premise or states its "
           "conclusion through an @def is a mathematical one (SPEC.md SCHEMA-008, SCHEMA-100)";
}

} // namespace cppl::obligations
