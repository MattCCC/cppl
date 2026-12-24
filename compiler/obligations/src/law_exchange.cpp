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
#include <deque>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

namespace cppl::obligations {
namespace {

// The claim of one law that an interface may record. Without evidence it is one
// that no reader would accept the evidence of.
struct Recordable {
    artifact::NamedLaw claim;
    source::SourceLocation location{};
    // It stands in the source file of the unit, not in a header.
    bool own = false;
    // The claims that the certificate of a mathematical law names, by their
    // places among those that may be recorded.
    std::vector<std::size_t> needs{};
    // A later claim of the same law names this one: it is a step of the proof.
    bool step = false;
};

// The places of the claims that may be recorded, by identity. Laws whose
// certificates have the same text have one there each.
using Claims = std::multimap<std::string, std::size_t>;

// The claims that a certificate names, or none where it is not to be read.
std::vector<artifact::NamedClaim> named_by(std::string_view certificate) {
    const auto read = artifact::decode_schema(certificate);
    return read ? artifact::named_claims(*read) : std::vector<artifact::NamedClaim>{};
}

// Finds `named`, the claims that the certificate of the law at `place` names,
// among `laws`. Where several laws have such a claim, it is the one of the same
// law, else the first.
void name_claims(std::vector<Recordable>& laws, std::size_t place, const std::vector<artifact::NamedClaim>& named,
                 const Claims& claims) {
    Recordable& law = laws[place];
    for (const artifact::NamedClaim& claim : named) {
        const auto [first, last] = claims.equal_range(claim.identity);
        if (first == last) {
            continue;
        }
        std::size_t needed = first->second;
        for (auto known = first; known != last; ++known) {
            if (laws[known->second].claim.name == law.claim.name) {
                laws[known->second].step = true;
                needed = known->second;
            }
        }
        law.needs.push_back(needed);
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
        std::vector<artifact::NamedLaw> group;
        std::vector<std::size_t> open{law};
        std::vector<bool> seen(taken);
        while (!open.empty()) {
            const std::size_t next = open.back();
            open.pop_back();
            if (seen[next]) {
                continue;
            }
            seen[next] = true;
            group.push_back(laws[next].claim);
            open.insert(open.end(), laws[next].needs.begin(), laws[next].needs.end());
        }
        if (artifact::record_laws(exported.recorded, group)) {
            taken = std::move(seen);
        } else {
            exported.omitted.push_back({std::string(laws[law].claim.name), laws[law].location, laws[law].own});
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

// How many trusted laws the evidence of a record supposes, or more than any does
// where no reader would accept it.
std::size_t supposed_by(const artifact::LawRecord& record) {
    const auto document = artifact::read_evidence(record.evidence);
    return document && document->obligations.size() == 1 ? document->obligations.front().premises.size()
                                                         : std::numeric_limits<std::size_t>::max();
}

// SPEC: SCHEMA-100, TRUSTED-002
// Whether a library keeps `record` rather than `other`, which states the same:
// the one that supposes fewer trusted laws, as a unit prefers it too, then the
// one with less evidence. Where neither tells them apart their text does, so
// that nothing depends on the order in which a command names the units.
bool preferred(const artifact::LawRecord& record, const artifact::LawRecord& other) {
    if (record.evidence == other.evidence) {
        return record.name < other.name;
    }
    const auto rank = [](const artifact::LawRecord& law) {
        return std::tuple(supposed_by(law), law.evidence.size(), std::string_view(law.evidence));
    };
    return rank(record) < rank(other);
}

} // namespace

ExportedLaws exported_laws(const Program& program, const std::vector<ObligationResult>& results,
                           const std::vector<std::optional<kernel::ProofTerm>>& accepted, std::string_view unit) {
    std::vector<Recordable> laws;
    std::deque<artifact::LawRecord> records;
    const auto add = [&](artifact::LawRecord record, const source::SourceLocation& at) {
        const artifact::LawRecord& law = records.emplace_back(std::move(record));
        laws.push_back({{&law, law.name}, at, at.file == unit});
    };
    Claims claims;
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
                                                 proof,
                                                 law.schema});
                add({law.id.digest, law.subject, artifact::write_evidence(candidate)}, law.range.begin);
                name_claims(laws, laws.size() - 1, named_by(law.schema), claims);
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
        add({*statement, law.subject, std::move(evidence).value_or(std::string{})}, law.range.begin);
    }
    ExportedLaws exported = selected(laws);
    for (const Recordable& law : laws) {
        if (law.own) {
            exported.own.emplace_back(law.claim.name);
        }
    }
    return exported;
}

ExportedLaws joined_laws(const std::vector<const artifact::Interface*>& units) {
    std::map<std::string, const artifact::LawRecord*> records;
    // The laws of all units by name and by what they state. They are taken in
    // this order.
    std::set<std::pair<std::string_view, std::string>> named;
    std::set<std::string_view> own;
    // The names of the laws that some unit records with every claim.
    std::set<std::string_view> held;
    for (const artifact::Interface* unit : units) {
        own.insert(unit->own.begin(), unit->own.end());
        const std::set<std::string_view> omitted(unit->omitted.begin(), unit->omitted.end());
        for (const artifact::LawRecord& record : unit->laws) {
            const std::string identity = record.statement.to_hex();
            const auto [kept, first] = records.emplace(identity, &record);
            if (!first && preferred(record, *kept->second)) {
                kept->second = &record;
            }
            const auto add = [&](std::string_view name) {
                named.emplace(name, identity);
                if (!omitted.contains(name)) {
                    held.insert(name);
                }
            };
            add(record.name);
            std::ranges::for_each(record.aliases, add);
        }
    }

    std::vector<Recordable> laws;
    Claims claims;
    for (const auto& [name, identity] : named) {
        claims.emplace(identity, laws.size());
        laws.push_back({{records.at(identity), name}, {}, own.contains(name)});
    }
    for (const auto& [identity, record] : records) {
        const auto document = artifact::read_evidence(record->evidence);
        if (document && document->obligations.size() == 1) {
            const auto needed = named_by(document->obligations.front().schema);
            const auto [first, last] = claims.equal_range(identity);
            for (auto law = first; law != last; ++law) {
                name_claims(laws, law->second, needed, claims);
            }
        }
    }
    ExportedLaws joined = selected(laws);
    for (const artifact::Interface* unit : units) {
        for (const std::string& name : unit->omitted) {
            if (!held.contains(name)) {
                joined.omitted.push_back({name, {}, own.contains(name)});
            }
        }
    }
    std::ranges::sort(joined.omitted, {}, &LeftOutLaw::name);
    const auto repeated = std::ranges::unique(joined.omitted, {}, &LeftOutLaw::name);
    joined.omitted.erase(repeated.begin(), repeated.end());
    joined.own.assign(own.begin(), own.end());
    return joined;
}

void record_exported(artifact::Interface& recorded, ExportedLaws laws) {
    recorded.laws = std::move(laws.recorded);
    recorded.own = std::move(laws.own);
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
        if (!artifact::claim_of(law.record, name)) {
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
