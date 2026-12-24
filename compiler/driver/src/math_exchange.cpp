// SPEC: SCHEMA-100, LAW-007, TU-004
// A mathematical Law that this unit states without a proof, where an imported
// interface holds the claims of its proof. They are issued again here: a
// certificate names an earlier claim by its place in the unit and its identity,
// so each is written with those that it has in this one. The reader reduces the
// certificate, the statement that it reads has to be that of the Law, and the
// kernel checks the proof that the interface offers. Nothing else that the
// interface says about a claim counts.
#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/interface.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/law_exchange.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "math_proof_body.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"

#include <algorithm>
#include <cstddef>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::math {
namespace {
using N = artifact::SchemaNode;

// A claim as the unit that proved it issued it.
struct Issued {
    const obligations::ImportedLaw* record{};
    N certificate;
    kernel::Proposition goal;
    kernel::ProofTerm proof;
};

std::string about(const std::string& law, const obligations::ImportedLaw& record, const std::string& finding) {
    return "the claim of '" + law + "' in '" + artifact::displayed(record.origin) + "' " + finding + " (SCHEMA-100)";
}

[[noreturn]] void damaged(const obligations::ImportedLaw& record) {
    throw ProofFailure(about(record.record.name, record, "is damaged"));
}

// The claim of a record, or nothing where the Law was not read as a typed one.
std::optional<Issued> issued(const obligations::ImportedLaw& record) {
    auto doc = artifact::read_evidence(record.record.evidence);
    if (!doc || doc->obligations.size() != 1)
        damaged(record);
    auto& entry = doc->obligations.front();
    if (entry.schema.empty() || artifact::scalar_theorem(entry.schema))
        return {};
    auto certificate = artifact::decode_schema(entry.schema);
    if (!certificate || doc->kernel != kernel::kKernelVersion || doc->core != kernel::kFormalCoreVersion ||
        !doc->definitions.empty() || !entry.premises.empty() || !entry.proof || entry.origin != "law proposition" ||
        entry.subject != record.record.name || certificate_identity(entry.schema) != record.record.statement ||
        entry.id != artifact::schema_id(entry.schema, record.record.statement.to_hex()))
        damaged(record);
    return Issued{&record, std::move(*certificate), std::move(entry.goal), std::move(*entry.proof)};
}

// The claim of a Law and those that its certificate names, issued in this unit.
struct Exchange {
    TypedLaws& laws;
    const std::string& law;
    const source::SourceRange& range;
    std::vector<obligations::Obligation>& obligations;
    // The claims that it names and those that they name, by the place that each
    // had in its own unit. A claim names earlier ones only.
    std::map<std::size_t, Issued> earlier{};
    // The name of each of them in this unit.
    std::map<std::size_t, artifact::NamedClaim> names{};
    // Why the claim cannot be issued here.
    std::string obstacle{};

    bool gather(const Issued& claim) {
        std::vector<const Issued*> open{&claim};
        while (!open.empty()) {
            const auto& last = *open.back();
            open.pop_back();
            for (const auto& [place, identity] : artifact::named_claims(last.certificate)) {
                if (const auto known = earlier.find(place); known != earlier.end()) {
                    if (known->second.record->record.statement.to_hex() != identity)
                        damaged(*last.record);
                    continue;
                }
                const auto record = laws.candidates.find(identity);
                if (record == laws.candidates.end()) {
                    obstacle = "names a claim that no imported interface holds";
                    return false;
                }
                auto found = issued(*record->second);
                if (!found)
                    damaged(*record->second);
                open.push_back(&earlier.emplace(place, std::move(*found)).first->second);
            }
        }
        return true;
    }

    // Where the claim stands in this unit. One that another names is not issued
    // twice. It is named after the Law where the record is a claim of it, and
    // else as the record is.
    std::optional<std::size_t> issue(Issued claim, bool last) {
        if (!artifact::rename_claims(claim.certificate, names))
            damaged(*claim.record);
        obligations::Obligation result;
        result.schema = artifact::encode_schema(claim.certificate);
        result.id = {certificate_identity(result.schema)};
        if (!last)
            for (std::size_t place = 0; place < laws.claims.size(); ++place)
                if (laws.claims[place].identity == result.id.digest.to_hex() && !obligations.at(place).local_schema)
                    return place;
        if (result.schema.empty() || result.schema.size() > laws.available) {
            obstacle = "exceeds the typed Law reduction limit here";
            return {};
        }
        auto reduced = artifact::reduce_schema(result.schema, laws.claims);
        if (!reduced) {
            obstacle = "does not read in this unit: " + reduced.error();
            return {};
        }
        if (reduced->goal != claim.goal ||
            (claim.certificate.tag == "law" && !artifact::uniform_schema_proof(claim.goal, claim.proof)))
            damaged(*claim.record);
        result.subject = artifact::claim_of(claim.record->record, law) ? law : claim.record->record.name;
        result.range = range;
        result.schema_origin = claim.record->origin;
        result.goal = std::move(claim.goal);
        result.evidence = std::move(claim.proof);
        laws.available -= result.schema.size();
        laws.claims.push_back(std::move(*reduced));
        obligations.push_back(std::move(result));
        return laws.claims.size() - 1;
    }

    std::optional<std::size_t> run(const Issued& claim) {
        if (!gather(claim))
            return {};
        for (const auto& [place, needed] : earlier) {
            const auto here = issue(needed, false);
            if (!here)
                return {};
            names.emplace(place, artifact::NamedClaim{*here, laws.claims.at(*here).identity});
        }
        return issue(claim, true);
    }
};
} // namespace

bool unproven(const obligations::Obligation& claim) {
    if (claim.evidence)
        return false;
    const auto found = automation::propose(kernel::Context{}, claim.goal);
    return !found || !found->acceptance;
}

std::optional<std::size_t> TypedLaws::exchanged(const frontend::TokenStream& stream, const Node& law,
                                                const Sequent& sequent, source::SourceLocation& location,
                                                const source::SourceRange& range,
                                                std::vector<obligations::Obligation>& obligations,
                                                std::string& unused) {
    const auto left_out = interfaces ? obligations::omitted_law(*interfaces, law.text) : std::string{};
    if (recorded.empty() && left_out.empty())
        return {};
    const auto [first, last] = recorded.equal_range(law.text);
    if ((first != last || !left_out.empty()) && unnamed(source_syntax, range.span.offset)) {
        unused = "a Law in an unnamed namespace takes no claim from an interface (LAW-007)";
        return {};
    }
    unused = left_out;
    std::vector<Issued> records;
    std::set<std::string> steps;
    for (auto entry = first; entry != last; ++entry)
        if (auto claim = issued(*entry->second)) {
            for (auto& [place, identity] : artifact::named_claims(claim->certificate))
                steps.insert(std::move(identity));
            records.push_back(std::move(*claim));
        }
    // The claims that a proof issues carry the name of its Law. The last one is
    // the claim of the Law, which none of them names.
    std::erase_if(records,
                  [&](const Issued& claim) { return steps.contains(claim.record->record.statement.to_hex()); });
    if (records.empty()) {
        if (unused.empty())
            unused = "no imported interface holds a claim of '" + law.text + "' (SCHEMA-100)";
        return {};
    }
    const auto reading = proof::Body{*this, stream, law, location, obligations}.read(sequent, {}).statement.parts;
    for (const auto& claim : records) {
        const Attempt attempt{*this, obligations};
        Exchange exchange{*this, law.text, range, obligations};
        const auto position = exchange.run(claim);
        // The parameters, the premises and the conclusion.
        if (position && std::equal(reading.begin(), reading.begin() + 3, claims.at(*position).statement.parts.begin()))
            return position;
        attempt.undo();
        if (unused.empty())
            unused = about(law.text, *claim.record, position ? "states another proposition" : exchange.obstacle);
    }
    return {};
}

std::size_t TypedLaws::bodiless(const frontend::TokenStream& stream, const Node& law, const Sequent& sequent,
                                source::SourceLocation& location, const source::SourceRange& range,
                                std::vector<obligations::Obligation>& obligations) {
    std::string unused;
    if (const auto position = exchanged(stream, law, sequent, location, range, obligations, unused))
        return *position;
    try {
        const auto position = automatic(stream, law, sequent, location, range, obligations);
        if (auto& claim = obligations.at(position); !unused.empty() && unproven(claim))
            claim.explanation.push_back(std::move(unused));
        return position;
    } catch (const ProofFailure& failure) {
        if (unused.empty())
            throw;
        throw ProofFailure(std::string(failure.what()) + "; " + unused);
    }
}

bool TypedLaws::take(const frontend::TokenStream& stream, const Node& law, source::SourceLocation& location,
                     const source::ByteSpan& span, std::vector<obligations::Obligation>& obligations) {
    // Beside another record of the Law, its claims are those of a citation
    // (SCHEMA-098): the Law itself is no typed claim there either.
    std::map<std::string_view, bool> typed;
    const auto [first, last] = recorded.equal_range(law.text);
    for (auto entry = first; entry != last; ++entry) {
        const bool claim = issued(*entry->second).has_value();
        typed.try_emplace(entry->second->origin, true).first->second &= claim;
    }
    if (!structural(law) || std::ranges::none_of(typed, [](const auto& unit) { return unit.second; }))
        return false;
    try {
        std::string unused;
        const auto position =
            exchanged(stream, law, declared_sequent(law), location, {location, span}, obligations, unused);
        if (position)
            publish(law, *position);
        return position.has_value();
    } catch (const Error&) {
        // Its statement holds what no typed claim states.
        return false;
    }
}
} // namespace cppl::driver::math
