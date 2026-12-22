#pragma once

// How unit_certificate_mutation_test builds the certificates the resource
// checker accepts, and puts every mutant of each to it (RFC 0031 section 12,
// "Independent certificate mutation"; MSP-048; SPEC.md MEM-021, MEM-022).

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"

#include <cstddef>
#include <functional>
#include <map>
#include <memory>
#include <string>
#include <string_view>
#include <vector>

namespace certificate_mutation {

// A certificate the checker accepts, with the evidence and catalog it is
// checked against. The definitions are held apart, so a case moves without
// leaving the evidence pointing at a copy.
struct Case {
    std::string name;
    std::unique_ptr<cppl::kernel::Context> definitions = std::make_unique<cppl::kernel::Context>();
    cppl::resource::Certificate certificate;
    std::vector<cppl::resource::EvidenceEntry> obligations;
    std::vector<cppl::resource::Summary> catalog;
    // The catalog is the reviewed models of the configuration the binding
    // names, as cppl-recheck selects it, rather than `catalog`.
    bool catalog_from_binding = false;
};

// The digest every case's binding names.
[[nodiscard]] const std::string& digest();

[[nodiscard]] cppl::resource::Verdict check(const Case& base, const cppl::resource::Certificate& certificate,
                                            const std::vector<cppl::resource::EvidenceEntry>& obligations);

// What putting a case's mutants to the checker found: how many were put, why
// each one not put was skipped, and each one the checker did not reject.
struct Tally {
    std::size_t mutants = 0;
    std::map<std::string, std::size_t> skipped;
    std::vector<std::string> accepted;

    void skip(const std::string& reason) {
        ++skipped[reason];
    }
};

// One mutant: `what` names the single change.
void put(const Case& base, Tally& tally, const std::string& what, const cppl::resource::Certificate& certificate,
         const std::vector<cppl::resource::EvidenceEntry>& obligations);
void put(const Case& base, Tally& tally, const std::string& what, const cppl::resource::Certificate& certificate);

// The cases (certificate_mutation_cases.cpp): RFC 0031 6.8's allocation and
// deletion, a bound the evidence proves, a guarded write under its null test,
// calls of an asserted model, of one that may throw and of a checked
// function, objects at two generations of one region, and an asserted model
// bound to the configuration; and the certificates the producer makes for
// lowered bodies with branches, a loop, a local pointer and a reference,
// pointer arithmetic in a local array, and an allocation in a `noexcept`
// function.
[[nodiscard]] std::vector<Case> hand_built();
[[nodiscard]] Case model_import();
[[nodiscard]] std::vector<Case> lowered(std::string_view standard);

// The mutant families (certificate_mutation_mutants.cpp,
// certificate_mutation_edges.cpp, certificate_mutation_text.cpp).
void mutate_nodes(const Case& base, Tally& tally);
void mutate_edges(const Case& base, Tally& tally);
void mutate_identities(const Case& base, Tally& tally);
void mutate_text(const Case& base, Tally& tally);

// Each discharge of one node or edge forged in turn: omitted, one added, a
// context member that is not the proposition, evidence of another or none,
// and the evidence it names made unproven. `context` is the one the
// discharges are made under, and `locate` finds them in a mutant.
void forge_discharges(
    const Case& base, Tally& tally, const cppl::resource::Function& program,
    const std::vector<cppl::kernel::Proposition>& context, const std::vector<cppl::resource::Discharge>& discharges,
    const std::string& where,
    const std::function<std::vector<cppl::resource::Discharge>&(cppl::resource::Certificate&)>& locate);

// Whether node `node` of function `function` is reached from the entry by
// edges the certificate proves feasible.
[[nodiscard]] std::vector<bool> reached(const cppl::resource::FunctionCertificate& function);

// The position of node `node`'s edge `edge` among the function's edge proofs.
[[nodiscard]] std::size_t edge_proof(const cppl::resource::FunctionCertificate& function, std::size_t node,
                                     std::size_t edge);

} // namespace certificate_mutation
