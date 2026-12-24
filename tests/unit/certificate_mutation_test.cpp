// Independent certificate mutation (RFC 0031 section 12; MSP-048; SPEC.md
// MEM-008 to MEM-022).
//
// Each case starts from a certificate the resource checker accepts -- built
// by hand as resource_check_test.cpp builds them, or by the producer from a
// body the bridge lowered, as resource_certificate_test.cpp does -- and
// changes one thing at a time, every node, edge, field, step and discharge in
// turn, never a sample. Every mutant must be rejected. A change that leaves a
// certificate valid is not a mutant: it is skipped, under the reason the
// tally names (a chunk equal to the one taken, a context member that is the
// proposition owed, the input of a node no feasible edge reaches, a text read
// as a certificate of other programs, an identity or configuration no part of
// the document rests on, which the consumer compares).

#include "certificate_mutation_test_support.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/testing/test.hpp"
#include "resource_program_test_support.hpp"

#include <cstddef>
#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;
using certificate_mutation::Case;
using certificate_mutation::Tally;

bool rejected_by(const resource::Verdict& verdict, std::string_view rule) {
    if (verdict.assurance == resource::Assurance::Rejected && verdict.refusal.find(rule) != std::string::npos) {
        return true;
    }
    std::cerr << "     not rejected by " << rule << ": " << verdict.refusal << '\n';
    return false;
}

void expect_accepted(const Case& base) {
    const resource::Verdict verdict = certificate_mutation::check(base, base.certificate, base.obligations);
    if (verdict.assurance == resource::Assurance::Rejected) {
        cppl::testing::fail(__FILE__, __LINE__, base.name + " is not accepted: " + verdict.refusal);
    }
}

void expect_every_mutant_rejected(const Case& base, const Tally& tally) {
    std::cout << "     " << base.name << ": " << tally.mutants << " mutants rejected";
    for (const auto& [reason, count] : tally.skipped) {
        std::cout << "; " << count << " skipped as " << reason;
    }
    std::cout << '\n';
    if (tally.mutants == 0) {
        cppl::testing::fail(__FILE__, __LINE__, base.name + " has no mutant");
    }
    if (!tally.accepted.empty()) {
        std::string listed;
        for (const auto& what : tally.accepted) {
            listed += "\n       accepted: " + what;
        }
        cppl::testing::fail(__FILE__, __LINE__, std::to_string(tally.accepted.size()) + " mutants accepted:" + listed);
    }
}

} // namespace

// SPEC: MEM-017, MEM-018, MEM-019, MEM-020, MEM-021, MEM-022
CPPL_TEST(every_mutant_of_a_hand_built_certificate_is_rejected) {
    std::vector<Case> cases = certificate_mutation::hand_built();
    cases.push_back(certificate_mutation::model_import());
    for (const Case& base : cases) {
        expect_accepted(base);
        Tally tally;
        certificate_mutation::mutate_nodes(base, tally);
        certificate_mutation::mutate_edges(base, tally);
        certificate_mutation::mutate_identities(base, tally);
        certificate_mutation::mutate_text(base, tally);
        expect_every_mutant_rejected(base, tally);
    }
}

// SPEC: MEM-017, MEM-018, MEM-020, MEM-021, MEM-047, MEM-055, MEM-056, MEM-057
CPPL_TEST(every_mutant_of_a_lowered_bodys_certificate_is_rejected) {
    for (const std::string_view standard : resource_program_test::kStandards) {
        for (const Case& base : certificate_mutation::lowered(standard)) {
            const resource::Verdict verdict = certificate_mutation::check(base, base.certificate, base.obligations);
            CPPL_CHECK(verdict.assurance == resource::Assurance::Checked);
            Tally tally;
            certificate_mutation::mutate_nodes(base, tally);
            certificate_mutation::mutate_edges(base, tally);
            certificate_mutation::mutate_identities(base, tally);
            certificate_mutation::mutate_text(base, tally);
            expect_every_mutant_rejected(base, tally);
        }
    }
}

// Objects at two generations of one region: their chunks are adjacent, of one
// permission and state, and joining them would make one chunk of storage
// whose first leaf's objects ended at another generation (MEM-011, MEM-018).
// SPEC: MEM-018
CPPL_TEST(a_join_across_generations_is_rejected) {
    const std::vector<Case> cases = certificate_mutation::hand_built();
    const Case& base = cases.back();
    CPPL_CHECK(base.name == "objects at two generations of one region");
    expect_accepted(base);
    resource::Certificate mutant = base.certificate;
    auto& function = mutant.functions.front();
    const std::size_t position = certificate_mutation::edge_proof(function, 2, 0);
    const auto& chunks = function.nodes[3].input.resources.chunks;
    CPPL_CHECK(chunks.empty());
    function.edges[position].steps = {resource::JoinRange{1, 0, resource::Version{3}}, resource::DropChunk{0},
                                      resource::DropRelease{0}};
    CPPL_CHECK(rejected_by(certificate_mutation::check(base, mutant, base.obligations), "MEM-018"));
}

// The ghost steps, from states no certificate reaches, never manufacture
// authority: shares joined past the whole, chunks joined that are not
// adjacent or differ in generation, object state or permission, and a
// permission split past the checker's bound (MEM-010, MEM-018, MEM-021).
// SPEC: MEM-010, MEM-018, MEM-021
CPPL_TEST(no_ghost_step_manufactures_authority) {
    resource::Function program;
    program.contract.symbol = "c:@F@ghost#";
    program.contract.implementation = "sha256:8";
    program.regions = 1;
    program.versions = 4;
    program.nodes = {resource::Node{resource::Return{}, {}}};
    const resource::Chunk whole{resource::Footprint{resource::RegionVar{0}, resource::Generation{0},
                                                    resource::integer(0), resource::integer(1)},
                                resource::Fraction::whole(), resource::ObjectState::Initialized, resource::Version{0}};
    const auto refused = [&](std::vector<resource::Chunk> chunks, std::vector<resource::GhostStep> steps,
                             std::string_view rule) {
        resource::NodeState from;
        from.resources.chunks = std::move(chunks);
        const auto derived = resource::derive_edge(program, from, steps);
        if (derived) {
            std::cerr << "     a step was accepted\n";
            return false;
        }
        if (derived.error().find(rule) == std::string::npos) {
            std::cerr << "     refused otherwise: " << derived.error() << '\n';
            return false;
        }
        return true;
    };
    resource::Chunk half = whole;
    half.permission = resource::Fraction{1, 1};
    CPPL_CHECK(refused({whole, whole}, {resource::JoinPermission{0, 1}}, "MEM-010"));
    CPPL_CHECK(refused({whole, half}, {resource::JoinPermission{0, 1}}, "MEM-010"));
    CPPL_CHECK(
        refused({half, half, half}, {resource::JoinPermission{0, 1}, resource::JoinPermission{1, 0}}, "MEM-010"));
    CPPL_CHECK(refused({whole}, {resource::JoinPermission{0, 0}}, "MEM-018"));
    CPPL_CHECK(refused({whole}, {resource::JoinRange{0, 0, resource::Version{0}}}, "MEM-018"));

    resource::Chunk next = whole;
    next.footprint.lo = resource::integer(1);
    next.footprint.hi = resource::integer(2);
    resource::Chunk later = next;
    later.footprint.generation = resource::Generation{1};
    CPPL_CHECK(refused({whole, later}, {resource::JoinRange{0, 1, resource::Version{0}}}, "MEM-018"));
    resource::Chunk unset = next;
    unset.state = resource::ObjectState::Indeterminate;
    CPPL_CHECK(refused({whole, unset}, {resource::JoinRange{0, 1, resource::Version{0}}}, "MEM-018"));
    resource::Chunk shared = next;
    shared.permission = resource::Fraction{1, 1};
    CPPL_CHECK(refused({whole, shared}, {resource::JoinRange{0, 1, resource::Version{0}}}, "MEM-018"));
    resource::Chunk apart = next;
    apart.footprint.lo = resource::integer(2);
    apart.footprint.hi = resource::integer(3);
    CPPL_CHECK(refused({whole, apart}, {resource::JoinRange{0, 1, resource::Version{0}}}, "MEM-018"));
    resource::Chunk elsewhere = next;
    elsewhere.footprint.region = resource::RegionVar{1};
    CPPL_CHECK(refused({whole, elsewhere}, {resource::JoinRange{0, 1, resource::Version{0}}}, "MEM-018"));
    // Joined contents of two versions may not take a version a chunk holds.
    resource::Chunk written = next;
    written.version = resource::Version{1};
    CPPL_CHECK(refused({whole, written}, {resource::JoinRange{0, 1, resource::Version{1}}}, "MEM-018"));

    std::vector<resource::GhostStep> splits;
    for (std::uint32_t split = 0; split <= resource::kMaxFractionExponent; ++split) {
        splits.emplace_back(resource::SplitPermission{split});
    }
    CPPL_CHECK(refused({whole}, splits, "MEM-021"));
    splits.pop_back();
    resource::NodeState from;
    from.resources.chunks = {whole};
    CPPL_CHECK(resource::derive_edge(program, from, splits).has_value());
}

// Exhaustion is never acceptance: a certificate past any of the checker's
// bounds is rejected for it (MEM-021).
// SPEC: MEM-021
CPPL_TEST(a_certificate_past_a_bound_is_rejected) {
    const std::vector<Case> cases = certificate_mutation::hand_built();
    const Case& base = cases.front();
    expect_accepted(base);
    const auto exhausted = [&](const std::string& what, const auto& change) {
        resource::Certificate mutant = base.certificate;
        change(mutant);
        if (!rejected_by(certificate_mutation::check(base, mutant, base.obligations), "MEM-021")) {
            cppl::testing::fail(__FILE__, __LINE__, what + " past its bound was not rejected for it");
        }
    };
    exhausted("functions", [](resource::Certificate& mutant) {
        mutant.functions.resize(resource::kMaxFunctions + 1, mutant.functions.front());
    });
    exhausted("imports", [](resource::Certificate& mutant) {
        resource::Summary summary;
        summary.symbol = "c:@F@other#";
        summary.implementation = "sha256:9";
        summary.origin = resource::SummaryOrigin::Imported;
        mutant.imports.resize(resource::kMaxFunctions + 1, summary);
    });
    exhausted("nodes", [](resource::Certificate& mutant) {
        auto& function = mutant.functions.front();
        function.program.nodes.resize(resource::kMaxNodes + 1, resource::Node{resource::Return{}, {}});
        function.nodes.resize(resource::kMaxNodes + 1);
    });
    exhausted("logical variables", [](resource::Certificate& mutant) {
        mutant.functions.front().program.logical.resize(resource::kMaxVariables + 1,
                                                        kernel::Type{kernel::kMathInteger});
    });
    exhausted("pointer variables", [](resource::Certificate& mutant) {
        mutant.functions.front().program.pointers = resource::kMaxVariables + 1;
    });
    exhausted("ghost steps", [](resource::Certificate& mutant) {
        mutant.functions.front().edges.front().steps.assign(resource::kMaxSteps + 1, resource::DropChunk{0});
    });
    const resource::Footprint place{resource::RegionVar{0}, resource::Generation{0}, resource::integer(0),
                                    resource::integer(1)};
    exhausted("atoms", [&](resource::Certificate& mutant) {
        mutant.functions.front().program.contract.pre.chunks.assign(
            resource::kMaxAtoms + 1,
            resource::Chunk{place, resource::Fraction::whole(), resource::ObjectState::Absent, resource::Version{0}});
    });
    exhausted("context members", [](resource::Certificate& mutant) {
        mutant.functions.front().program.contract.preconditions.assign(resource::kMaxAtoms + 1,
                                                                       kernel::Proposition::falsity());
    });
    exhausted("live places", [&](resource::Certificate& mutant) {
        mutant.functions.front().program.contract.live.assign(resource::kMaxAtoms + 1, place);
        mutant.functions.front().program.contract.regions = 1;
    });
}
