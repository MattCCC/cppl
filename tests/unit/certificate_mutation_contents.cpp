// Forged contents (SPEC.md MEM-020, MEM-062).
//
// The cases are certificates the producer made for lowered bodies whose
// subscript bounds rest on what a read of an unchanged object yields: the
// checker derives `target == value` at a read of a version whose contents a
// variable names, and the certificate only cites it. Each case passes first
// through every mutant family the other cases pass through, and then:
//
// - The program's names for contents are edited one entry at a time: the
//   entry dropped, named by each other variable of its type, moved to each
//   other version. An entry whose drop is accepted is one no cited fact rests
//   on: its edits make another program the certificate also proves, and they
//   are skipped under that reason.
// - At each node an edge reaches, an equality between a variable naming
//   contents and each other variable of its type, which the node's context
//   does not hold, is claimed. Every feasible edge arriving owes it and cites
//   an obligation whose goal is the closure the checker builds; the node's
//   own and its edges' obligations are closed again over the context that
//   claims it. The kernel decides every new obligation, so the forgery can
//   stand only where the equality is true: one the kernel proves, or one
//   every arriving edge already holds, is skipped.
//
// Every mutant must be rejected. Each case runs in C++17, C++20, C++23 and
// C++26.

#include "certificate_mutation_test_support.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"
#include "resource_program_test_support.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;
using certificate_mutation::Case;
using certificate_mutation::Tally;

const char* const kBodies = "verified int bounded(unsigned i)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    if (i < 4u)\n"
                            "        return a[i];\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int local_bound(unsigned n)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    unsigned i = n;\n"
                            "    if (i < 4u)\n"
                            "        return a[i];\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int another(unsigned i, unsigned j)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    if (i < 4u) {\n"
                            "        j = 9u;\n"
                            "        a[0] = 1;\n"
                            "        return a[i];\n"
                            "    }\n"
                            "    return 0;\n"
                            "}\n";

resource::EvidenceEntry decided(const kernel::Context& definitions, const kernel::Proposition& goal) {
    resource::EvidenceEntry entry{goal, resource::EvidenceEntry::Status::Unproven, {}};
    if (const auto candidate = cppl::automation::propose(definitions, goal)) {
        const auto checked = kernel::check(definitions, goal, candidate->proof, kernel::CoreLimits{});
        if (checked && checked->proposition() == goal) {
            entry.status = resource::EvidenceEntry::Status::Proven;
        }
    }
    return entry;
}

Case lowered_case(const resource_program_test::Lowered& unit, std::string_view name, std::string_view standard) {
    const auto& lowered = resource_program_test::program_of(unit, name);
    Case made;
    made.name = "'" + std::string(name) + "' naming contents in " + std::string(standard);
    made.certificate.binding = resource::Binding{
        std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
        std::string(kernel::kFormalCoreVersion), "c++ x86_64 memory-safe", certificate_mutation::digest()};
    resource::Function program = lowered.program;
    program.contract.implementation = "sha256:test";
    made.certificate.functions.push_back(resource::FunctionCertificate{std::move(program), {}, {}});
    std::vector<std::vector<cppl::obligations::PlannedChunk>> plan;
    for (const auto& live : lowered.live) {
        auto& entry = plan.emplace_back();
        for (const auto& object : live) {
            if (object.runs.empty()) {
                entry.push_back(cppl::obligations::PlannedChunk{object.region, object.state, object.version});
                continue;
            }
            for (const auto& run : object.runs) {
                entry.push_back(cppl::obligations::PlannedChunk{object.region, run.state, run.version,
                                                                cppl::obligations::PlannedLeaves{run.lo, run.hi}});
            }
        }
    }
    const auto produced = cppl::obligations::produce_certificate(made.certificate, *made.definitions, 0, plan, 0);
    if (!produced) {
        cppl::testing::fail(__FILE__, __LINE__, made.name + " has no certificate: " + produced.error());
        return made;
    }
    for (const auto& goal : produced->obligations) {
        made.obligations.push_back(decided(*made.definitions, goal));
    }
    return made;
}

bool rejected(const Case& base, const resource::Certificate& mutant,
              const std::vector<resource::EvidenceEntry>& obligations) {
    return certificate_mutation::check(base, mutant, obligations).assurance == resource::Assurance::Rejected;
}

// Each entry of the program's names for contents edited in turn.
void edit_contents(const Case& base, Tally& tally) {
    const resource::Function& program = base.certificate.functions.front().program;
    const auto edited = [&](std::size_t entry, const auto& change) {
        resource::Certificate mutant = base.certificate;
        change(mutant.functions.front().program.contents[entry]);
        return mutant;
    };
    for (std::size_t entry = 0; entry < program.contents.size(); ++entry) {
        resource::Certificate dropped = base.certificate;
        auto& contents = dropped.functions.front().program.contents;
        contents.erase(contents.begin() + static_cast<std::ptrdiff_t>(entry));
        if (!rejected(base, dropped, base.obligations)) {
            tally.skip("a name no cited fact rests on");
            continue;
        }
        ++tally.mutants;
        const resource::Contents named = program.contents[entry];
        for (std::uint32_t other = 0; other < program.logical.size(); ++other) {
            if (other == named.value.value || !(program.logical[other] == program.logical[named.value.value])) {
                continue;
            }
            certificate_mutation::put(
                base, tally, "contents " + std::to_string(entry) + " named by " + std::to_string(other),
                edited(entry, [&](resource::Contents& changed) { changed.value = resource::LogicalVar{other}; }));
        }
        for (std::uint32_t version = 0; version < program.versions; ++version) {
            if (version == named.version.value) {
                continue;
            }
            certificate_mutation::put(
                base, tally, "contents " + std::to_string(entry) + " moved to version " + std::to_string(version),
                edited(entry, [&](resource::Contents& changed) { changed.version = resource::Version{version}; }));
        }
    }
}

// What a goal the checker's closure built concludes, under `context`.
std::optional<kernel::Proposition> concluded(const resource::Function& program, const kernel::Proposition& goal,
                                             std::size_t context) {
    const kernel::Proposition* at = &goal;
    for (std::size_t index = 0; index < program.logical.size(); ++index) {
        const auto* forall = std::get_if<kernel::Forall>(&at->node);
        if (forall == nullptr) {
            return std::nullopt;
        }
        at = &*forall->body;
    }
    for (std::size_t index = 0; index < context; ++index) {
        const auto* implies = std::get_if<kernel::Implies>(&at->node);
        if (implies == nullptr) {
            return std::nullopt;
        }
        at = &*implies->conclusion;
    }
    return *at;
}

// Closes each obligation `discharges` cites again over `context`, which was
// `before` when they were made, appending what the kernel decides.
bool reclose(const Case& base, const resource::Function& program, std::vector<resource::Discharge>& discharges,
             std::size_t before, const std::vector<kernel::Proposition>& context,
             std::vector<resource::EvidenceEntry>& obligations) {
    for (auto& discharge : discharges) {
        auto* cited = std::get_if<resource::FromEvidence>(&discharge);
        if (cited == nullptr) {
            continue;
        }
        const auto owed = concluded(program, base.obligations.at(cited->obligation).goal, before);
        if (!owed) {
            return false;
        }
        cited->obligation = static_cast<std::uint32_t>(obligations.size());
        obligations.push_back(decided(*base.definitions, resource::closure(program, context, *owed)));
    }
    return true;
}

// The context of each edge node `node` leaves, as the rules derive it.
std::optional<std::vector<resource::NodeState>> leaving(const Case& base, const resource::Certificate& certificate,
                                                        std::uint32_t node) {
    const auto derived =
        resource::derive_node(certificate, *base.definitions, 0, node, certificate.functions.front().nodes[node]);
    if (!derived) {
        return std::nullopt;
    }
    return derived->edges;
}

// At each node an edge reaches, `variable == other` claimed though the
// context does not hold it.
void forge_equalities(const Case& base, Tally& tally) {
    const resource::FunctionCertificate& function = base.certificate.functions.front();
    const resource::Function& program = function.program;
    const std::vector<bool> live = certificate_mutation::reached(function);
    std::vector<std::optional<std::vector<resource::NodeState>>> out;
    out.reserve(program.nodes.size());
    for (std::uint32_t node = 0; node < program.nodes.size(); ++node) {
        out.push_back(leaving(base, base.certificate, node));
    }
    for (std::uint32_t node = 1; node < program.nodes.size(); ++node) {
        if (!live[node]) {
            continue;
        }
        const auto& input = function.nodes[node].input;
        const auto& before_out = out[node];
        if (!before_out) {
            tally.skip("a node the rules do not derive");
            continue;
        }
        for (const resource::Contents& named : program.contents) {
            const std::uint32_t variable = named.value.value;
            for (std::uint32_t other = 0; other < program.logical.size(); ++other) {
                if (other == variable || !(program.logical[other] == program.logical[variable])) {
                    continue;
                }
                const auto claimed = kernel::Proposition::equality(program.logical[variable],
                                                                   kernel::Term::variable(kernel::VarIndex{variable}),
                                                                   kernel::Term::variable(kernel::VarIndex{other}));
                if (std::ranges::find(input.context, claimed) != input.context.end()) {
                    continue;
                }
                resource::Certificate mutant = base.certificate;
                auto& forged = mutant.functions.front();
                std::vector<resource::EvidenceEntry> obligations = base.obligations;
                forged.nodes[node].input.context.push_back(claimed);
                bool owed = false;
                bool proved = false;
                bool closed = true;
                // Each feasible edge arriving owes the claim.
                std::size_t position = 0;
                for (std::uint32_t from = 0; from < program.nodes.size(); ++from) {
                    const auto& edges = program.nodes[from].edges;
                    for (std::uint32_t edge = 0; edge < edges.size(); ++edge, ++position) {
                        if (edges[edge].target != node || !live[from] || forged.edges[position].infeasible) {
                            continue;
                        }
                        const auto& arriving = out[from];
                        if (!arriving) {
                            closed = false;
                            continue;
                        }
                        const auto& left = (*arriving)[edge].context;
                        if (std::ranges::find(left, claimed) != left.end()) {
                            continue;
                        }
                        owed = true;
                        auto entry = decided(*base.definitions, resource::closure(program, left, claimed));
                        proved = proved || entry.status == resource::EvidenceEntry::Status::Proven;
                        forged.edges[position].discharges.emplace_back(
                            resource::FromEvidence{static_cast<std::uint32_t>(obligations.size())});
                        obligations.push_back(std::move(entry));
                    }
                }
                if (!owed) {
                    tally.skip("an equality every arriving edge holds");
                    continue;
                }
                if (proved) {
                    tally.skip("an equality the kernel proves");
                    continue;
                }
                // The node's own obligations and its edges', over the context
                // that claims it.
                closed = closed && reclose(base, program, forged.nodes[node].discharges, input.context.size(),
                                           forged.nodes[node].input.context, obligations);
                const auto after_out = leaving(base, mutant, node);
                const std::size_t first = certificate_mutation::edge_proof(function, node, 0);
                for (std::uint32_t edge = 0; closed && after_out && edge < program.nodes[node].edges.size(); ++edge) {
                    closed = reclose(base, program, forged.edges[first + edge].discharges,
                                     (*before_out)[edge].context.size(), (*after_out)[edge].context, obligations);
                }
                certificate_mutation::put(base, tally,
                                          "node " + std::to_string(node) + " claims " + std::to_string(variable) +
                                              " == " + std::to_string(other) + (closed ? "" : " (not closed again)"),
                                          mutant, obligations);
            }
        }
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
    for (const auto& what : tally.accepted) {
        cppl::testing::fail(__FILE__, __LINE__, "accepted: " + what);
    }
}

} // namespace

// SPEC: MEM-017, MEM-020, MEM-021, MEM-062
CPPL_TEST(every_mutant_of_a_certificate_citing_contents_is_rejected) {
    for (const std::string_view standard : resource_program_test::kStandards) {
        const auto unit = resource_program_test::lower(kBodies, standard);
        for (const std::string_view name : {"bounded", "local_bound", "another"}) {
            const Case base = lowered_case(*unit, name, standard);
            const resource::Verdict verdict = certificate_mutation::check(base, base.certificate, base.obligations);
            if (verdict.assurance != resource::Assurance::Checked) {
                cppl::testing::fail(__FILE__, __LINE__, base.name + " is not checked: " + verdict.refusal);
                continue;
            }
            CPPL_CHECK(!base.certificate.functions.front().program.contents.empty());
            Tally tally;
            certificate_mutation::mutate_nodes(base, tally);
            certificate_mutation::mutate_edges(base, tally);
            certificate_mutation::mutate_identities(base, tally);
            certificate_mutation::mutate_text(base, tally);
            edit_contents(base, tally);
            forge_equalities(base, tally);
            expect_every_mutant_rejected(base, tally);
        }
    }
}
