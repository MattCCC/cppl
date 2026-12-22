// Forged loop value invariants (SPEC.md MEM-020, MEM-061, MEM-062).
//
// The cases are certificates the producer made, with the kernel as its
// oracle, for lowered bodies whose subscripts rest on what a loop's head or
// a meet keeps of the contents a join version's variable names: a signed
// counter whose lower bound the head keeps, two counters the head keeps
// equal, and a meet with no loop whose join keeps a bound. Each case passes
// through these mutant families:
//
// - Forged witness: each `Assign` that names a join assigns, in turn, every
//   other variable of the join's type, and zero, in place of what its route
//   arrives with.
// - Head facts: at each node more than one edge reaches, a bound or an
//   equality of a join's variable the context does not hold is claimed.
//   Every feasible edge arriving owes it and cites an obligation whose goal
//   is the closure the checker builds, and the node's own and its edges'
//   obligations are closed again over the context that claims it. A claim
//   the kernel proves on every route that owes it is a true invariant, and is
//   skipped; any other must be refused, as a back edge that does not entail
//   it leaves it unproven.
// - Named twice: a join's variable also names another version, another
//   entry's version is named by it, and an `Assign` of one join's variable is
//   made to assign another join's.
// - Renamed across a write: on each edge leaving a `Write`, each chunk is
//   revised to each join version before the route's `Assign` ran, citing an
//   obligation the kernel decides for what the revision owes.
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
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;
using certificate_mutation::Case;
using certificate_mutation::Tally;

const char* const kBodies = "verified int signed_counter()\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    int last = 0;\n"
                            "    for (int i = 0; i < 4; ++i)\n"
                            "        last = a[i];\n"
                            "    return last;\n"
                            "}\n"
                            "verified int in_step()\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    int last = 0;\n"
                            "    unsigned j = 0u;\n"
                            "    for (unsigned i = 0u; i < 4u; ++i) {\n"
                            "        last = a[j];\n"
                            "        j = j + 1u;\n"
                            "    }\n"
                            "    return last;\n"
                            "}\n"
                            "verified int picked(unsigned k, int c)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    if (k >= 4u)\n"
                            "        return 0;\n"
                            "    unsigned i = k;\n"
                            "    if (c != 0)\n"
                            "        i = 0u;\n"
                            "    return a[i];\n"
                            "}\n";

bool proven(const kernel::Context& definitions, const kernel::Proposition& goal) {
    const auto candidate = cppl::automation::propose(definitions, goal);
    if (!candidate) {
        return false;
    }
    const auto checked = kernel::check(definitions, goal, candidate->proof, kernel::CoreLimits{});
    return checked && checked->proposition() == goal;
}

resource::EvidenceEntry decided(const kernel::Context& definitions, const kernel::Proposition& goal) {
    return resource::EvidenceEntry{goal,
                                   proven(definitions, goal) ? resource::EvidenceEntry::Status::Proven
                                                             : resource::EvidenceEntry::Status::Unproven,
                                   {}};
}

Case lowered_case(const resource_program_test::Lowered& unit, std::string_view name, std::string_view standard) {
    const auto& lowered = resource_program_test::program_of(unit, name);
    Case made;
    made.name = "'" + std::string(name) + "' keeping a loop value invariant in " + std::string(standard);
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
    const kernel::Context& definitions = *made.definitions;
    const cppl::obligations::Entailment entails = [&definitions](const kernel::Proposition& goal) {
        return proven(definitions, goal);
    };
    const auto produced =
        cppl::obligations::produce_certificate(made.certificate, definitions, 0, plan, 0, nullptr, entails);
    if (!produced) {
        cppl::testing::fail(__FILE__, __LINE__, made.name + " has no certificate: " + produced.error());
        return made;
    }
    for (const auto& goal : produced->obligations) {
        made.obligations.push_back(decided(definitions, goal));
    }
    return made;
}

// The variables naming the contents of join versions: versions no `Write`,
// `Begin` or `End` establishes.
std::vector<resource::Contents> joins_of(const resource::Function& program) {
    std::vector<resource::Version> established;
    for (const resource::Node& node : program.nodes) {
        std::visit(
            [&](const auto& operation) {
                using Op = std::decay_t<decltype(operation)>;
                if constexpr (std::is_same_v<Op, resource::Write> || std::is_same_v<Op, resource::Begin> ||
                              std::is_same_v<Op, resource::End>) {
                    established.push_back(operation.version);
                }
            },
            node.operation);
    }
    std::vector<resource::Contents> joins;
    for (const resource::Contents& entry : program.contents) {
        if (std::ranges::find(established, entry.version) == established.end()) {
            joins.push_back(entry);
        }
    }
    return joins;
}

bool joined(const std::vector<resource::Contents>& joins, resource::LogicalVar variable) {
    return std::ranges::any_of(joins, [&](const resource::Contents& entry) { return entry.value == variable; });
}

kernel::Term variable_term(std::uint32_t variable) {
    return kernel::Term::variable(kernel::VarIndex{variable});
}

// Each `Assign` naming a join assigns another variable of its type, or zero.
void forge_witnesses(const Case& base, Tally& tally) {
    const resource::Function& program = base.certificate.functions.front().program;
    const std::vector<resource::Contents> joins = joins_of(program);
    for (std::uint32_t node = 0; node < program.nodes.size(); ++node) {
        const auto* assign = std::get_if<resource::Assign>(&program.nodes[node].operation);
        if (assign == nullptr || !joined(joins, assign->target)) {
            continue;
        }
        const kernel::Type& type = program.logical[assign->target.value];
        const auto forged = [&](kernel::Term value, const std::string& what) {
            if (value == assign->value) {
                return;
            }
            resource::Certificate mutant = base.certificate;
            std::get<resource::Assign>(mutant.functions.front().program.nodes[node].operation).value = std::move(value);
            certificate_mutation::put(base, tally, "node " + std::to_string(node) + " assigns " + what, mutant);
        };
        for (std::uint32_t other = 0; other < program.logical.size(); ++other) {
            if (other != assign->target.value && program.logical[other] == type) {
                forged(variable_term(other), "variable " + std::to_string(other));
            }
        }
        if (type.is_integer()) {
            forged(kernel::Term::literal(type.integer_type(), 0), "zero");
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

std::optional<std::vector<resource::NodeState>> leaving(const Case& base, const resource::Certificate& certificate,
                                                        std::uint32_t node) {
    const auto derived =
        resource::derive_node(certificate, *base.definitions, 0, node, certificate.functions.front().nodes[node]);
    if (!derived) {
        return std::nullopt;
    }
    return derived->edges;
}

// The bounds and equalities of a join's variable a meet is claimed to keep.
std::vector<kernel::Proposition> claims(const resource::Function& program,
                                        const std::vector<resource::Contents>& joins) {
    std::vector<kernel::Proposition> claimed;
    const auto compare = [](kernel::PrimOp op, const kernel::IntType& type, kernel::Term left, kernel::Term right) {
        return kernel::Proposition::equality(kernel::Type{kernel::kBoolean},
                                             kernel::Term::primitive(op, type, {std::move(left), std::move(right)}),
                                             kernel::Term::literal(kernel::kBoolean, 1));
    };
    for (const resource::Contents& join : joins) {
        const kernel::Type& type = program.logical[join.value.value];
        if (!type.is_integer()) {
            continue;
        }
        const kernel::IntType& integer = type.integer_type();
        const kernel::Term variable = variable_term(join.value.value);
        for (const int value : {0, 1, 3}) {
            claimed.push_back(kernel::Proposition::equality(type, variable, kernel::Term::literal(integer, value)));
        }
        claimed.push_back(compare(kernel::PrimOp::LessEqual, integer, variable, kernel::Term::literal(integer, 0)));
        claimed.push_back(compare(kernel::PrimOp::Less, integer, variable, kernel::Term::literal(integer, 3)));
        claimed.push_back(compare(kernel::PrimOp::LessEqual, integer, kernel::Term::literal(integer, 1), variable));
        for (const resource::Contents& other : joins) {
            if (other.value == join.value || !(program.logical[other.value.value] == type)) {
                continue;
            }
            claimed.push_back(kernel::Proposition::equality(type, variable, variable_term(other.value.value)));
            claimed.push_back(compare(kernel::PrimOp::Less, integer, variable, variable_term(other.value.value)));
        }
    }
    return claimed;
}

// At each node more than one edge reaches, a fact of a join's variable its
// context does not hold is claimed.
void claim_head_facts(const Case& base, Tally& tally) {
    const resource::FunctionCertificate& function = base.certificate.functions.front();
    const resource::Function& program = function.program;
    const std::vector<bool> live = certificate_mutation::reached(function);
    const std::vector<kernel::Proposition> claimed = claims(program, joins_of(program));
    std::vector<std::optional<std::vector<resource::NodeState>>> out;
    std::vector<std::size_t> arriving(program.nodes.size(), 0);
    for (std::uint32_t node = 0; node < program.nodes.size(); ++node) {
        out.push_back(leaving(base, base.certificate, node));
        for (const resource::Edge& edge : program.nodes[node].edges) {
            ++arriving[edge.target];
        }
    }
    for (std::uint32_t node = 1; node < program.nodes.size(); ++node) {
        if (!live[node] || arriving[node] < 2) {
            continue;
        }
        const auto& input = function.nodes[node].input;
        const auto& before_out = out[node];
        if (!before_out) {
            tally.skip("a node the rules do not derive");
            continue;
        }
        for (const kernel::Proposition& claim : claimed) {
            if (std::ranges::find(input.context, claim) != input.context.end()) {
                continue;
            }
            resource::Certificate mutant = base.certificate;
            auto& forged = mutant.functions.front();
            std::vector<resource::EvidenceEntry> obligations = base.obligations;
            forged.nodes[node].input.context.push_back(claim);
            bool owed = false;
            bool unproven = false;
            bool closed = true;
            std::size_t position = 0;
            for (std::uint32_t from = 0; from < program.nodes.size(); ++from) {
                const auto& edges = program.nodes[from].edges;
                for (std::uint32_t edge = 0; edge < edges.size(); ++edge, ++position) {
                    if (edges[edge].target != node || !live[from] || forged.edges[position].infeasible) {
                        continue;
                    }
                    const auto& left_states = out[from];
                    if (!left_states) {
                        closed = false;
                        continue;
                    }
                    const auto& left = (*left_states)[edge].context;
                    if (std::ranges::find(left, claim) != left.end()) {
                        continue;
                    }
                    owed = true;
                    auto entry = decided(*base.definitions, resource::closure(program, left, claim));
                    unproven = unproven || entry.status != resource::EvidenceEntry::Status::Proven;
                    forged.edges[position].discharges.emplace_back(
                        resource::FromEvidence{static_cast<std::uint32_t>(obligations.size())});
                    obligations.push_back(std::move(entry));
                }
            }
            if (!owed) {
                tally.skip("a fact every arriving edge holds");
                continue;
            }
            if (!unproven) {
                tally.skip("a fact the kernel proves on every route");
                continue;
            }
            closed = closed && reclose(base, program, forged.nodes[node].discharges, input.context.size(),
                                       forged.nodes[node].input.context, obligations);
            const auto after_out = leaving(base, mutant, node);
            const std::size_t first = certificate_mutation::edge_proof(function, node, 0);
            for (std::uint32_t edge = 0; closed && after_out && edge < program.nodes[node].edges.size(); ++edge) {
                closed = reclose(base, program, forged.edges[first + edge].discharges,
                                 (*before_out)[edge].context.size(), (*after_out)[edge].context, obligations);
            }
            certificate_mutation::put(base, tally,
                                      "node " + std::to_string(node) + " claims " + kernel::describe(claim) +
                                          (closed ? "" : " (not closed again)"),
                                      mutant, obligations);
        }
    }
}

// A join's variable names a second version, or a second join's.
void name_twice(const Case& base, Tally& tally) {
    const resource::Function& program = base.certificate.functions.front().program;
    const std::vector<resource::Contents> joins = joins_of(program);
    for (const resource::Contents& join : joins) {
        for (std::uint32_t version = 0; version < program.versions; ++version) {
            if (version == join.version.value) {
                continue;
            }
            resource::Certificate mutant = base.certificate;
            mutant.functions.front().program.contents.push_back(
                resource::Contents{resource::Version{version}, join.value});
            certificate_mutation::put(base, tally,
                                      "variable " + std::to_string(join.value.value) + " also names version " +
                                          std::to_string(version),
                                      mutant);
        }
        for (std::size_t entry = 0; entry < program.contents.size(); ++entry) {
            const resource::Contents& other = program.contents[entry];
            if (other.value == join.value ||
                !(program.logical[other.value.value] == program.logical[join.value.value])) {
                continue;
            }
            resource::Certificate mutant = base.certificate;
            mutant.functions.front().program.contents[entry].value = join.value;
            certificate_mutation::put(base, tally,
                                      "variable " + std::to_string(join.value.value) + " names version " +
                                          std::to_string(other.version.value) + " too",
                                      mutant);
        }
        for (std::uint32_t node = 0; node < program.nodes.size(); ++node) {
            const auto* assign = std::get_if<resource::Assign>(&program.nodes[node].operation);
            if (assign == nullptr || assign->target == join.value || !joined(joins, assign->target) ||
                !(program.logical[assign->target.value] == program.logical[join.value.value])) {
                continue;
            }
            resource::Certificate mutant = base.certificate;
            std::get<resource::Assign>(mutant.functions.front().program.nodes[node].operation).target = join.value;
            certificate_mutation::put(
                base, tally, "node " + std::to_string(node) + " assigns variable " + std::to_string(join.value.value),
                mutant);
        }
    }
}

// On each edge leaving a `Write`, each chunk revised to each join version
// first, citing an obligation the kernel decides for what it owes.
void rename_across_writes(const Case& base, Tally& tally) {
    const resource::FunctionCertificate& function = base.certificate.functions.front();
    const resource::Function& program = function.program;
    const std::vector<bool> live = certificate_mutation::reached(function);
    const std::vector<resource::Contents> joins = joins_of(program);
    const auto contents_of = [&](resource::Version version) -> std::optional<resource::LogicalVar> {
        for (const resource::Contents& entry : program.contents) {
            if (entry.version == version) {
                return entry.value;
            }
        }
        return std::nullopt;
    };
    for (std::uint32_t node = 0; node < program.nodes.size(); ++node) {
        if (!live[node] || !std::holds_alternative<resource::Write>(program.nodes[node].operation)) {
            continue;
        }
        const auto left_states = leaving(base, base.certificate, node);
        if (!left_states) {
            tally.skip("a node the rules do not derive");
            continue;
        }
        for (std::uint32_t edge = 0; edge < program.nodes[node].edges.size(); ++edge) {
            const resource::NodeState& left = (*left_states)[edge];
            const std::size_t position = certificate_mutation::edge_proof(function, node, edge);
            for (std::uint32_t chunk = 0; chunk < left.resources.chunks.size(); ++chunk) {
                const resource::Chunk& held = left.resources.chunks[chunk];
                for (const resource::Contents& join : joins) {
                    if (held.version == join.version) {
                        continue;
                    }
                    resource::Certificate mutant = base.certificate;
                    std::vector<resource::EvidenceEntry> obligations = base.obligations;
                    auto& proof = mutant.functions.front().edges[position];
                    proof.steps.insert(proof.steps.begin(), resource::GhostStep{resource::Revise{chunk, join.version}});
                    const auto arriving = contents_of(held.version);
                    if (arriving && program.logical[arriving->value] == program.logical[join.value.value]) {
                        const auto owed = kernel::Proposition::equality(program.logical[join.value.value],
                                                                        variable_term(join.value.value),
                                                                        variable_term(arriving->value));
                        proof.discharges.insert(proof.discharges.begin(),
                                                resource::FromEvidence{static_cast<std::uint32_t>(obligations.size())});
                        obligations.push_back(
                            decided(*base.definitions, resource::closure(program, left.context, owed)));
                    }
                    certificate_mutation::put(base, tally,
                                              "the edge leaving node " + std::to_string(node) + " revises chunk " +
                                                  std::to_string(chunk) + " to version " +
                                                  std::to_string(join.version.value),
                                              mutant, obligations);
                }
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

// SPEC: MEM-017, MEM-020, MEM-021, MEM-061, MEM-062
CPPL_TEST(every_mutant_of_a_certificate_keeping_a_loop_value_invariant_is_rejected) {
    for (const std::string_view standard : resource_program_test::kStandards) {
        const auto unit = resource_program_test::lower(kBodies, standard);
        for (const std::string_view name : {"signed_counter", "in_step", "picked"}) {
            const Case base = lowered_case(*unit, name, standard);
            const resource::Verdict verdict = certificate_mutation::check(base, base.certificate, base.obligations);
            if (verdict.assurance != resource::Assurance::Checked) {
                cppl::testing::fail(__FILE__, __LINE__, base.name + " is not checked: " + verdict.refusal);
                continue;
            }
            CPPL_CHECK(!joins_of(base.certificate.functions.front().program).empty());
            Tally tally;
            forge_witnesses(base, tally);
            claim_head_facts(base, tally);
            name_twice(base, tally);
            rename_across_writes(base, tally);
            expect_every_mutant_rejected(base, tally);
        }
    }
}
