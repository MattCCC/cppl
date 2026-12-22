// Forged definedness (SPEC.md MEM-017, MEM-020, MEM-063).
//
// The cases are certificates the producer made for lowered bodies whose
// arithmetic the program requires to be defined: each `require` node owes its
// proposition, met by the context or by evidence the kernel proved. Each case
// passes first through every mutant family the other cases pass through, and
// then:
//
// - Each requirement's discharges dropped.
// - Each requirement's proposition replaced in the program by one that holds
//   always (a weakened requirement), by its operation's operands swapped, by
//   falsity and by each other requirement of the program, the certificate
//   kept: the evidence proves what the program no longer requires.
// - Each obligation a requirement cites replaced by evidence the kernel
//   decided for another proposition: the operands swapped, one that holds
//   always and each other requirement, closed over the same context.
// - Each requirement removed from the program, its predecessors led to its
//   successor and the certificate's proofs renumbered: the context after it
//   no longer holds what it added.
//
// Every mutant must be rejected. The certificate binds the program it
// carries, not the source: a certificate the producer makes for the program
// with a requirement removed is one of that other program, and it is
// checked. The compile certifies the program its lowering gave, verbatim,
// and that the lowering requires every condition C++ places on an operation
// is source-to-model correspondence (TRUST.md TCB-RES-002, TCB-RES-010); the
// last test pins this. Each case runs in C++17, C++20, C++23 and C++26.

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
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"
#include "resource_program_test_support.hpp"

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

const char* const kBodies = "verified int next(int x)\n"
                            "{\n"
                            "    if (x < 1000)\n"
                            "        return x + 1;\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int quotient(int a, int b)\n"
                            "{\n"
                            "    if (b > 0)\n"
                            "        return a / b;\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int stepped(int i)\n"
                            "{\n"
                            "    if (0 <= i && i < 3) {\n"
                            "        ++i;\n"
                            "        i -= 2;\n"
                            "        return i * 2;\n"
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

using Plan = std::vector<std::vector<cppl::obligations::PlannedChunk>>;

Plan plan_of(const cppl::clangbridge::ResourceProgram& lowered) {
    Plan plan;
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
    return plan;
}

Case produced_case(std::string name, resource::Function program, const Plan& plan) {
    Case made;
    made.name = std::move(name);
    made.certificate.binding = resource::Binding{
        std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
        std::string(kernel::kFormalCoreVersion), "c++ x86_64 memory-safe", certificate_mutation::digest()};
    program.contract.implementation = "sha256:test";
    made.certificate.functions.push_back(resource::FunctionCertificate{std::move(program), {}, {}});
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

std::vector<std::uint32_t> requirements(const resource::Function& program) {
    std::vector<std::uint32_t> found;
    for (std::uint32_t node = 0; node < program.nodes.size(); ++node) {
        if (std::holds_alternative<resource::Require>(program.nodes[node].operation)) {
            found.push_back(node);
        }
    }
    return found;
}

const kernel::Proposition& required_at(const resource::Function& program, std::uint32_t node) {
    return std::get<resource::Require>(program.nodes[node].operation).proposition;
}

// The proposition with the two operands of its operation swapped, where it
// is `op(a, b) == true`.
std::optional<kernel::Proposition> swapped(const kernel::Proposition& proposition) {
    const auto* equality = std::get_if<kernel::Eq>(&proposition.node);
    if (equality == nullptr) {
        return std::nullopt;
    }
    const auto* prim = std::get_if<kernel::Prim>(&equality->lhs.node);
    if (prim == nullptr || prim->arguments.size() != 2 || prim->arguments[0] == prim->arguments[1]) {
        return std::nullopt;
    }
    kernel::Prim other = *prim;
    std::swap(other.arguments[0], other.arguments[1]);
    return kernel::Proposition::equality(equality->type, kernel::Term{std::move(other)}, equality->rhs);
}

kernel::Proposition always() {
    const kernel::Term truth = kernel::Term::literal(kernel::kBoolean, 1);
    return kernel::Proposition::equality(kernel::Type{kernel::kBoolean}, truth, truth);
}

// What may stand for the requirement at `node`: each one different from it.
std::vector<std::pair<std::string, kernel::Proposition>> others(const resource::Function& program, std::uint32_t node) {
    const kernel::Proposition& own = required_at(program, node);
    std::vector<std::pair<std::string, kernel::Proposition>> found{{"one that holds always", always()},
                                                                   {"falsity", kernel::Proposition::falsity()}};
    if (auto other = swapped(own)) {
        found.emplace_back("its operands swapped", std::move(*other));
    }
    for (const std::uint32_t at : requirements(program)) {
        found.emplace_back("node " + std::to_string(at) + "'s", required_at(program, at));
    }
    std::erase_if(found, [&](const auto& entry) { return entry.second == own; });
    return found;
}

bool rejected(const Case& base, const resource::Certificate& mutant,
              const std::vector<resource::EvidenceEntry>& obligations) {
    return certificate_mutation::check(base, mutant, obligations).assurance == resource::Assurance::Rejected;
}

// The program and certificate with node `removed` taken out: each edge to it
// leads to its one successor, and every later node moves down by one.
resource::Certificate without(const resource::Certificate& certificate, std::uint32_t removed) {
    resource::Certificate mutant = certificate;
    resource::FunctionCertificate& function = mutant.functions.front();
    const std::uint32_t successor = function.program.nodes[removed].edges.front().target;
    const auto moved = [&](std::uint32_t target) {
        const std::uint32_t led = target == removed ? successor : target;
        return led > removed ? led - 1 : led;
    };
    function.program.nodes.erase(function.program.nodes.begin() + removed);
    for (auto& node : function.program.nodes) {
        for (auto& edge : node.edges) {
            edge.target = moved(edge.target);
        }
    }
    if (removed < function.nodes.size()) {
        function.nodes.erase(function.nodes.begin() + removed);
    }
    std::erase_if(function.edges, [&](const resource::EdgeProof& proof) { return proof.node == removed; });
    for (auto& proof : function.edges) {
        if (proof.node > removed) {
            --proof.node;
        }
    }
    return mutant;
}

void forge_requirements(const Case& base, Tally& tally) {
    const resource::FunctionCertificate& function = base.certificate.functions.front();
    const resource::Function& program = function.program;
    if (requirements(program).empty()) {
        cppl::testing::fail(__FILE__, __LINE__, base.name + " requires nothing");
    }
    for (const std::uint32_t node : requirements(program)) {
        const std::string at = "the requirement at node " + std::to_string(node);
        resource::Certificate dropped = base.certificate;
        dropped.functions.front().nodes[node].discharges.clear();
        certificate_mutation::put(base, tally, at + " without its proof", dropped, base.obligations);

        const std::string replaced_by = at + " replaced by ";
        for (const auto& [what, other] : others(program, node)) {
            resource::Certificate replaced = base.certificate;
            replaced.functions.front().program.nodes[node].operation = resource::Require{other};
            certificate_mutation::put(base, tally, replaced_by + what, replaced, base.obligations);
        }

        const std::string cites = at + " cites evidence for ";
        const kernel::Proposition& own = required_at(program, node);
        const auto& context = function.nodes[node].input.context;
        for (const resource::Discharge& discharge : function.nodes[node].discharges) {
            const auto* cited = std::get_if<resource::FromEvidence>(&discharge);
            if (cited == nullptr) {
                continue;
            }
            for (const auto& [what, other] : others(program, node)) {
                auto obligations = base.obligations;
                obligations[cited->obligation] = decided(*base.definitions, resource::closure(program, context, other));
                if (obligations[cited->obligation].goal == resource::closure(program, context, own)) {
                    tally.skip("evidence for the same closure");
                    continue;
                }
                certificate_mutation::put(base, tally, cites + what, base.certificate, obligations);
            }
        }

        if (!rejected(base, without(base.certificate, node), base.obligations)) {
            tally.accepted.push_back(base.name + ": " + at + " removed");
        }
        ++tally.mutants;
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

// SPEC: MEM-017, MEM-020, MEM-021, MEM-063
CPPL_TEST(every_mutant_of_a_certificate_requiring_definedness_is_rejected) {
    for (const std::string_view standard : resource_program_test::kStandards) {
        const auto unit = resource_program_test::lower(kBodies, standard);
        for (const std::string_view name : {"next", "quotient", "stepped"}) {
            const auto& lowered = resource_program_test::program_of(*unit, name);
            const Case base =
                produced_case("'" + std::string(name) + "' requiring definedness in " + std::string(standard),
                              lowered.program, plan_of(lowered));
            const resource::Verdict verdict = certificate_mutation::check(base, base.certificate, base.obligations);
            if (verdict.assurance != resource::Assurance::Checked) {
                cppl::testing::fail(__FILE__, __LINE__, base.name + " is not checked: " + verdict.refusal);
                continue;
            }
            Tally tally;
            certificate_mutation::mutate_nodes(base, tally);
            certificate_mutation::mutate_edges(base, tally);
            certificate_mutation::mutate_identities(base, tally);
            certificate_mutation::mutate_text(base, tally);
            forge_requirements(base, tally);
            expect_every_mutant_rejected(base, tally);
        }
    }
}

// SPEC: MEM-063
// The certificate binds the program it carries. With a requirement removed
// the program is another one, whose own certificate the producer makes and
// the checker accepts: the removal is caught by the compile certifying the
// program its lowering gave, not by the checker (TRUST.md TCB-RES-010).
CPPL_TEST(a_certificate_binds_the_program_it_carries) {
    for (const std::string_view standard : resource_program_test::kStandards) {
        const auto unit = resource_program_test::lower(kBodies, standard);
        const auto& lowered = resource_program_test::program_of(*unit, "next");
        const auto found = requirements(lowered.program);
        CPPL_CHECK_EQ(found.size(), std::size_t{1});
        if (found.empty()) {
            continue;
        }
        resource::Certificate carrying;
        carrying.functions.push_back(resource::FunctionCertificate{lowered.program, {}, {}});
        const resource::Function stripped = without(carrying, found.front()).functions.front().program;
        Plan plan = plan_of(lowered);
        plan.erase(plan.begin() + found.front());
        const Case other = produced_case("'next' without its requirement in " + std::string(standard), stripped, plan);
        CPPL_CHECK(certificate_mutation::check(other, other.certificate, other.obligations).assurance ==
                   resource::Assurance::Checked);
        CPPL_CHECK(!(other.certificate.functions.front().program.nodes == lowered.program.nodes));
    }
}
