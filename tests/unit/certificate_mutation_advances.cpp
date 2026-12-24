// Forged advancing states of counted fills (SPEC.md MEM-018, MEM-057, MEM-061).
//
// The cases are certificates the producer made, with the kernel as its
// oracle, for lowered counted fills whose loop's head holds an array's
// elements `[S, c)` initialized and `[c, N)` as on entry, with term bounds.
// Each case passes through these mutant families:
//
// - Forged run bound: each split of an edge at a bound that is a term splits
//   one element further, and one element short, of it.
// - Forged head state: the plan the producer is given claims, at each node
//   that holds an initialized run with a term bound before an indeterminate
//   one, the initialized run one element longer, or the run after it
//   initialized: states no route brings. The producer is run on the forged
//   plan with the kernel as its oracle; where it makes a certificate, each
//   obligation is decided by the kernel and the certificate put to the
//   checker. A forged plan the producer cannot reach is refused by the
//   checker's own rules, which the producer applies.
// - Forced forget: each `Forget` of an edge is put on every other chunk the
//   edge leaves, so that a chunk that holds elements is taken as initialized.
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
#include "cppl/resource/terms.hpp"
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
namespace obligations = cppl::obligations;
using certificate_mutation::Case;
using certificate_mutation::Tally;
using Plan = std::vector<std::vector<obligations::PlannedChunk>>;

const char* const kBodies = "verified int filled()\n"
                            "{\n"
                            "    int a[4];\n"
                            "    for (unsigned i = 0u; i < 4u; ++i)\n"
                            "        a[i] = 1;\n"
                            "    return a[3];\n"
                            "}\n"
                            "verified unsigned after_first()\n"
                            "{\n"
                            "    unsigned a[4];\n"
                            "    a[0] = 7u;\n"
                            "    for (unsigned i = 1u; i < 4u; i = i + 1u)\n"
                            "        a[i] = 2u;\n"
                            "    return a[0] + a[3];\n"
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

// The plan the compile's gate gives, the bounds that move with a counter
// included (MEM-061).
Plan plan_of(const cppl::clangbridge::ResourceProgram& lowered) {
    Plan plan;
    for (const auto& live : lowered.live) {
        auto& entry = plan.emplace_back();
        for (const auto& object : live) {
            if (object.runs.empty()) {
                entry.push_back(obligations::PlannedChunk{object.region, object.state, object.version});
                continue;
            }
            for (const auto& run : object.runs) {
                entry.push_back(
                    obligations::PlannedChunk{object.region, run.state, run.version,
                                              obligations::PlannedLeaves{run.lo, run.hi, run.from, run.to}});
            }
        }
    }
    return plan;
}

// The certificate the producer makes of `program` for `plan`, its
// obligations decided by the kernel; the producer's refusal otherwise.
struct Produced {
    resource::Certificate certificate;
    std::vector<resource::EvidenceEntry> obligations;
    std::string refused;
};

Produced produce(const Case& base, const resource::Function& program, const Plan& plan) {
    Produced made;
    made.certificate.binding = base.certificate.binding;
    made.certificate.functions.push_back(resource::FunctionCertificate{program, {}, {}});
    const kernel::Context& definitions = *base.definitions;
    const obligations::Entailment entails = [&definitions](const kernel::Proposition& goal) {
        return proven(definitions, goal);
    };
    const auto produced = obligations::produce_certificate(made.certificate, definitions, 0, plan, 0, nullptr, entails);
    if (!produced) {
        made.refused = produced.error();
        return made;
    }
    for (const auto& goal : produced->obligations) {
        made.obligations.push_back(decided(definitions, goal));
    }
    return made;
}

struct Fill {
    Case base;
    Plan plan;
    resource::Function program;
};

Fill lowered_case(const resource_program_test::Lowered& unit, std::string_view name, std::string_view standard) {
    const auto& lowered = resource_program_test::program_of(unit, name);
    Fill fill;
    fill.base.name = "'" + std::string(name) + "' advancing a counted fill in " + std::string(standard);
    fill.base.certificate.binding = resource::Binding{
        std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
        std::string(kernel::kFormalCoreVersion), "c++ x86_64 memory-safe", certificate_mutation::digest()};
    fill.program = lowered.program;
    fill.program.contract.implementation = "sha256:test";
    fill.plan = plan_of(lowered);
    Produced produced = produce(fill.base, fill.program, fill.plan);
    if (!produced.refused.empty()) {
        cppl::testing::fail(__FILE__, __LINE__, fill.base.name + " has no certificate: " + produced.refused);
        return fill;
    }
    fill.base.certificate = std::move(produced.certificate);
    fill.base.obligations = std::move(produced.obligations);
    return fill;
}

// Each split at a term bound moved one element up, and one down.
void forge_run_bounds(const Case& base, Tally& tally) {
    const resource::FunctionCertificate& function = base.certificate.functions.front();
    for (std::size_t position = 0; position < function.edges.size(); ++position) {
        const auto& steps = function.edges[position].steps;
        for (std::size_t step = 0; step < steps.size(); ++step) {
            const auto* split = std::get_if<resource::SplitRange>(&steps[step]);
            if (split == nullptr || resource::integer_value(split->at).has_value()) {
                continue;
            }
            for (const kernel::Wide by : {kernel::Wide{1}, kernel::Wide{-1}}) {
                resource::Certificate mutant = base.certificate;
                std::get<resource::SplitRange>(mutant.functions.front().edges[position].steps[step]).at =
                    resource::plus(split->at, resource::integer(by));
                certificate_mutation::put(base, tally,
                                          "edge proof " + std::to_string(position) + " splits at its bound " +
                                              (by > 0 ? "plus" : "minus") + " one",
                                          mutant);
            }
        }
    }
}

// Each `Forget` of an edge put on each other chunk index in turn.
void force_forgets(const Case& base, Tally& tally) {
    const resource::FunctionCertificate& function = base.certificate.functions.front();
    for (std::size_t position = 0; position < function.edges.size(); ++position) {
        const auto& steps = function.edges[position].steps;
        for (std::size_t step = 0; step < steps.size(); ++step) {
            const auto* forget = std::get_if<resource::Forget>(&steps[step]);
            if (forget == nullptr) {
                continue;
            }
            for (std::uint32_t chunk = 0; chunk < 8; ++chunk) {
                if (chunk == forget->chunk) {
                    continue;
                }
                resource::Certificate mutant = base.certificate;
                std::get<resource::Forget>(mutant.functions.front().edges[position].steps[step]).chunk = chunk;
                certificate_mutation::put(
                    base, tally, "edge proof " + std::to_string(position) + " forgets chunk " + std::to_string(chunk),
                    mutant);
            }
        }
    }
}

// A head state the back edge does not bring, planned at each node that holds
// a run with a term bound, and produced on.
void forge_head_states(const Fill& fill, Tally& tally) {
    const Case& base = fill.base;
    const auto attempt = [&](const Plan& forged, const std::string& what) {
        Produced produced = produce(base, fill.program, forged);
        ++tally.mutants;
        if (!produced.refused.empty()) {
            return;
        }
        const resource::Verdict verdict = certificate_mutation::check(base, produced.certificate, produced.obligations);
        if (verdict.assurance != resource::Assurance::Rejected) {
            tally.accepted.push_back(base.name + ": " + what);
        }
    };
    for (std::size_t node = 0; node < fill.plan.size(); ++node) {
        const std::vector<obligations::PlannedChunk>& planned = fill.plan[node];
        for (std::size_t run = 0; run + 1 < planned.size(); ++run) {
            const obligations::PlannedChunk& low = planned[run];
            const obligations::PlannedChunk& high = planned[run + 1];
            // Only a claim that an indeterminate element is initialized: a
            // version alone names contents, and a join version may be given.
            if (!low.leaves || !high.leaves || low.region != high.region || !low.leaves->to ||
                low.state != resource::ObjectState::Initialized || high.state != resource::ObjectState::Indeterminate) {
                continue;
            }
            const std::string where = "the plan at node " + std::to_string(node) + " ";
            {
                Plan forged = fill.plan;
                const kernel::Term longer = resource::plus(*low.leaves->to, resource::integer(1));
                std::optional<obligations::PlannedLeaves>& below = forged[node][run].leaves;
                std::optional<obligations::PlannedLeaves>& above = forged[node][run + 1].leaves;
                CPPL_CHECK(below && above);
                below->to = longer;
                above->from = longer;
                attempt(forged, where + "initializes one element more");
            }
            {
                Plan forged = fill.plan;
                forged[node][run + 1].state = resource::ObjectState::Initialized;
                attempt(forged, where + "initializes the run after the initialized one");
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

// SPEC: MEM-018, MEM-020, MEM-057, MEM-061
CPPL_TEST(every_mutant_of_a_certificate_advancing_a_counted_fill_is_rejected) {
    for (const std::string_view standard : resource_program_test::kStandards) {
        const auto unit = resource_program_test::lower(kBodies, standard);
        for (const std::string_view name : {"filled", "after_first"}) {
            const Fill fill = lowered_case(*unit, name, standard);
            const resource::Verdict verdict =
                certificate_mutation::check(fill.base, fill.base.certificate, fill.base.obligations);
            if (verdict.assurance != resource::Assurance::Checked) {
                cppl::testing::fail(__FILE__, __LINE__, fill.base.name + " is not checked: " + verdict.refusal);
                continue;
            }
            Tally tally;
            forge_run_bounds(fill.base, tally);
            force_forgets(fill.base, tally);
            forge_head_states(fill, tally);
            expect_every_mutant_rejected(fill.base, tally);
            const bool some_mutant_tried = tally.skipped.empty() || tally.mutants > 0;
            CPPL_CHECK(some_mutant_tried);
        }
    }
}
