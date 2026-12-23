// Arrays a loop initializes as its counter advances (SPEC.md MEM-057,
// MEM-061).
//
// A counted loop `i < E`, its counter entering with a literal and stepped by
// one, that writes `a[i]` on every route through its body, holds at its head
// the elements below the counter initialized and the rest as they were: the
// head's runs are bounded by the term of the head's variable, the entry brings
// an empty initialized range, each back edge joins the element written to it,
// and the exit by the condition holds every element below `E` initialized,
// so a later read of any of them is Checked. Each body is lowered by the
// bridge under the profile, its certificate produced with the kernel as the
// oracle the compile's gate gives the producer, every cited proposition put
// to the kernel, and the independent checker decides; the compile's gate
// decides the same body. The twins are refused by the checker, never by the
// lowering: an element skipped on one route, a fill from 1 and a read of
// element 0, a read past a partial fill, a write of `a[i + 1]`, a counter
// stepped by two, and a signed sum of elements whose values no fact bounds.
// Each case runs in C++17, C++20, C++23 and C++26.
//
// SPEC: MEM-011, MEM-018, MEM-020, MEM-057, MEM-061, MEM-062, MEM-063
// TRUST.md TCB-MEM-006

#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"
#include "resource_gate.hpp"
#include "resource_meet_facts.hpp"
#include "resource_program_test_support.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

using namespace cppl;
using namespace resource_program_test;

namespace {

const std::string kDigest(64, 'a');
const std::string kConfiguration = "x86_64-unknown-linux-gnu;c++;memory-safe";

using Plan = std::vector<std::vector<obligations::PlannedChunk>>;

std::string named(std::string_view name, std::string_view standard) {
    return "'" + std::string(name) + "' in " + std::string(standard);
}

// The plan of a lowered program, a run's bounds the terms the lowering gave
// them where it gave any.
Plan plan_of(const clangbridge::ResourceProgram& lowered) {
    Plan plan;
    for (const auto& live : lowered.live) {
        auto& entry = plan.emplace_back();
        for (const auto& object : live) {
            if (object.guarded) {
                continue;
            }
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

// What the checker decided of one function, its certificate produced with the
// kernel as the oracle.
struct Decided {
    std::expected<obligations::ProducedCertificate, std::string> produced = std::unexpected("not produced");
    resource::Verdict verdict;
};

Decided decide(const clangbridge::ResourceProgram& lowered) {
    Decided decided;
    const kernel::Context definitions;
    const obligations::Entailment entails = driver::detail::kernel_entailment(definitions);
    resource::Certificate certificate;
    certificate.binding =
        resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                          std::string(kernel::kFormalCoreVersion), "c++ x86_64 memory-safe", kDigest};
    resource::Function program = lowered.program;
    program.contract.implementation = "sha256:test";
    certificate.functions.push_back(resource::FunctionCertificate{std::move(program), {}, {}});
    const Plan plan = plan_of(lowered);
    decided.produced = obligations::produce_certificate(certificate, definitions, 0, plan, 0, nullptr, entails);
    if (!decided.produced) {
        return decided;
    }
    resource::Evidence evidence;
    evidence.digest = kDigest;
    evidence.context = &definitions;
    for (const auto& goal : decided.produced->obligations) {
        resource::EvidenceEntry entry{goal, resource::EvidenceEntry::Status::Unproven, {}};
        if (entails(goal)) {
            entry.status = resource::EvidenceEntry::Status::Proven;
        }
        evidence.obligations.push_back(std::move(entry));
    }
    decided.verdict = resource::check(certificate, evidence);
    return decided;
}

// The compile's gate over one function, as profile_domain.cpp puts a unit's
// lowered functions to it.
std::expected<void, std::string> gate(const Lowered& lowered, std::string_view name) {
    const std::vector<driver::detail::RuntimeFunction> functions{driver::detail::RuntimeFunction{
        &program_of(lowered, name), std::string(name), {}, function_named(lowered, name).usr, {}}};
    return driver::detail::certify_runtime_unit(functions, kDigest, kConfiguration).front();
}

const clangbridge::ResourceProgram* lowered_program(const Lowered& lowered, std::string_view name,
                                                    std::string_view standard, int line) {
    const auto& function = function_named(lowered, name);
    if (!function.resource_program.has_value()) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " was not lowered: " +
                          (function.resource_refusal ? function.resource_refusal->message : "nothing"));
        return nullptr;
    }
    return &*function.resource_program;
}

// Whether some node's plan holds a run whose bound is a term: the head of a
// loop the lowering planned advancing.
bool advances(const clangbridge::ResourceProgram& program) {
    return std::ranges::any_of(program.live, [](const std::vector<clangbridge::LiveObject>& live) {
        return std::ranges::any_of(live, [](const clangbridge::LiveObject& object) {
            return std::ranges::any_of(object.runs, [](const clangbridge::LiveRun& run) {
                return run.from.has_value() || run.to.has_value();
            });
        });
    });
}

// Lowered advancing (or not, as `advancing` says), Checked by the checker with
// every assumption discharged, and covered by the compile's gate.
void expect_checked(const Lowered& lowered, std::string_view name, bool advancing, std::string_view standard,
                    int line) {
    const auto* program = lowered_program(lowered, name, standard, line);
    if (program == nullptr) {
        return;
    }
    if (advances(*program) != advancing) {
        testing::fail(__FILE__, line,
                      named(name, standard) + (advancing ? " is not planned advancing" : " is planned advancing"));
    }
    const Decided decided = decide(*program);
    if (!decided.produced) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " has no certificate: " + decided.produced.error() + "\n" +
                          listing(program->program));
        return;
    }
    if (decided.verdict.assurance != resource::Assurance::Checked || !decided.verdict.assumptions.empty()) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " is not checked: " + decided.verdict.refusal + "\n" +
                          listing(program->program));
    }
    if (const auto judged = gate(lowered, name); !judged) {
        testing::fail(__FILE__, line, named(name, standard) + " is not covered: " + judged.error());
    }
}

// Lowered, and refused by the checker's rule `rule`, which the producer applies
// as it makes the certificate, and by the gate.
void expect_refused(const Lowered& lowered, std::string_view name, std::string_view rule, std::string_view standard,
                    int line) {
    const auto* program = lowered_program(lowered, name, standard, line);
    if (program == nullptr) {
        return;
    }
    const Decided decided = decide(*program);
    const std::string refusal = decided.produced ? decided.verdict.refusal : decided.produced.error();
    if (decided.produced && decided.verdict.assurance != resource::Assurance::Rejected) {
        testing::fail(__FILE__, line, named(name, standard) + " was not refused");
        return;
    }
    if (refusal.find(rule) == std::string::npos) {
        testing::fail(__FILE__, line, named(name, standard) + " was refused otherwise: " + refusal);
    }
    if (gate(lowered, name)) {
        testing::fail(__FILE__, line, named(name, standard) + " is covered by the gate");
    }
}

} // namespace

// A counted fill of an array leaves every element below its bound
// initialized: a `for` and a `while`, unsigned and signed counters, `++i`,
// `i += 1` and `i = i + 1`, a fill from 1 after element 0 was written, a
// partial fill read below its bound, a body writing the element on both
// routes of an `if`, and the element read back in the same iteration.
CPPL_TEST(counted_fills_initialize_their_arrays) {
    const char* const source = "verified int filled()\n"
                               "{\n"
                               "    int a[4];\n"
                               "    for (unsigned i = 0u; i < 4u; ++i)\n"
                               "        a[i] = 0;\n"
                               "    return a[3];\n"
                               "}\n"
                               "verified unsigned summed()\n"
                               "{\n"
                               "    unsigned a[4];\n"
                               "    for (int i = 0; i < 4; i += 1)\n"
                               "        a[i] = 1u;\n"
                               "    unsigned total = 0u;\n"
                               "    for (unsigned j = 0u; j < 4u; ++j)\n"
                               "        total = total + a[j];\n"
                               "    return total;\n"
                               "}\n"
                               "verified unsigned waited()\n"
                               "{\n"
                               "    unsigned a[3];\n"
                               "    unsigned i = 0u;\n"
                               "    while (i < 3u) {\n"
                               "        a[i] = i;\n"
                               "        i = i + 1u;\n"
                               "    }\n"
                               "    return a[2];\n"
                               "}\n"
                               "verified int after_first()\n"
                               "{\n"
                               "    int a[4];\n"
                               "    a[0] = 7;\n"
                               "    for (unsigned i = 1u; i < 4u; ++i)\n"
                               "        a[i] = 1;\n"
                               "    return a[0];\n"
                               "}\n"
                               "verified int partly()\n"
                               "{\n"
                               "    int a[4];\n"
                               "    for (unsigned i = 0u; i < 2u; ++i)\n"
                               "        a[i] = 1;\n"
                               "    return a[1];\n"
                               "}\n"
                               "verified int both(int c)\n"
                               "{\n"
                               "    int a[4];\n"
                               "    for (unsigned i = 0u; i < 4u; ++i) {\n"
                               "        if (c > 0)\n"
                               "            a[i] = 1;\n"
                               "        else\n"
                               "            a[i] = 2;\n"
                               "    }\n"
                               "    return a[2];\n"
                               "}\n"
                               "verified int read_back()\n"
                               "{\n"
                               "    int a[4];\n"
                               "    int last = 0;\n"
                               "    for (unsigned i = 0u; i < 4u; ++i) {\n"
                               "        a[i] = 3;\n"
                               "        last = a[i];\n"
                               "    }\n"
                               "    return last;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        expect_checked(*lowered, "filled", true, standard, __LINE__);
        expect_checked(*lowered, "summed", true, standard, __LINE__);
        expect_checked(*lowered, "waited", true, standard, __LINE__);
        expect_checked(*lowered, "after_first", true, standard, __LINE__);
        expect_checked(*lowered, "partly", true, standard, __LINE__);
        expect_checked(*lowered, "both", true, standard, __LINE__);
        expect_checked(*lowered, "read_back", true, standard, __LINE__);
    }
}

// The twins: the checker refuses the read the fill does not make defined.
// An element skipped on one route, or a counter stepped by two, is no counted
// fill, and the array is rejoined at the head (MEM-057); a fill from 1 leaves
// element 0 as it was; a partial fill leaves the elements past its bound; a
// write one past the counter is no fill and its last write is out of bounds.
CPPL_TEST(fills_that_leave_elements_indeterminate_are_refused_by_the_checker) {
    const char* const source = "verified int skipped(int c)\n"
                               "{\n"
                               "    int a[4];\n"
                               "    for (unsigned i = 0u; i < 4u; ++i) {\n"
                               "        if (c > 0)\n"
                               "            a[i] = 1;\n"
                               "    }\n"
                               "    return a[2];\n"
                               "}\n"
                               "verified int from_one()\n"
                               "{\n"
                               "    int a[4];\n"
                               "    for (unsigned i = 1u; i < 4u; ++i)\n"
                               "        a[i] = 1;\n"
                               "    return a[0];\n"
                               "}\n"
                               "verified int past_partial()\n"
                               "{\n"
                               "    int a[4];\n"
                               "    for (unsigned i = 0u; i < 2u; ++i)\n"
                               "        a[i] = 1;\n"
                               "    return a[2];\n"
                               "}\n"
                               "verified int one_ahead()\n"
                               "{\n"
                               "    int a[4];\n"
                               "    for (unsigned i = 0u; i < 4u; ++i)\n"
                               "        a[i + 1u] = 1;\n"
                               "    return 0;\n"
                               "}\n"
                               "verified int by_two()\n"
                               "{\n"
                               "    int a[4];\n"
                               "    for (unsigned i = 0u; i < 4u; i += 2u)\n"
                               "        a[i] = 1;\n"
                               "    return a[1];\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        expect_refused(*lowered, "skipped", "MEM-011", standard, __LINE__);
        expect_refused(*lowered, "from_one", "MEM-011", standard, __LINE__);
        expect_refused(*lowered, "past_partial", "MEM-011", standard, __LINE__);
        expect_refused(*lowered, "one_ahead", "MEM-020", standard, __LINE__);
        expect_refused(*lowered, "by_two", "MEM-011", standard, __LINE__);
    }
}

// A fill makes its elements defined to read and says nothing of the values
// read (MEM-062), so a signed sum of them owes that it fits (MEM-063) and
// nothing proves it, though this one does.
CPPL_TEST(a_signed_sum_of_filled_elements_owes_that_it_fits) {
    const char* const source = "verified int summed()\n"
                               "{\n"
                               "    int a[4];\n"
                               "    for (int i = 0; i < 4; i += 1)\n"
                               "        a[i] = i;\n"
                               "    int total = 0;\n"
                               "    for (unsigned j = 0u; j < 4u; ++j)\n"
                               "        total = total + a[j];\n"
                               "    return total;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        expect_refused(*lowered, "summed", "MEM-020", standard, __LINE__);
    }
}
