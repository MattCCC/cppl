// Loop value invariants of the resource program (SPEC.md MEM-061, MEM-062).
//
// Where routes meet, and at a loop's head, the contents of a scalar object
// are named by a variable each route assigns what it arrives with; the
// producer proposes facts over those variables and keeps those every route
// entails, so what the head keeps is an invariant of the loop. Each body is
// lowered by the bridge under the profile, its certificate is produced with
// the kernel as the oracle the compile's gate gives the producer, every cited
// proposition is put to the kernel, and the independent checker decides; the
// compile's gate decides the same body, and where it refuses one, its reason
// names the loop whose head did not keep the fact the unproven obligation
// needed, and the route that did not bring it. Real counted loops over
// arrays are Checked: unsigned and signed counters stepped by `++i`,
// `i += 1` and `i = i + 1`, a count down to zero, two counters in step and
// two in opposite directions, a sum over an initialized array, nested loops
// with a two-index computation, a meet with no loop after an `if` with no
// `else`, and a `while` whose bound is a parameter tested before the loop.
// Their twins are refused by the checker, never by the lowering: a bound off
// by one, a counter the body writes too, a second counter stepped by a
// parameter, an element written one past the counter, a signed counter that
// overflows, a fact true at the entry that the back edge breaks, and a
// relation no candidate states. Each case runs in C++17, C++20, C++23 and
// C++26.
//
// SPEC: MEM-011, MEM-020, MEM-021, MEM-050, MEM-057, MEM-061, MEM-062, MEM-063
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

#include <cstddef>
#include <expected>
#include <optional>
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

// The plan of a lowered program: one chunk per scalar, one per run of an
// array's elements, and none for an object whose resources are guarded.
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
                entry.push_back(obligations::PlannedChunk{object.region, run.state, run.version,
                                                          obligations::PlannedLeaves{run.lo, run.hi}});
            }
        }
    }
    return plan;
}

// What the checker decided of one function, its certificate produced with the
// kernel as the oracle, and the fact a meet gave up that the first unproven
// obligation needed, if one did.
struct Decided {
    std::expected<obligations::ProducedCertificate, std::string> produced = std::unexpected("not produced");
    resource::Verdict verdict;
    std::optional<obligations::Unkept> needed;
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
    decided.needed = obligations::needed_fact(certificate.functions[0].program, *decided.produced, entails);
    return decided;
}

// The compile's gate over one function, as profile_domain.cpp puts a unit's
// lowered functions to it.
std::expected<void, std::string> gate(const Lowered& lowered, std::string_view name) {
    const std::vector<driver::detail::RuntimeFunction> functions{driver::detail::RuntimeFunction{
        &program_of(lowered, name), std::string(name), {}, function_named(lowered, name).usr, {}}};
    return driver::detail::certify_runtime_unit(functions, kDigest, kConfiguration).front();
}

// Lowered, Checked by the checker with every assumption discharged, and
// covered by the compile's gate.
void expect_checked(const Lowered& lowered, std::string_view name, std::string_view standard, int line) {
    const auto& function = function_named(lowered, name);
    if (!function.resource_program.has_value()) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " was not lowered: " +
                          (function.resource_refusal ? function.resource_refusal->message : "nothing"));
        return;
    }
    const Decided decided = decide(*function.resource_program);
    if (!decided.produced) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " has no certificate: " + decided.produced.error() + "\n" +
                          listing(function.resource_program->program));
        return;
    }
    if (decided.verdict.assurance != resource::Assurance::Checked || !decided.verdict.assumptions.empty()) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " is not checked: " + decided.verdict.refusal + "\n" +
                          listing(function.resource_program->program));
    }
    if (const auto judged = gate(lowered, name); !judged) {
        testing::fail(__FILE__, line, named(name, standard) + " is not covered: " + judged.error());
    }
}

// Lowered, refused by the checker's rule `rule`, and refused by the compile's
// gate with a reason that names the loop at `loop_line` and the route that
// did not bring the fact its head gave up (MEM-061).
void expect_refused(const Lowered& lowered, std::string_view name, std::string_view rule, unsigned loop_line,
                    std::string_view standard, int line) {
    const auto& function = function_named(lowered, name);
    if (!function.resource_program.has_value()) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " was refused by the lowering, not the checker: " +
                          (function.resource_refusal ? function.resource_refusal->message : "nothing"));
        return;
    }
    const Decided decided = decide(*function.resource_program);
    const std::string refusal = decided.produced ? decided.verdict.refusal : decided.produced.error();
    if (decided.produced && decided.verdict.assurance != resource::Assurance::Rejected) {
        testing::fail(__FILE__, line, named(name, standard) + " was not refused");
        return;
    }
    if (refusal.find(rule) == std::string::npos) {
        testing::fail(__FILE__, line, named(name, standard) + " was refused otherwise: " + refusal);
    }
    const auto& locations = function.resource_program->locations;
    if (!decided.needed || decided.needed->meet >= locations.size() ||
        locations[decided.needed->meet].line != loop_line) {
        testing::fail(__FILE__, line, named(name, standard) + " names no fact the loop's head gave up");
    }
    const auto judged = gate(lowered, name);
    const std::string loop = "the head of the loop at main.cpp:" + std::to_string(loop_line) + ":";
    if (judged || judged.error().find(loop) == std::string::npos ||
        judged.error().find("does not bring it (SPEC.md MEM-061)") == std::string::npos) {
        testing::fail(__FILE__, line,
                      named(name, standard) +
                          " is not refused naming its loop: " + (judged ? std::string("covered") : judged.error()));
    }
}

} // namespace

// Counted loops whose subscripts the loop's condition and its head's value
// invariant bound: every counter step the lowering models, a signed counter
// that needs its lower bound kept, a count down to zero and two counters in
// step, which needs their equality kept.
CPPL_TEST(counted_loops_over_arrays_are_checked) {
    const char* const source = "verified unsigned summed()\n"
                               "{\n"
                               "    unsigned a[4] = {1u, 2u, 3u, 4u};\n"
                               "    unsigned total = 0u;\n"
                               "    for (unsigned i = 0u; i < 4u; ++i)\n"
                               "        total = total + a[i];\n"
                               "    return total;\n"
                               "}\n"
                               "verified int signed_counter()\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    int last = 0;\n"
                               "    for (int i = 0; i < 4; ++i)\n"
                               "        last = a[i];\n"
                               "    return last;\n"
                               "}\n"
                               "verified int added()\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    int last = 0;\n"
                               "    for (unsigned i = 0u; i < 4u; i += 1u)\n"
                               "        last = a[i];\n"
                               "    return last;\n"
                               "}\n"
                               "verified int assigned()\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    int last = 0;\n"
                               "    for (int i = 0; i < 4; i = i + 1)\n"
                               "        last = a[i];\n"
                               "    return last;\n"
                               "}\n"
                               "verified int counts_down()\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    int last = 0;\n"
                               "    int i = 3;\n"
                               "    while (i >= 0) {\n"
                               "        last = a[i];\n"
                               "        i = i - 1;\n"
                               "    }\n"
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
                               "verified int opposite()\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    int last = 0;\n"
                               "    int j = 3;\n"
                               "    for (int i = 0; i < 4; ++i) {\n"
                               "        last = a[j];\n"
                               "        j = j - 1;\n"
                               "    }\n"
                               "    return last;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        expect_checked(*lowered, "summed", standard, __LINE__);
        expect_checked(*lowered, "signed_counter", standard, __LINE__);
        expect_checked(*lowered, "added", standard, __LINE__);
        expect_checked(*lowered, "assigned", standard, __LINE__);
        expect_checked(*lowered, "counts_down", standard, __LINE__);
        expect_checked(*lowered, "in_step", standard, __LINE__);
        // `i + j == 3`, over the mathematical integers.
        expect_checked(*lowered, "opposite", standard, __LINE__);
    }
}

// Nested loops computing one index from both counters, a meet with no loop
// whose join needs a bound kept, and a loop bounded by a parameter the body
// tested before it.
CPPL_TEST(meets_keep_the_facts_every_route_entails) {
    const char* const source = "verified int nested()\n"
                               "{\n"
                               "    int a[6] = {};\n"
                               "    int last = 0;\n"
                               "    for (unsigned i = 0u; i < 2u; ++i)\n"
                               "        for (unsigned j = 0u; j < 3u; ++j)\n"
                               "            last = a[i * 3u + j];\n"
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
                               "}\n"
                               "verified int scanned(unsigned n)\n"
                               "{\n"
                               "    int a[8] = {};\n"
                               "    if (n > 8u)\n"
                               "        return 0;\n"
                               "    int last = 0;\n"
                               "    unsigned i = 0u;\n"
                               "    while (i < n) {\n"
                               "        last = a[i];\n"
                               "        i = i + 1u;\n"
                               "    }\n"
                               "    return last;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        expect_checked(*lowered, "nested", standard, __LINE__);
        expect_checked(*lowered, "picked", standard, __LINE__);
        expect_checked(*lowered, "scanned", standard, __LINE__);
    }
}

// The twins: each is lowered, and the fact its subscript or its increment
// needs is one the loop's head does not keep, because a back edge does not
// bring it. The checker refuses the obligation the kernel did not prove
// (MEM-020), and the gate names the loop and the route.
CPPL_TEST(facts_a_back_edge_does_not_bring_are_refused) {
    const char* const source = "verified int off_by_one()\n"                // 1
                               "{\n"                                        // 2
                               "    int a[4] = {};\n"                       // 3
                               "    int last = 0;\n"                        // 4
                               "    for (unsigned i = 0u; i <= 4u; ++i)\n"  // 5
                               "        last = a[i];\n"                     // 6
                               "    return last;\n"                         // 7
                               "}\n"                                        // 8
                               "verified int written_in_body()\n"           // 9
                               "{\n"                                        // 10
                               "    int a[4] = {};\n"                       // 11
                               "    int last = 0;\n"                        // 12
                               "    for (unsigned i = 0u; i < 4u; ++i) {\n" // 13
                               "        i = i + 1u;\n"                      // 14
                               "        last = a[i];\n"                     // 15
                               "    }\n"                                    // 16
                               "    return last;\n"                         // 17
                               "}\n"                                        // 18
                               "verified int stepped_by(unsigned k)\n"      // 19
                               "{\n"                                        // 20
                               "    int a[4] = {};\n"                       // 21
                               "    int last = 0;\n"                        // 22
                               "    unsigned j = 0u;\n"                     // 23
                               "    for (unsigned i = 0u; i < 4u; ++i) {\n" // 24
                               "        last = a[j];\n"                     // 25
                               "        j = j + k;\n"                       // 26
                               "    }\n"                                    // 27
                               "    return last;\n"                         // 28
                               "}\n"                                        // 29
                               "verified int one_past()\n"                  // 30
                               "{\n"                                        // 31
                               "    int a[4] = {};\n"                       // 32
                               "    for (unsigned i = 0u; i < 4u; ++i)\n"   // 33
                               "        a[i + 1u] = 0;\n"                   // 34
                               "    return a[0];\n"                         // 35
                               "}\n"                                        // 36
                               "verified int overflows(int n)\n"            // 37
                               "{\n"                                        // 38
                               "    int last = 0;\n"                        // 39
                               "    for (int i = 0; i <= n; ++i)\n"         // 40
                               "        last = i;\n"                        // 41
                               "    return last;\n"                         // 42
                               "}\n"                                        // 43
                               "verified int broken()\n"                    // 44
                               "{\n"                                        // 45
                               "    int a[4] = {};\n"                       // 46
                               "    int last = 0;\n"                        // 47
                               "    unsigned i = 0u;\n"                     // 48
                               "    unsigned j = 3u;\n"                     // 49
                               "    while (i < 4u) {\n"                     // 50
                               "        last = a[j];\n"                     // 51
                               "        j = j + 1u;\n"                      // 52
                               "        i = i + 1u;\n"                      // 53
                               "    }\n"                                    // 54
                               "    return last;\n"                         // 55
                               "}\n";                                       // 56
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        expect_refused(*lowered, "off_by_one", "MEM-020", 5, standard, __LINE__);
        expect_refused(*lowered, "written_in_body", "MEM-020", 13, standard, __LINE__);
        expect_refused(*lowered, "stepped_by", "MEM-020", 24, standard, __LINE__);
        expect_refused(*lowered, "one_past", "MEM-020", 33, standard, __LINE__);
        expect_refused(*lowered, "overflows", "MEM-020", 40, standard, __LINE__);
        expect_refused(*lowered, "broken", "MEM-020", 50, standard, __LINE__);
    }
}

// A relation no candidate states: `j == 2 * i`, which bounds `j` where the
// bound of `i` does. The head keeps no bound above `j`, so the addition's
// definedness is not proven (MEM-063), and the refusal names the loop
// (loop_relation.cpp at compile level).
CPPL_TEST(a_relation_the_producer_does_not_propose_is_refused) {
    const char* const source = "verified int doubled(int n)\n"     // 1
                               "{\n"                               // 2
                               "    if (n < 0)\n"                  // 3
                               "        return 0;\n"               // 4
                               "    if (n > 1000)\n"               // 5
                               "        return 0;\n"               // 6
                               "    int j = 0;\n"                  // 7
                               "    for (int i = 0; i < n; ++i)\n" // 8
                               "        j = j + 2;\n"              // 9
                               "    return j;\n"                   // 10
                               "}\n";                              // 11
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        expect_refused(*lowered, "doubled", "MEM-020", 8, standard, __LINE__);
        // The fact given up is spelled as C++ spells it, by the names of the
        // objects whose contents its variables are at the head; text only.
        const auto judged = gate(*lowered, "doubled");
        const std::string reason = judged ? std::string() : judged.error();
        const std::size_t kept = reason.find("does not keep ");
        const std::size_t route = reason.find(": the route from", kept);
        const std::string fact =
            kept == std::string::npos || route == std::string::npos ? "" : reason.substr(kept + 14, route - kept - 14);
        if (fact.find('j') == std::string::npos || fact.find('#') != std::string::npos) {
            testing::fail(__FILE__, __LINE__, named("doubled", standard) + " names the fact otherwise: " + reason);
        }
    }
}
