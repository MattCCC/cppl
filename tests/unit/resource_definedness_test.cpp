// The definedness of the values a body computes under the memory safety
// profile (SPEC.md MEM-063).
//
// Before a signed `+`, `-`, `*` or unary `-`, a `/` or `%`, an integral
// conversion to a signed type, an increment, a decrement and a compound
// assignment, the program requires the condition under which C++ defines the
// operation; the checker owes it there and the kernel proves it from what the
// body established, or the function is not covered. Each accepted body here
// is covered by the compile's gate, with no assumption; each refused twin
// differs in one thing, and the gate's reason names MEM-063 and the
// operation whose definedness the kernel did not prove. A subscript past the
// bound after an increment is refused by the bound (MEM-020), not by the
// increment, and a counted loop whose counter is signed is refused for want
// of a loop value invariant. What the lowering still refuses is refused by
// name. Each case runs in C++17, C++20, C++23 and C++26.
//
// SPEC: MEM-017, MEM-020, MEM-052, MEM-062, MEM-063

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
#include "cppl/resource/terms.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"
#include "resource_gate.hpp"
#include "resource_program_test_support.hpp"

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

std::string named(std::string_view name, std::string_view standard) {
    return "'" + std::string(name) + "' in " + std::string(standard);
}

bool lowered_to_program(const Lowered& lowered, std::string_view name, std::string_view standard, int line) {
    const auto& function = function_named(lowered, name);
    if (function.resource_program.has_value()) {
        return true;
    }
    testing::fail(__FILE__, line,
                  named(name, standard) + " has no program: " +
                      (function.resource_refusal ? function.resource_refusal->message : "nothing"));
    return false;
}

// The compile's gate over one function, as profile_domain.cpp puts a unit's
// lowered functions to it.
std::expected<void, std::string> gate(const Lowered& lowered, std::string_view name) {
    const std::vector<driver::detail::RuntimeFunction> functions{driver::detail::RuntimeFunction{
        &program_of(lowered, name), std::string(name), {}, function_named(lowered, name).usr, {}}};
    return driver::detail::certify_runtime_unit(functions, kDigest, kConfiguration).front();
}

void expect_covered(const Lowered& lowered, std::string_view name, std::string_view standard, int line) {
    if (!lowered_to_program(lowered, name, standard, line)) {
        return;
    }
    // An unsigned increment owes nothing; every other body requires its
    // operations' definedness.
    const bool requires_something = !program_of(lowered, name).requirements.empty();
    if (requires_something == (name == "stepped")) {
        testing::fail(__FILE__, line,
                      named(name, standard) + (requires_something ? " requires something" : " requires nothing"));
    }
    if (const auto judged = gate(lowered, name); !judged) {
        testing::fail(__FILE__, line, named(name, standard) + " is not covered: " + judged.error());
    }
}

// Refused by the gate because the kernel did not prove the definedness of
// `operation`.
void expect_undefined(const Lowered& lowered, std::string_view name, std::string_view operation,
                      std::string_view standard, int line) {
    if (!lowered_to_program(lowered, name, standard, line)) {
        return;
    }
    const auto judged = gate(lowered, name);
    const std::string expected = "SPEC.md MEM-063: the definedness of " + std::string(operation) + " at ";
    if (judged || !judged.error().starts_with(expected) ||
        judged.error().find(" is not proven: ") == std::string::npos) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " is not refused for " + std::string(operation) + ": " +
                          (judged ? std::string("covered") : judged.error()));
    }
}

void expect_refusal(const Lowered& lowered, std::string_view name, std::string_view rule, std::string_view says,
                    std::string_view standard, int line) {
    const auto& function = function_named(lowered, name);
    if (!function.resource_refusal || function.resource_refusal->rule != rule ||
        function.resource_refusal->message.find(says) == std::string::npos) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " is not refused under " + std::string(rule) + " saying '" +
                          std::string(says) + "': " +
                          (function.resource_refusal
                               ? function.resource_refusal->rule + ": " + function.resource_refusal->message
                               : std::string("lowered")));
    }
}

using Plan = std::vector<std::vector<obligations::PlannedChunk>>;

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

// The certificate the producer makes, its obligations put to the kernel and
// the whole to the checker, with no gate: for a loop, which the gate covers
// only where the ordinary verification proves it ends (MEM-060).
resource::Verdict decide(const clangbridge::ResourceProgram& lowered) {
    const kernel::Context definitions;
    resource::Certificate certificate;
    certificate.binding =
        resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                          std::string(kernel::kFormalCoreVersion), "c++ x86_64 memory-safe", kDigest};
    resource::Function program = lowered.program;
    program.contract.implementation = "sha256:test";
    certificate.functions.push_back(resource::FunctionCertificate{std::move(program), {}, {}});
    const auto produced = obligations::produce_certificate(certificate, definitions, 0, plan_of(lowered), 0);
    if (!produced) {
        resource::Verdict refused;
        refused.assurance = resource::Assurance::Rejected;
        refused.refusal = "no certificate: " + produced.error();
        return refused;
    }
    resource::Evidence evidence;
    evidence.digest = kDigest;
    evidence.context = &definitions;
    for (const auto& goal : produced->obligations) {
        resource::EvidenceEntry entry{goal, resource::EvidenceEntry::Status::Unproven, {}};
        if (const auto candidate = automation::propose(definitions, goal)) {
            const auto checked = kernel::check(definitions, goal, candidate->proof, kernel::CoreLimits{});
            if (checked && checked->proposition() == goal) {
                entry.status = resource::EvidenceEntry::Status::Proven;
            }
        }
        evidence.obligations.push_back(std::move(entry));
    }
    return resource::check(certificate, evidence);
}

const char* const kAccepted = "verified int bounded(int x)\n"
                              "{\n"
                              "    if (0 <= x && x < 1000)\n"
                              "        return x * 2 + 1;\n"
                              "    return 0;\n"
                              "}\n"
                              "verified int promoted(unsigned char a, unsigned char b)\n"
                              "{\n"
                              "    return a * 100 + b - 255;\n"
                              "}\n"
                              "verified int divided(int a, int b)\n"
                              "{\n"
                              "    if (b > 0)\n"
                              "        return a / b;\n"
                              "    return 0;\n"
                              "}\n"
                              "verified int remainder_of(int a, int b)\n"
                              "{\n"
                              "    if (b != 0 && b != -1)\n"
                              "        return a % b;\n"
                              "    return 0;\n"
                              "}\n"
                              "verified int updated(int i)\n"
                              "{\n"
                              "    if (0 <= i && i < 100) {\n"
                              "        ++i;\n"
                              "        i += 5;\n"
                              "        i--;\n"
                              "        i *= 2;\n"
                              "        i -= 3;\n"
                              "        return -i;\n"
                              "    }\n"
                              "    return 0;\n"
                              "}\n"
                              "verified short narrowed(int x)\n"
                              "{\n"
                              "    if (-100 < x && x < 100)\n"
                              "        return x;\n"
                              "    return static_cast<short>(0);\n"
                              "}\n"
                              "verified int routes(int x, bool c)\n"
                              "{\n"
                              "    if (x >= 1000)\n"
                              "        return 0;\n"
                              "    unsigned k = 0u;\n"
                              "    if (c)\n"
                              "        k = 1u;\n"
                              "    return x + 1;\n"
                              "}\n"
                              "verified int stepped(unsigned i)\n"
                              "{\n"
                              "    int a[4] = {};\n"
                              "    if (i < 3u) {\n"
                              "        ++i;\n"
                              "        return a[i];\n"
                              "    }\n"
                              "    return 0;\n"
                              "}\n"
                              "verified int signed_step(int i)\n"
                              "{\n"
                              "    int a[4] = {};\n"
                              "    if (0 <= i && i < 3) {\n"
                              "        ++i;\n"
                              "        return a[i];\n"
                              "    }\n"
                              "    return 0;\n"
                              "}\n";

const char* const kRefused = "verified int unbounded(int x)\n"
                             "{\n"
                             "    return x * 2 + 1;\n"
                             "}\n"
                             "verified int other(int x, int y)\n"
                             "{\n"
                             "    if (0 <= y && y < 1000)\n"
                             "        return x * 2 + 1;\n"
                             "    return 0;\n"
                             "}\n"
                             "verified int written(int x, int y)\n"
                             "{\n"
                             "    if (0 <= x && x < 1000) {\n"
                             "        x = y;\n"
                             "        return x * 2 + 1;\n"
                             "    }\n"
                             "    return 0;\n"
                             "}\n"
                             "verified int untested(int a, int b)\n"
                             "{\n"
                             "    return a / b;\n"
                             "}\n"
                             "verified int least(int a, int b)\n"
                             "{\n"
                             "    if (b != 0)\n"
                             "        return a / b;\n"
                             "    return 0;\n"
                             "}\n"
                             "verified int least_remainder(int a, int b)\n"
                             "{\n"
                             "    if (b != 0)\n"
                             "        return a % b;\n"
                             "    return 0;\n"
                             "}\n"
                             "verified int one_route(int x, bool c)\n"
                             "{\n"
                             "    if (c) {\n"
                             "        if (x >= 1000)\n"
                             "            return 0;\n"
                             "    }\n"
                             "    return x + 1;\n"
                             "}\n"
                             "verified int past(int i)\n"
                             "{\n"
                             "    if (i < 2147483647) {\n"
                             "        ++i;\n"
                             "        ++i;\n"
                             "        return i;\n"
                             "    }\n"
                             "    return 0;\n"
                             "}\n"
                             "verified int negated(int x)\n"
                             "{\n"
                             "    return -x;\n"
                             "}\n"
                             "verified short wide(int x)\n"
                             "{\n"
                             "    return x;\n"
                             "}\n"
                             "verified int compound(int x, int y)\n"
                             "{\n"
                             "    if (0 <= x && x < 1000)\n"
                             "        x += y;\n"
                             "    return 0;\n"
                             "}\n";

} // namespace

CPPL_TEST(defined_arithmetic_is_covered) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kAccepted, standard);
        for (const std::string_view name : {"bounded", "promoted", "divided", "remainder_of", "updated", "narrowed",
                                            "routes", "stepped", "signed_step"}) {
            expect_covered(*lowered, name, standard, __LINE__);
        }
    }
}

// The nearest twins of the accepted bodies, each refused by the kernel
// failing to prove the operation's definedness: the same arithmetic
// unbounded, a bound on another variable, the variable written between the
// test and the use, a divisor never tested, the least value divided by -1
// not excluded, a bound on one route of a meet only, an increment past the
// bound, a negation of the least value, a narrowing of an unbounded value
// and a compound assignment with an unbounded operand.
CPPL_TEST(arithmetic_the_kernel_cannot_prove_defined_is_refused) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kRefused, standard);
        expect_undefined(*lowered, "unbounded", "'*' of 'int'", standard, __LINE__);
        expect_undefined(*lowered, "other", "'*' of 'int'", standard, __LINE__);
        expect_undefined(*lowered, "written", "'*' of 'int'", standard, __LINE__);
        expect_undefined(*lowered, "untested", "'/' of 'int'", standard, __LINE__);
        expect_undefined(*lowered, "least", "'/' of 'int'", standard, __LINE__);
        expect_undefined(*lowered, "least_remainder", "'%' of 'int'", standard, __LINE__);
        expect_undefined(*lowered, "one_route", "'+' of 'int'", standard, __LINE__);
        expect_undefined(*lowered, "past", "'++' of 'int'", standard, __LINE__);
        expect_undefined(*lowered, "negated", "unary '-' of 'int'", standard, __LINE__);
        expect_undefined(*lowered, "wide", "the conversion of 'int' to 'short'", standard, __LINE__);
        expect_undefined(*lowered, "compound", "'+=' of 'int'", standard, __LINE__);
    }
}

// An unsigned increment wraps and owes nothing; a second one takes the index
// past the bound, which the subscript's own bound refuses (MEM-020).
CPPL_TEST(an_index_stepped_past_its_bound_is_refused_by_the_bound) {
    const char* const source = "verified int twice(unsigned i)\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    if (i < 3u) {\n"
                               "        ++i;\n"
                               "        ++i;\n"
                               "        return a[i];\n"
                               "    }\n"
                               "    return 0;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        if (!lowered_to_program(*lowered, "twice", standard, __LINE__)) {
            continue;
        }
        CPPL_CHECK(program_of(*lowered, "twice").requirements.empty());
        const auto judged = gate(*lowered, "twice");
        if (judged || judged.error().find("MEM-063") != std::string::npos) {
            testing::fail(__FILE__, __LINE__,
                          named("twice", standard) +
                              " is not refused by its bound: " + (judged ? std::string("covered") : judged.error()));
        }
        const resource::Verdict verdict = decide(program_of(*lowered, "twice"));
        CPPL_CHECK(verdict.assurance == resource::Assurance::Rejected);
        CPPL_CHECK(verdict.refusal.find("MEM-020") != std::string::npos);
    }
}

// A loop head's contents are named, and each route into it assigns what it
// brings (MEM-061, MEM-062): the counter's read in `++i` is the read the
// condition tested, so a signed counter's increment below its bound is
// proven defined and checked. Where the bound is the type's greatest value
// the condition allows, nothing proves it: the increment is refused. An
// unsigned counter owes nothing and is checked.
CPPL_TEST(a_signed_loop_counter_needs_a_loop_value_invariant) {
    const char* const source = "verified int counted(int n)\n"
                               "{\n"
                               "    int last = 0;\n"
                               "    for (int i = 0; i < n; ++i)\n"
                               "        last = i;\n"
                               "    return last;\n"
                               "}\n"
                               "verified int overflows(int n)\n"
                               "{\n"
                               "    int last = 0;\n"
                               "    for (int i = 0; i <= n; ++i)\n"
                               "        last = i;\n"
                               "    return last;\n"
                               "}\n"
                               "verified unsigned wrapping(unsigned n)\n"
                               "{\n"
                               "    unsigned last = 0u;\n"
                               "    for (unsigned i = 0u; i < n; ++i)\n"
                               "        last = i;\n"
                               "    return last;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        if (!lowered_to_program(*lowered, "counted", standard, __LINE__) ||
            !lowered_to_program(*lowered, "overflows", standard, __LINE__) ||
            !lowered_to_program(*lowered, "wrapping", standard, __LINE__)) {
            continue;
        }
        const auto& counted = program_of(*lowered, "counted");
        CPPL_CHECK_EQ(counted.requirements.size(), std::size_t{1});
        CPPL_CHECK(decide(counted).assurance == resource::Assurance::Checked);
        const auto& overflows = program_of(*lowered, "overflows");
        CPPL_CHECK_EQ(overflows.requirements.size(), std::size_t{1});
        const resource::Verdict refused = decide(overflows);
        CPPL_CHECK(refused.assurance == resource::Assurance::Rejected);
        // The one obligation the kernel did not prove is the increment's.
        if (!overflows.requirements.empty()) {
            const std::string node = "node " + std::to_string(overflows.requirements.front().first) + "'s";
            if (refused.refusal.find("MEM-020") == std::string::npos ||
                refused.refusal.find(node) == std::string::npos) {
                testing::fail(__FILE__, __LINE__,
                              named("overflows", standard) + " is not refused at its increment: " + refused.refusal);
            }
        }
        const auto& wrapping = program_of(*lowered, "wrapping");
        CPPL_CHECK(wrapping.requirements.empty());
        CPPL_CHECK(decide(wrapping).assurance == resource::Assurance::Checked);
    }
}

// What the lowering does not model is refused by name: shifts and their
// compound assignments, an increment of a type C++ promotes before it adds,
// a compound assignment to `bool`, and bitwise operators.
CPPL_TEST(operations_outside_the_definedness_rules_are_refused_by_name) {
    const char* const source = "verified int shifted(int x)\n"
                               "{\n"
                               "    return x << 1;\n"
                               "}\n"
                               "verified int shifted_into(int x)\n"
                               "{\n"
                               "    x >>= 1;\n"
                               "    return x;\n"
                               "}\n"
                               "verified short stepped_short(short s)\n"
                               "{\n"
                               "    ++s;\n"
                               "    return s;\n"
                               "}\n"
                               "verified bool flagged(bool b)\n"
                               "{\n"
                               "    b += 1;\n"
                               "    return b;\n"
                               "}\n"
                               "verified int masked(int x)\n"
                               "{\n"
                               "    return x & 1;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        expect_refusal(*lowered, "shifted", "MEM-052", "'<<'", standard, __LINE__);
        expect_refusal(*lowered, "shifted_into", "MEM-052", "'>>='", standard, __LINE__);
        expect_refusal(*lowered, "stepped_short", "MEM-063", "which C++ promotes before it adds", standard, __LINE__);
        expect_refusal(*lowered, "flagged", "MEM-063", "a compound assignment to 'bool'", standard, __LINE__);
        expect_refusal(*lowered, "masked", "MEM-052", "'&'", standard, __LINE__);
    }
}

// A `require` states a condition the execution needs where control reaches
// it, and a ghost parameter has no value there (MEM-020): `Require(k = 1)`
// over a ghost k is refused, though the precondition `k = 1` holds it; over
// a logical parameter k it is checked.
CPPL_TEST(a_requirement_over_a_ghost_parameter_is_refused) {
    const kernel::Type integers{kernel::kMathInteger};
    const kernel::Proposition one =
        kernel::Proposition::equality(integers, kernel::Term::variable(kernel::VarIndex{0}), resource::integer(1));
    const auto requiring = [&](bool ghost) {
        clangbridge::ResourceProgram lowered;
        resource::Function& program = lowered.program;
        program.contract.symbol = "c:@F@g#";
        (ghost ? program.contract.ghost_parameters : program.contract.logical_parameters) = {integers};
        program.contract.preconditions = {one};
        program.logical = {integers};
        program.nodes.push_back(
            resource::Node{resource::Require{one}, {resource::Edge{resource::EdgeKind::Normal, 1}}});
        program.nodes.push_back(resource::Node{resource::Return{}, {}});
        lowered.live.resize(program.nodes.size());
        return lowered;
    };
    const resource::Verdict refused = decide(requiring(true));
    CPPL_CHECK(refused.assurance == resource::Assurance::Rejected);
    if (refused.refusal.find("MEM-020") == std::string::npos ||
        refused.refusal.find("node 0's proposition mentions ghost parameter 0") == std::string::npos) {
        testing::fail(__FILE__, __LINE__, "the ghost requirement is not refused by MEM-020: " + refused.refusal);
    }
    const resource::Verdict checked = decide(requiring(false));
    CPPL_CHECK(checked.assurance == resource::Assurance::Checked);
    CPPL_CHECK(checked.assumptions.empty());
}
