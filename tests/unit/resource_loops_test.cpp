// Loops of the resource program and their loop resource invariants (SPEC.md
// MEM-050, MEM-060, MEM-061).
//
// Each body is lowered by the bridge under the profile, its certificate is
// produced through the checker's own rules from the lowering's plan, every
// proposition it cites is put to the kernel as the compile's gate puts it, and
// the independent checker decides. The head of a loop is one node whose stated
// state the loop's entry and every back edge must reach. First the shape: the
// end of an iteration and a `continue` return to the head. Then the bodies
// that are memory-defined on every iteration are Checked: a counting loop over
// scalars, reads and writes through a local pointer, nested loops, `break` and
// `continue`, `do`, objects that begin and end in every iteration, `new` and
// `delete` within one iteration, and an array written at an index its type
// bounds. Their twins that a later iteration breaks are lowered all the same
// and refused by the checker's rules, never by the lowering: an object deleted
// in the body and read by the next iteration, deleted again by it, or read at
// the head, and an object initialized only in the body and read after the
// loop. Last, the loop forms the lowering does not model are refused by name.
// Each case runs in C++17, C++20, C++23 and C++26.
//
// SPEC: MEM-011, MEM-016, MEM-018, MEM-020, MEM-021, MEM-050, MEM-052, MEM-055, MEM-056, MEM-057,
// MEM-060, MEM-061
// TRUST.md TCB-MEM-006

#include "cppl/automation/evidence.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"
#include "resource_program_test_support.hpp"

#include <cstddef>
#include <expected>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

using namespace cppl;
using namespace resource_program_test;

namespace {

const std::string kDigest(64, 'a');

using Plan = std::vector<std::vector<obligations::PlannedChunk>>;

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

// What the checker decided of one function: the producer's refusal, which is
// a rule of the checker's, or the verdict on the certificate with every cited
// proposition put to the kernel first.
struct Decided {
    std::expected<obligations::ProducedCertificate, std::string> produced = std::unexpected("not produced");
    resource::Verdict verdict;
};

Decided decide(const clangbridge::ResourceProgram& lowered) {
    Decided decided;
    const kernel::Context definitions;
    resource::Certificate certificate;
    certificate.binding =
        resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                          std::string(kernel::kFormalCoreVersion), "c++ x86_64 memory-safe", kDigest};
    resource::Function program = lowered.program;
    program.contract.implementation = "sha256:test";
    certificate.functions.push_back(resource::FunctionCertificate{std::move(program), {}, {}});
    const Plan plan = plan_of(lowered);
    decided.produced = obligations::produce_certificate(certificate, definitions, 0, plan, 0);
    if (!decided.produced) {
        return decided;
    }
    resource::Evidence evidence;
    evidence.digest = kDigest;
    evidence.context = &definitions;
    for (const auto& goal : decided.produced->obligations) {
        resource::EvidenceEntry entry{goal, resource::EvidenceEntry::Status::Unproven, {}};
        if (const auto candidate = automation::propose(definitions, goal)) {
            const auto checked = kernel::check(definitions, goal, candidate->proof, kernel::CoreLimits{});
            if (checked && checked->proposition() == goal) {
                entry.status = resource::EvidenceEntry::Status::Proven;
            }
        }
        evidence.obligations.push_back(std::move(entry));
    }
    decided.verdict = resource::check(certificate, evidence);
    return decided;
}

std::string named(std::string_view name, std::string_view standard) {
    return "'" + std::string(name) + "' in " + std::string(standard);
}

void expect_checked(const Lowered& lowered, std::string_view name, std::string_view standard, int line) {
    const Decided decided = decide(program_of(lowered, name));
    if (!decided.produced) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " has no certificate: " + decided.produced.error() + "\n" +
                          listing(program_of(lowered, name).program));
        return;
    }
    if (decided.verdict.assurance != resource::Assurance::Checked || !decided.verdict.assumptions.empty()) {
        testing::fail(__FILE__, line, named(name, standard) + " is not checked: " + decided.verdict.refusal);
    }
}

// Lowered, and refused by the checker's rule `rule`, whether the producer met
// it while building the certificate through the checker's rules or the
// checker while checking it.
void expect_refused_by_checker(const Lowered& lowered, std::string_view name, std::string_view rule,
                               std::string_view standard, int line) {
    const auto& function = function_named(lowered, name);
    if (!function.resource_program.has_value()) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " was refused by the lowering, not the checker: " +
                          (function.resource_refusal ? std::to_string(function.resource_refusal->location.line) + ": " +
                                                           function.resource_refusal->message
                                                     : "nothing"));
        return;
    }
    const Decided decided = decide(*function.resource_program);
    const std::string refusal = decided.produced ? decided.verdict.refusal : decided.produced.error();
    if (decided.produced && decided.verdict.assurance != resource::Assurance::Rejected) {
        testing::fail(__FILE__, line, named(name, standard) + " was not refused");
    } else if (refusal.find(rule) == std::string::npos) {
        testing::fail(__FILE__, line, named(name, standard) + " was refused otherwise: " + refusal);
    }
}

void expect_refused_by_name(const Lowered& lowered, std::string_view name, std::string_view rule,
                            std::string_view names, std::string_view standard, int line) {
    const auto& function = function_named(lowered, name);
    if (function.resource_program.has_value() || !function.resource_refusal.has_value()) {
        testing::fail(__FILE__, line, named(name, standard) + " was not refused by the lowering");
        return;
    }
    const auto& refusal = *function.resource_refusal;
    if (refusal.rule != rule || refusal.message.find(names) == std::string::npos ||
        refusal.message.find("(SPEC.md " + std::string(rule) + ")") == std::string::npos ||
        refusal.location.line == 0) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " was refused under " + refusal.rule + " as: " + refusal.message);
    }
}

// The edges of `program` that return to a node emitted no later than their
// own: the back edges of its loops, as (from, to).
std::vector<std::pair<std::size_t, std::size_t>> back_edges(const resource::Function& program) {
    std::vector<std::pair<std::size_t, std::size_t>> found;
    for (std::size_t node = 0; node < program.nodes.size(); ++node) {
        for (const resource::Edge& edge : program.nodes[node].edges) {
            if (edge.target <= node) {
                found.emplace_back(node, edge.target);
            }
        }
    }
    return found;
}

} // namespace

// The end of an iteration and a `continue` of a `while` loop are two edges to
// its head, the read of its condition; a `for` loop's `continue` goes to its
// step, so one edge returns from the step; a `do` loop's condition returns to
// the first operation of its body. A loop no iteration of which reaches
// another has no back edge.
CPPL_TEST(loops_return_to_their_heads) {
    const char* const source = "verified int skips(int n)\n"
                               "{\n"
                               "    int i = 0;\n"
                               "    while (i < n) {\n"
                               "        i = i + 1;\n"
                               "        if (i == 2)\n"
                               "            continue;\n"
                               "        n = n - 1;\n"
                               "    }\n"
                               "    return i;\n"
                               "}\n"
                               "verified int steps(int n)\n"
                               "{\n"
                               "    int total = 0;\n"
                               "    for (int i = 0; i < n; ++i) {\n"
                               "        if (i == 2)\n"
                               "            continue;\n"
                               "        total = total + i;\n"
                               "    }\n"
                               "    return total;\n"
                               "}\n"
                               "verified int repeats(int k)\n"
                               "{\n"
                               "    do {\n"
                               "        k = k - 1;\n"
                               "    } while (k > 0);\n"
                               "    return k;\n"
                               "}\n"
                               "verified int once(int a)\n"
                               "{\n"
                               "    int found = 0;\n"
                               "    while (a != 0) {\n"
                               "        found = a;\n"
                               "        break;\n"
                               "    }\n"
                               "    return found;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);

        const resource::Function& skips = program_of(*lowered, "skips").program;
        const auto skipping = back_edges(skips);
        CPPL_CHECK_EQ(skipping.size(), std::size_t{2});
        if (skipping.size() == 2) {
            CPPL_CHECK_EQ(skipping[0].second, skipping[1].second);
            CPPL_CHECK(std::holds_alternative<resource::Read>(skips.nodes[skipping[0].second].operation));
        }

        const resource::Function& steps = program_of(*lowered, "steps").program;
        const auto stepping = back_edges(steps);
        CPPL_CHECK_EQ(stepping.size(), std::size_t{1});
        if (stepping.size() == 1) {
            // The step `++i` writes `i`, the head's variable is assigned
            // what it wrote (MEM-061), then it returns to the head.
            std::size_t from = stepping[0].first;
            while (from > 0 && std::holds_alternative<resource::Assign>(steps.nodes[from].operation)) {
                --from;
            }
            CPPL_CHECK(from < stepping[0].first);
            CPPL_CHECK(std::holds_alternative<resource::Write>(steps.nodes[from].operation));
        }

        const resource::Function& repeats = program_of(*lowered, "repeats").program;
        const auto repeating = back_edges(repeats);
        CPPL_CHECK_EQ(repeating.size(), std::size_t{1});
        if (repeating.size() == 1) {
            // The condition's true edge assigns the head's variable what the
            // body wrote (MEM-061), then returns to the body's first node.
            std::size_t from = repeating[0].first;
            while (from > 0 && std::holds_alternative<resource::Assign>(repeats.nodes[from].operation)) {
                --from;
            }
            const resource::Node& test = repeats.nodes[from];
            CPPL_CHECK(std::holds_alternative<resource::Branch>(test.operation));
            CPPL_CHECK(test.edges.front().kind == resource::EdgeKind::True);
            const std::size_t entered = test.edges.front().target;
            const bool returns_to_the_body = entered == repeating[0].second || entered == from + 1;
            CPPL_CHECK(returns_to_the_body);
        }

        CPPL_CHECK(back_edges(program_of(*lowered, "once").program).empty());
        expect_checked(*lowered, "once", standard, __LINE__);
    }
}

// Every body here is memory-defined on every iteration, and each is Checked.
// Its arithmetic is unsigned, so it is defined on every value (MEM-063);
// signed counters, whose increments the head's value invariant proves
// defined, are in resource_definedness_test and resource_invariants_test.
CPPL_TEST(iterating_bodies_are_checked) {
    const char* const source = "verified unsigned counted(unsigned n)\n"
                               "{\n"
                               "    unsigned total = 0u;\n"
                               "    for (unsigned i = 0u; i < n; ++i)\n"
                               "        total = total + i;\n"
                               "    return total;\n"
                               "}\n"
                               "verified unsigned through(unsigned n)\n"
                               "{\n"
                               "    unsigned total = 0u;\n"
                               "    unsigned* p = &total;\n"
                               "    unsigned& r = n;\n"
                               "    while (r > 0u) {\n"
                               "        *p = *p + r;\n"
                               "        r = r - 1u;\n"
                               "    }\n"
                               "    return *p;\n"
                               "}\n"
                               "verified unsigned nested(unsigned n)\n"
                               "{\n"
                               "    unsigned total = 0u;\n"
                               "    unsigned* p = &total;\n"
                               "    for (unsigned i = 0u; i < n; ++i) {\n"
                               "        unsigned row = i;\n"
                               "        for (unsigned j = 0u; j < i; ++j)\n"
                               "            *p = *p + row + j;\n"
                               "    }\n"
                               "    return total;\n"
                               "}\n"
                               "verified unsigned jumps(unsigned n)\n"
                               "{\n"
                               "    unsigned i = 0u;\n"
                               "    unsigned kept = 0u;\n"
                               "    while (true) {\n"
                               "        unsigned step = 1u;\n"
                               "        i = i + step;\n"
                               "        if (i > n)\n"
                               "            break;\n"
                               "        if (i == 3u)\n"
                               "            continue;\n"
                               "        kept = kept + i;\n"
                               "    }\n"
                               "    return kept;\n"
                               "}\n"
                               "verified unsigned repeats(unsigned k)\n"
                               "{\n"
                               "    unsigned last;\n"
                               "    do {\n"
                               "        last = k;\n"
                               "        k = k - 1u;\n"
                               "    } while (k > 0u);\n"
                               "    return k;\n"
                               "}\n"
                               "verified unsigned scoped(unsigned n)\n"
                               "{\n"
                               "    unsigned total = 0u;\n"
                               "    for (unsigned i = 0u; i < n; ++i) {\n"
                               "        unsigned a = i;\n"
                               "        unsigned* q = &a;\n"
                               "        {\n"
                               "            unsigned b = *q + 1u;\n"
                               "            total = total + b;\n"
                               "        }\n"
                               "    }\n"
                               "    return total;\n"
                               "}\n"
                               "verified unsigned churns(unsigned n)\n"
                               "{\n"
                               "    unsigned total = 0u;\n"
                               "    for (unsigned i = 0u; i < n; ++i) {\n"
                               "        unsigned* p = new unsigned(i);\n"
                               "        total = total + *p;\n"
                               "        delete p;\n"
                               "    }\n"
                               "    return total;\n"
                               "}\n"
                               "verified unsigned held(unsigned n)\n"
                               "{\n"
                               "    unsigned* p = new unsigned(0u);\n"
                               "    while (n > 0u) {\n"
                               "        *p = *p + n;\n"
                               "        n = n - 1u;\n"
                               "    }\n"
                               "    unsigned v = *p;\n"
                               "    delete p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified unsigned bounded(unsigned n)\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    for (unsigned i = 0u; i < n; i = i + 1u)\n"
                               "        a[i % 4u] = 1;\n"
                               "    return a[2];\n"
                               "}\n"
                               "verified unsigned guarded(unsigned n)\n"
                               "{\n"
                               "    unsigned x = 0u;\n"
                               "    if (n > 0u) {\n"
                               "        while (n > 10u)\n"
                               "            n = n - 1u;\n"
                               "        x = n;\n"
                               "    }\n"
                               "    return x;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name :
             {"counted", "through", "nested", "jumps", "repeats", "scoped", "churns", "held", "bounded", "guarded"}) {
            expect_checked(*lowered, name, standard, __LINE__);
        }
    }
}

// The nearest twins: each is lowered, and the checker refuses it. An object
// the body deletes is held at the head, so the back edge that arrives without
// it is refused, whether the next iteration would read it, delete it again or
// read it at the head (MEM-018). An object initialized only in the body is
// indeterminate at the head, so a read after the loop is refused (MEM-011,
// MEM-061).
CPPL_TEST(the_checker_refuses_what_a_later_iteration_breaks) {
    const char* const source = "verified int rereads(int a, int n)\n"
                               "{\n"
                               "    int* p = new int(a);\n"
                               "    int total = 0;\n"
                               "    for (int i = 0; i < n; ++i) {\n"
                               "        total = total + *p;\n"
                               "        delete p;\n"
                               "    }\n"
                               "    return total;\n"
                               "}\n"
                               "verified void redeletes(int a)\n"
                               "{\n"
                               "    int* p = new int(a);\n"
                               "    while (a > 0) {\n"
                               "        delete p;\n"
                               "        a = a - 1;\n"
                               "    }\n"
                               "}\n"
                               "verified void heads(int a)\n"
                               "{\n"
                               "    int* p = new int(a);\n"
                               "    while (*p > 0)\n"
                               "        delete p;\n"
                               "}\n"
                               "verified int inside(int n)\n"
                               "{\n"
                               "    int x;\n"
                               "    while (n > 0) {\n"
                               "        x = n;\n"
                               "        n = n - 1;\n"
                               "    }\n"
                               "    return x;\n"
                               "}\n"
                               "verified int filled()\n"
                               "{\n"
                               "    int a[4];\n"
                               "    for (unsigned i = 0u; i < 4u; i = i + 1u)\n"
                               "        a[i % 4u] = 0;\n"
                               "    return a[1];\n"
                               "}\n"
                               "verified int counts_up()\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    for (unsigned i = 0u; i < 4u; i = i + 1u)\n"
                               "        a[i] = 0;\n"
                               "    return a[1];\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        expect_refused_by_checker(*lowered, "rereads", "MEM-018", standard, __LINE__);
        expect_refused_by_checker(*lowered, "redeletes", "MEM-018", standard, __LINE__);
        expect_refused_by_checker(*lowered, "heads", "MEM-018", standard, __LINE__);
        expect_refused_by_checker(*lowered, "inside", "MEM-011", standard, __LINE__);
        // Elements initialized one per iteration are not stated at the head
        // (MEM-061): the array is held there as one indeterminate run, so
        // the read after the loop is refused.
        expect_refused_by_checker(*lowered, "filled", "MEM-011", standard, __LINE__);
        // The counter itself as the index, of an array initialized
        // throughout, is Checked: the head's contents are named, so the read
        // the condition tests bounds the read that subscripts (MEM-062).
        expect_checked(*lowered, "counts_up", standard, __LINE__);
    }
}

// The loop forms the lowering does not model, each refused by name.
CPPL_TEST(loop_forms_are_refused_by_name) {
    const char* const source = "verified int ranges()\n"
                               "{\n"
                               "    int values[2] = {1, 2};\n"
                               "    int total = 0;\n"
                               "    for (int x : values)\n"
                               "        total = total + x;\n"
                               "    return total;\n"
                               "}\n"
                               "verified void waits(int a)\n"
                               "{\n"
                               "    while (int b = a)\n"
                               "        a = b - 1;\n"
                               "}\n"
                               "verified void counts(int a)\n"
                               "{\n"
                               "    for (; int b = a;)\n"
                               "        a = b - 1;\n"
                               "}\n"
                               "verified int strays(int a)\n"
                               "{\n"
                               "    int* p = &a;\n"
                               "    while (*p != 0) {\n"
                               "        int x = 0;\n"
                               "        p = &x;\n"
                               "    }\n"
                               "    return a;\n"
                               "}\n"
                               "verified void leaks(int n)\n"
                               "{\n"
                               "    while (n > 0) {\n"
                               "        int* p = new int(n);\n"
                               "        n = n - 1;\n"
                               "    }\n"
                               "}\n"
                               "verified int walks()\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    int* p = a;\n"
                               "    for (int i = 0; i < 4; ++i) {\n"
                               "        *p = i;\n"
                               "        ++p;\n"
                               "    }\n"
                               "    return a[0];\n"
                               "}\n"
                               "verified int enters(int n)\n"
                               "{\n"
                               "    goto inside;\n"
                               "    while (n > 0) {\n"
                               "    inside:\n"
                               "        n = n - 1;\n"
                               "    }\n"
                               "    return n;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        expect_refused_by_name(*lowered, "ranges", "MEM-052", "CXXForRangeStmt", standard, __LINE__);
        expect_refused_by_name(*lowered, "waits", "MEM-052", "a 'while' loop with a condition variable", standard,
                               __LINE__);
        expect_refused_by_name(*lowered, "counts", "MEM-052", "a 'for' loop with a condition variable", standard,
                               __LINE__);
        expect_refused_by_name(*lowered, "strays", "MEM-055", "designates different objects", standard, __LINE__);
        expect_refused_by_name(*lowered, "leaks", "MEM-060", "is not one its head holds alike", standard, __LINE__);
        expect_refused_by_name(*lowered, "walks", "MEM-057", "designates different elements", standard, __LINE__);
        expect_refused_by_name(*lowered, "enters", "MEM-052", "GotoStmt", standard, __LINE__);
    }
}
