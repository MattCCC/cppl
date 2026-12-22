// Arrays of dynamic storage duration in the resource program (SPEC.md
// MEM-064): `new T[N]` and `delete[]`, the composition of dynamic storage
// (MEM-056) with arrays and pointer arithmetic (MEM-057).
//
// Each body is lowered under the profile, its certificate produced through
// the checker's own rules from the lowering's plan, every proposition it
// cites put to the kernel as the compile's gate puts it, and the independent
// checker decides. The shape of the lowered program is checked first; then
// every memory-defined body is Checked -- each initializer form, accesses
// through the pointer within the bounds, `delete[]` through an alias, of a
// pointer moved and moved back, of a null pointer, the non-throwing form
// under its test, the exceptional route, routes and loops; then a leak is
// dropped explicitly, and a certificate that does not state it is rejected;
// then the nearest undefined twins are lowered all the same and refused by the
// checker's rules, never by the lowering: the release form mismatched both
// ways, `delete[]` of a pointer into the middle, twice, accesses after it
// through the pointer, an alias and a pointer to an element, an index past
// the end and before the first element, a read of an element never written
// and `delete[]` of a local array; last, the forms MEM-064 does not admit are
// refused by name. Each case runs in C++17, C++20, C++23 and C++26, the
// parenthesized initializers of C++20 in C++20 and later.
//
// SPEC: MEM-011, MEM-012, MEM-013, MEM-014, MEM-018, MEM-020, MEM-056, MEM-057, MEM-064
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
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"
#include "resource_program_test_support.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <memory>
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
    kernel::Context definitions;
    resource::Certificate certificate;
    std::expected<obligations::ProducedCertificate, std::string> produced = std::unexpected("not produced");
    resource::Evidence evidence;
    resource::Verdict verdict;
};

std::unique_ptr<Decided> decide(const clangbridge::ResourceProgram& lowered) {
    auto decided = std::make_unique<Decided>();
    decided->certificate.binding =
        resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                          std::string(kernel::kFormalCoreVersion), "c++ x86_64 memory-safe", kDigest};
    resource::Function program = lowered.program;
    program.contract.implementation = "sha256:test";
    decided->certificate.functions.push_back(resource::FunctionCertificate{std::move(program), {}, {}});
    decided->produced =
        obligations::produce_certificate(decided->certificate, decided->definitions, 0, plan_of(lowered), 0);
    if (!decided->produced) {
        return decided;
    }
    decided->evidence.digest = kDigest;
    decided->evidence.context = &decided->definitions;
    for (const auto& goal : decided->produced->obligations) {
        resource::EvidenceEntry entry{goal, resource::EvidenceEntry::Status::Unproven, {}};
        if (const auto candidate = automation::propose(decided->definitions, goal)) {
            const auto checked = kernel::check(decided->definitions, goal, candidate->proof, kernel::CoreLimits{});
            if (checked && checked->proposition() == goal) {
                entry.status = resource::EvidenceEntry::Status::Proven;
            }
        }
        decided->evidence.obligations.push_back(std::move(entry));
    }
    decided->verdict = resource::check(decided->certificate, decided->evidence);
    return decided;
}

std::string named(std::string_view name, std::string_view standard) {
    return "'" + std::string(name) + "' in " + std::string(standard);
}

void expect_checked(const Lowered& lowered, std::string_view name, std::string_view standard, int line) {
    const auto decided = decide(program_of(lowered, name));
    if (!decided->produced) {
        testing::fail(__FILE__, line, named(name, standard) + " has no certificate: " + decided->produced.error());
        return;
    }
    if (decided->verdict.assurance != resource::Assurance::Checked || !decided->verdict.assumptions.empty()) {
        testing::fail(__FILE__, line, named(name, standard) + " is not checked: " + decided->verdict.refusal);
    }
}

// Lowered, and refused by the rule `rule` of the checker, whether the
// producer met it while building the certificate or the checker while
// checking it.
void expect_refused(const Lowered& lowered, std::string_view name, std::string_view rule, std::string_view standard,
                    int line) {
    const auto& function = function_named(lowered, name);
    if (!function.resource_program.has_value()) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " was refused by the lowering, not the checker: " +
                          (function.resource_refusal ? function.resource_refusal->message : "nothing"));
        return;
    }
    const auto decided = decide(*function.resource_program);
    const std::string refusal = decided->produced ? decided->verdict.refusal : decided->produced.error();
    if (decided->produced && decided->verdict.assurance != resource::Assurance::Rejected) {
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

template <typename Op> std::vector<std::size_t> all_of_kind(const resource::Function& program) {
    std::vector<std::size_t> found;
    for (std::size_t index = 0; index < program.nodes.size(); ++index) {
        if (std::holds_alternative<Op>(program.nodes[index].operation)) {
            found.push_back(index);
        }
    }
    return found;
}

bool has_edge(const resource::Node& node, resource::EdgeKind kind) {
    return std::ranges::any_of(node.edges, [&](const resource::Edge& edge) { return edge.kind == kind; });
}

std::size_t target_of(const resource::Node& node, resource::EdgeKind kind) {
    for (const resource::Edge& edge : node.edges) {
        if (edge.kind == kind) {
            return edge.target;
        }
    }
    return 0;
}

// The operations met from `node` along its first edge until an exit.
std::vector<std::size_t> path_from(const resource::Function& program, std::size_t node) {
    std::vector<std::size_t> path;
    for (std::size_t step = 0; step < program.nodes.size(); ++step) {
        path.push_back(node);
        if (program.nodes[node].edges.empty()) {
            break;
        }
        node = program.nodes[node].edges.front().target;
    }
    return path;
}

bool parenthesized_lists(std::string_view standard) {
    return standard != "c++17";
}

} // namespace

// `new int[3]{b, 2}`: the storage of three leaves is acquired, dynamic and
// released by `delete[]`, with an exceptional edge through the cleanup of `b`
// and of `a`, the last declared first, to `Unwind`; the initializer's element
// is read, the three objects begun together, initialized, and the pointer
// set; `delete[]` ends all three and releases them by the array form. In a
// `noexcept` function the exceptional edge terminates. The non-throwing form
// acquires guarded storage with no exceptional edge, and its objects begin
// on the not-null route of the test of its pointer.
CPPL_TEST(a_dynamic_array_is_one_region_released_by_the_array_form) {
    const char* const source = "#include <new>\n"
                               "verified int made(int a)\n"
                               "{\n"
                               "    int b = a;\n"
                               "    int* p = new int[3]{b, 2};\n"
                               "    int v = p[2];\n"
                               "    delete[] p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified unsigned quiet(unsigned a) noexcept\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{a};\n"
                               "    delete[] p;\n"
                               "    return a;\n"
                               "}\n"
                               "verified void guarded()\n"
                               "{\n"
                               "    int* p = new (std::nothrow) int[2]{};\n"
                               "    if (p)\n"
                               "        delete[] p;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        const auto& made = program_of(*lowered, "made");
        const resource::Function& program = made.program;
        CPPL_CHECK(program.contract.exceptional == resource::Outcome{});
        std::size_t dynamic = program.nodes.size();
        for (const std::size_t index : all_of_kind<resource::Acquire>(program)) {
            const auto& acquire = std::get<resource::Acquire>(program.nodes[index].operation);
            if (acquire.storage == resource::StorageKind::Dynamic) {
                dynamic = index;
                CPPL_CHECK(acquire.form == resource::ReleaseForm::DeleteArray);
                CPPL_CHECK(acquire.leaves == resource::integer(3));
                CPPL_CHECK(!acquire.may_return_null);
            }
        }
        CPPL_CHECK(dynamic < program.nodes.size());
        if (dynamic >= program.nodes.size()) {
            continue;
        }
        const resource::Node& acquired = program.nodes[dynamic];
        CPPL_CHECK(has_edge(acquired, resource::EdgeKind::Exceptional));
        const std::vector<std::size_t> cleanup =
            path_from(program, target_of(acquired, resource::EdgeKind::Exceptional));
        CPPL_CHECK_EQ(cleanup.size(), std::size_t{5});
        if (cleanup.size() == 5) {
            CPPL_CHECK(std::holds_alternative<resource::End>(program.nodes[cleanup[0]].operation));
            CPPL_CHECK(std::holds_alternative<resource::Release>(program.nodes[cleanup[1]].operation));
            CPPL_CHECK(std::holds_alternative<resource::End>(program.nodes[cleanup[2]].operation));
            CPPL_CHECK(std::holds_alternative<resource::Release>(program.nodes[cleanup[3]].operation));
            CPPL_CHECK(std::holds_alternative<resource::Unwind>(program.nodes[cleanup[4]].operation));
        }
        // The read of `b`, then all three objects begun at once, then the
        // pointer set; the array is planned as one run of its elements.
        const std::vector<std::size_t> normal = path_from(program, dynamic);
        CPPL_CHECK(normal.size() > 4);
        if (normal.size() > 4) {
            CPPL_CHECK(std::holds_alternative<resource::Read>(program.nodes[normal[1]].operation));
            const auto* begun = std::get_if<resource::Begin>(&program.nodes[normal[2]].operation);
            CPPL_CHECK(begun != nullptr);
            CPPL_CHECK(begun->leaves == 3);
            CPPL_CHECK(begun->established == resource::ObjectState::Initialized);
            CPPL_CHECK(std::holds_alternative<resource::Copy>(program.nodes[normal[3]].operation));
            const auto& planned = made.live[normal[3]];
            CPPL_CHECK(!planned.empty());
            CPPL_CHECK(planned.back().leaves == 3);
            CPPL_CHECK(planned.back().runs.size() == 1);
        }
        const auto ends = all_of_kind<resource::End>(program);
        const auto releases = all_of_kind<resource::Release>(program);
        std::size_t arrays = 0;
        for (const std::size_t index : releases) {
            const auto& release = std::get<resource::Release>(program.nodes[index].operation);
            if (release.form == resource::ReleaseForm::DeleteArray) {
                ++arrays;
                CPPL_CHECK(std::ranges::find(ends, index - 1) != ends.end());
                CPPL_CHECK(std::get<resource::End>(program.nodes[index - 1].operation).leaves == 3);
            }
        }
        CPPL_CHECK_EQ(arrays, std::size_t{1});

        const auto& quiet = program_of(*lowered, "quiet").program;
        CPPL_CHECK(!quiet.contract.exceptional.has_value());
        CPPL_CHECK_EQ(all_of_kind<resource::Terminate>(quiet).size(), std::size_t{1});

        const auto& guarded = program_of(*lowered, "guarded");
        const auto acquires = all_of_kind<resource::Acquire>(guarded.program);
        CPPL_CHECK_EQ(acquires.size(), std::size_t{1});
        if (acquires.size() == 1) {
            const auto& acquire = std::get<resource::Acquire>(guarded.program.nodes[acquires.front()].operation);
            CPPL_CHECK(acquire.may_return_null);
            CPPL_CHECK(acquire.form == resource::ReleaseForm::DeleteArray);
            CPPL_CHECK(!has_edge(guarded.program.nodes[acquires.front()], resource::EdgeKind::Exceptional));
        }
        const auto tests = all_of_kind<resource::TestNull>(guarded.program);
        CPPL_CHECK(!tests.empty());
        if (!tests.empty()) {
            const resource::Node& test = guarded.program.nodes[tests.front()];
            const auto* begun = std::get_if<resource::Begin>(
                &guarded.program.nodes[target_of(test, resource::EdgeKind::NotNull)].operation);
            CPPL_CHECK(begun != nullptr);
            CPPL_CHECK(begun->leaves == 2);
        }
    }
}

// Every memory-defined body is Checked: each initializer form and the bound
// deduced from it, elements written at literal indices before they are read,
// accesses through `p[i]`, `*(p + i)`, `&p[i]` and a stepped pointer, one past
// the end formed and not accessed, `delete[]` through an alias, of a pointer
// moved and moved back, and of a null pointer, routes that write different
// elements, a loop making and deleting an array, the exceptional route with
// locals live and a `noexcept` function. Their arithmetic is unsigned, so it
// owes no definedness (MEM-063).
CPPL_TEST(dynamic_arrays_used_within_their_bounds_are_checked) {
    const char* const source = "verified int made(int a)\n"
                               "{\n"
                               "    int b = a;\n"
                               "    int* p = new int[3]{b, 2};\n"
                               "    int v = p[2];\n"
                               "    delete[] p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified unsigned filled(unsigned a)\n"
                               "{\n"
                               "    unsigned* p = new unsigned[3];\n"
                               "    p[0] = a;\n"
                               "    p[1] = 2u;\n"
                               "    p[2] = p[0];\n"
                               "    unsigned v = p[1] + p[2];\n"
                               "    delete[] p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified unsigned valued()\n"
                               "{\n"
                               "    unsigned* p = new unsigned[3]();\n"
                               "    unsigned v = p[2];\n"
                               "    delete[] p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified unsigned braced()\n"
                               "{\n"
                               "    unsigned* q = ::new unsigned[2]{};\n"
                               "    unsigned v = q[1];\n"
                               "    ::delete[] q;\n"
                               "    return v;\n"
                               "}\n"
                               "verified unsigned partial(unsigned a)\n"
                               "{\n"
                               "    unsigned* p = new unsigned[4]{a, 1u};\n"
                               "    unsigned* q = new unsigned[]{1u, 2u, 3u};\n"
                               "    unsigned v = p[3] + p[0] + q[2];\n"
                               "    delete[] q;\n"
                               "    delete[] p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified unsigned walked()\n"
                               "{\n"
                               "    unsigned* p = new unsigned[4]{};\n"
                               "    unsigned* q = p + 1;\n"
                               "    *q = 4u;\n"
                               "    ++q;\n"
                               "    q[1] = 5u;\n"
                               "    unsigned* e = p + 4;\n"
                               "    unsigned* r = &p[2];\n"
                               "    unsigned v = *(p + 1) + *r + p[3];\n"
                               "    delete[] p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified void aliased()\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{};\n"
                               "    unsigned* q = p;\n"
                               "    delete[] q;\n"
                               "}\n"
                               "verified void returned()\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{};\n"
                               "    unsigned* q = p + 1;\n"
                               "    delete[] (q - 1);\n"
                               "}\n"
                               "verified void folded()\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{};\n"
                               "    delete[] (p + 1 - 1);\n"
                               "}\n"
                               "verified void nothing()\n"
                               "{\n"
                               "    unsigned* p = nullptr;\n"
                               "    delete[] p;\n"
                               "}\n"
                               "verified unsigned routes(unsigned a)\n"
                               "{\n"
                               "    unsigned* p = new unsigned[3];\n"
                               "    p[2] = 0u;\n"
                               "    if (a > 0u)\n"
                               "        p[0] = 1u;\n"
                               "    else\n"
                               "        p[0] = 2u;\n"
                               "    if (a > 1u)\n"
                               "        p[1] = 3u;\n"
                               "    unsigned v = p[0] + p[2];\n"
                               "    delete[] p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified void churns(unsigned n)\n"
                               "{\n"
                               "    unsigned i = 0u;\n"
                               "    while (i < n) {\n"
                               "        unsigned* p = new unsigned[2]{};\n"
                               "        p[1] = i;\n"
                               "        delete[] p;\n"
                               "        i = i + 1u;\n"
                               "    }\n"
                               "}\n"
                               "verified unsigned quiet(unsigned a) noexcept\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{a};\n"
                               "    unsigned v = p[0] + p[1];\n"
                               "    delete[] p;\n"
                               "    return v;\n"
                               "}\n"
                               "enum Size { two_elements = 2 };\n"
                               "verified bool typed()\n"
                               "{\n"
                               "    bool* f = new bool[two_elements]{true};\n"
                               "    char* c = new char[sizeof(unsigned)]{};\n"
                               "    Size* s = new Size[1]{two_elements};\n"
                               "    bool v = f[1];\n"
                               "    if (c[3] == 0)\n"
                               "        v = true;\n"
                               "    if (s[0] == two_elements)\n"
                               "        v = f[0];\n"
                               "    delete[] s;\n"
                               "    delete[] c;\n"
                               "    delete[] f;\n"
                               "    return v;\n"
                               "}\n"
                               "verified unsigned two(unsigned a)\n"
                               "{\n"
                               "    unsigned b = a;\n"
                               "    unsigned* p = new unsigned[2]{b};\n"
                               "    unsigned* q = new unsigned[3]{};\n"
                               "    unsigned v = p[1] + q[2];\n"
                               "    delete[] p;\n"
                               "    delete[] q;\n"
                               "    return v;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name :
             {"made", "filled", "valued", "braced", "partial", "walked", "aliased", "returned", "folded", "nothing",
              "routes", "churns", "quiet", "typed", "two"}) {
            expect_checked(*lowered, name, standard, __LINE__);
        }
    }
}

// The parenthesized initializer of an array, with a stated or a deduced
// bound, which C++20 admits (P0960): the elements it names, and the rest
// value-initialized.
CPPL_TEST(a_parenthesized_list_initializes_a_dynamic_array_from_cxx20) {
    const char* const source = "verified unsigned listed(unsigned a)\n"
                               "{\n"
                               "    unsigned* p = new unsigned[3](a, 1u);\n"
                               "    unsigned* q = new unsigned[](4u, 5u);\n"
                               "    unsigned v = p[0] + p[2] + q[1];\n"
                               "    delete[] q;\n"
                               "    delete[] p;\n"
                               "    return v;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        if (!parenthesized_lists(standard)) {
            continue;
        }
        const auto lowered = lower(source, standard);
        expect_checked(*lowered, "listed", standard, __LINE__);
    }
}

// The non-throwing form under its null test, in each spelling of one; the
// `delete[]` of one never tested makes the test itself.
CPPL_TEST(a_non_throwing_dynamic_array_under_its_null_test_is_checked) {
    const char* const source = "#include <new>\n"
                               "verified unsigned tested()\n"
                               "{\n"
                               "    unsigned* p = new (std::nothrow) unsigned[4]{};\n"
                               "    if (p == nullptr)\n"
                               "        return 0u;\n"
                               "    p[3] = 1u;\n"
                               "    unsigned v = p[3] + p[0];\n"
                               "    delete[] p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified unsigned listed()\n"
                               "{\n"
                               "    unsigned v = 0u;\n"
                               "    unsigned* p = new (std::nothrow) unsigned[3]{1u, 2u};\n"
                               "    if (p) {\n"
                               "        v = p[2];\n"
                               "        delete[] p;\n"
                               "    }\n"
                               "    return v;\n"
                               "}\n"
                               "verified void written()\n"
                               "{\n"
                               "    unsigned* p = new (std::nothrow) unsigned[2];\n"
                               "    if (!p)\n"
                               "        return;\n"
                               "    p[0] = 1u;\n"
                               "    delete[] p;\n"
                               "}\n"
                               "verified void untested()\n"
                               "{\n"
                               "    unsigned* p = new (std::nothrow) unsigned[2];\n"
                               "    delete[] p;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name : {"tested", "listed", "written", "untested"}) {
            expect_checked(*lowered, name, standard, __LINE__);
        }
    }
}

// A dynamic array never deleted is leaked: the certificate drops its chunks
// and release authority, or its guarded resources, explicitly on the edge
// into the exit, the exceptional exit of a later allocation among them, and
// the verdict is Checked (MEM-018). A certificate from which those drops are
// taken is rejected: a leak is never left unstated.
CPPL_TEST(a_leaked_dynamic_array_is_dropped_explicitly) {
    const char* const source = "#include <new>\n"
                               "verified unsigned leaks(unsigned a)\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{a};\n"
                               "    p[1] = 3u;\n"
                               "    return p[0];\n"
                               "}\n"
                               "verified void loses()\n"
                               "{\n"
                               "    unsigned* p = new (std::nothrow) unsigned[3];\n"
                               "}\n"
                               "verified void unwinds(unsigned a)\n"
                               "{\n"
                               "    unsigned b = a;\n"
                               "    unsigned* p = new unsigned[2]{b};\n"
                               "    unsigned* q = new unsigned[3];\n"
                               "    delete[] q;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name : {"leaks", "loses", "unwinds"}) {
            expect_checked(*lowered, name, standard, __LINE__);
            const auto decided = decide(program_of(*lowered, name));
            if (!decided->produced) {
                continue;
            }
            const auto is_drop = [](const resource::GhostStep& step) {
                return std::holds_alternative<resource::DropChunk>(step) ||
                       std::holds_alternative<resource::DropRelease>(step) ||
                       std::holds_alternative<resource::DropGuarded>(step);
            };
            auto& certificate = decided->certificate.functions.front();
            std::size_t dropped = 0;
            for (resource::EdgeProof& edge : certificate.edges) {
                dropped += static_cast<std::size_t>(std::ranges::count_if(edge.steps, is_drop));
                std::erase_if(edge.steps, is_drop);
            }
            CPPL_CHECK(dropped > 0);
            const resource::Verdict unstated = resource::check(decided->certificate, decided->evidence);
            CPPL_CHECK(unstated.assurance == resource::Assurance::Rejected);
        }
    }
}

// The undefined twins are lowered as written and refused by the checker:
// `delete` of an array and `delete[]` of a single object by the release form
// (MEM-012); `delete[]` of a pointer into the middle, whose offset the end of
// the region's leaves and the release owe to be zero (MEM-020); `delete[]`
// twice, and accesses after it through the pointer, an alias and a pointer to
// an element (MEM-013); an index past the end and before the first element
// (MEM-020); a read of an element never written, and of a non-throwing array
// never tested (MEM-011, MEM-013); and `delete[]` of a local array (MEM-012).
CPPL_TEST(undefined_uses_of_dynamic_arrays_are_refused_by_the_checker) {
    const char* const source = "#include <new>\n"
                               "verified void scalar_delete()\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{};\n"
                               "    delete p;\n"
                               "}\n"
                               "verified void array_delete()\n"
                               "{\n"
                               "    unsigned* p = new unsigned(1u);\n"
                               "    delete[] p;\n"
                               "}\n"
                               "verified void middle()\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{};\n"
                               "    delete[] (p + 1);\n"
                               "}\n"
                               "verified void element()\n"
                               "{\n"
                               "    unsigned* p = new unsigned[3]{};\n"
                               "    unsigned* e = &p[1];\n"
                               "    delete[] e;\n"
                               "}\n"
                               "verified void twice(unsigned a)\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{a};\n"
                               "    delete[] p;\n"
                               "    delete[] p;\n"
                               "}\n"
                               "verified unsigned reads(unsigned a)\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{a};\n"
                               "    delete[] p;\n"
                               "    return p[0];\n"
                               "}\n"
                               "verified void writes(unsigned a)\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{a};\n"
                               "    delete[] p;\n"
                               "    p[1] = 2u;\n"
                               "}\n"
                               "verified unsigned through_alias(unsigned a)\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{a};\n"
                               "    unsigned* q = p;\n"
                               "    delete[] p;\n"
                               "    return q[1];\n"
                               "}\n"
                               "verified unsigned through_element(unsigned a)\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{a};\n"
                               "    unsigned* e = p + 1;\n"
                               "    delete[] p;\n"
                               "    return *e;\n"
                               "}\n"
                               "verified unsigned past()\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{};\n"
                               "    unsigned v = p[2];\n"
                               "    delete[] p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified void written_past()\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{};\n"
                               "    p[2] = 1u;\n"
                               "    delete[] p;\n"
                               "}\n"
                               "verified unsigned before()\n"
                               "{\n"
                               "    unsigned* p = new unsigned[2]{};\n"
                               "    unsigned v = p[-1];\n"
                               "    delete[] p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified unsigned unwritten()\n"
                               "{\n"
                               "    unsigned* p = new unsigned[3];\n"
                               "    p[0] = 1u;\n"
                               "    unsigned v = p[1];\n"
                               "    delete[] p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified unsigned untested()\n"
                               "{\n"
                               "    unsigned* p = new (std::nothrow) unsigned[2]{};\n"
                               "    unsigned v = p[0];\n"
                               "    delete[] p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified void local()\n"
                               "{\n"
                               "    unsigned a[2] = {};\n"
                               "    unsigned* p = a;\n"
                               "    delete[] p;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name : {"scalar_delete", "array_delete", "local"}) {
            expect_refused(*lowered, name, "MEM-012", standard, __LINE__);
        }
        for (const std::string_view name : {"middle", "element", "past", "written_past", "before"}) {
            expect_refused(*lowered, name, "MEM-020", standard, __LINE__);
        }
        for (const std::string_view name :
             {"twice", "reads", "writes", "through_alias", "through_element", "untested"}) {
            expect_refused(*lowered, name, "MEM-013", standard, __LINE__);
        }
        expect_refused(*lowered, "unwritten", "MEM-011", standard, __LINE__);
    }
}

// What MEM-064 does not admit is refused by name, where it stands.
CPPL_TEST(dynamic_array_forms_outside_mem_064_are_refused_by_name) {
    struct Refused {
        std::string_view function;
        std::string_view source;
        std::string_view rule;
        std::string_view names;
    };
    const std::vector<Refused> forms{
        {"variable", "verified void variable(unsigned n)\n{\n    unsigned* p = new unsigned[n];\n    delete[] p;\n}\n",
         "MEM-064", "whose bound is not a literal"},
        {"computed", "verified void computed()\n{\n    unsigned* p = new unsigned[1 + 1];\n    delete[] p;\n}\n",
         "MEM-064", "whose bound is not a literal"},
        {"zero", "verified void zero()\n{\n    unsigned* p = new unsigned[0];\n    delete[] p;\n}\n", "MEM-064",
         "of zero elements"},
        {"huge", "verified void huge()\n{\n    char* p = new char[2097152];\n    delete[] p;\n}\n", "MEM-064",
         "more elements than the lowering follows"},
        {"aliased",
         "using Three = unsigned[3];\nverified void aliased()\n{\n    unsigned* p = new Three;\n    delete[] p;\n}\n",
         "MEM-064", "named by an alias of an array type"},
        {"aliased_value",
         "using Three = unsigned[3];\nverified void aliased_value()\n{\n    unsigned* p = new Three();\n"
         "    delete p;\n}\n",
         "MEM-064", "named by an alias of an array type"},
        {"templated",
         "template <class T> using Pair = T[2];\nverified void templated()\n{\n"
         "    unsigned* p = new Pair<unsigned>();\n    delete p;\n}\n",
         "MEM-064", "template specialization"},
        {"wrapped", "verified void wrapped()\n{\n    unsigned* p = new (unsigned[2]);\n    delete[] p;\n}\n", "MEM-064",
         "parenthesized type-id"},
        {"constants",
         "verified void constants()\n{\n    const unsigned* p = new const unsigned[2]{};\n    delete[] p;\n}\n",
         "MEM-064", "cv-qualified type"},
        {"placed", "verified void placed()\n{\n    unsigned x[2] = {};\n    unsigned* p = new (x) unsigned[2];\n}\n",
         "MEM-064", "a placement 'new[]' other than 'new (std::nothrow)'"},
        {"reading",
         "verified void reading(unsigned a)\n{\n    unsigned* p = new (std::nothrow) unsigned[2]{a};\n"
         "    delete[] p;\n}\n",
         "MEM-064", "the initializer of a non-throwing 'new[]' that reads an object"},
        {"braced", "verified void braced()\n{\n    unsigned* p = new unsigned[2]{{1u}, 2u};\n    delete[] p;\n}\n",
         "MEM-064", "whose element is initialized by a braced list"},
        {"replaced",
         "void* operator new[](std::size_t size);\nverified void replaced()\n{\n"
         "    unsigned* p = new unsigned[2];\n    delete[] p;\n}\n",
         "MEM-056", "declares an allocation or deallocation function of its own"},
        {"released",
         "void operator delete[](void* p) noexcept;\nverified void released()\n{\n"
         "    unsigned* p = nullptr;\n    delete[] p;\n}\n",
         "MEM-056", "declares an allocation or deallocation function of its own"},
        {"dereferences", "verified unsigned dereferences()\n{\n    return *new unsigned[2]{};\n}\n", "MEM-056",
         "a 'new' other than the whole initializer of a local pointer"},
        {"discards", "verified void discards()\n{\n    delete[] new unsigned[2];\n}\n", "MEM-056",
         "a 'new' other than the whole initializer of a local pointer"},
        {"one_route",
         "verified unsigned one_route(unsigned a)\n{\n    unsigned* p = new unsigned[2]{};\n    if (a > 0u)\n"
         "        delete[] p;\n    return a;\n}\n",
         "MEM-056", "the objects 'new' made that exist where routes meet here differ"},
        {"two_dimensions",
         "verified void two_dimensions()\n{\n    unsigned (*p)[3] = new unsigned[2][3];\n    delete[] p;\n}\n",
         "MEM-055", "is a pointer to"},
    };
    for (const std::string_view standard : kStandards) {
        for (const Refused& form : forms) {
            const auto lowered = lower("#include <new>\n#include <cstddef>\n" + std::string(form.source), standard);
            expect_refused_by_name(*lowered, form.function, form.rule, form.names, standard, __LINE__);
        }
    }
}
