// Local arrays of scalars, subscripts, array-to-pointer conversion and
// pointer arithmetic under the memory safety profile (SPEC.md MEM-057).
//
// Each body is lowered by the bridge, its certificate is produced through the
// checker's own rules from the lowering's plan, every proposition it cites is
// put to the kernel as the compile's gate puts it, and the independent checker
// decides: constant indices, indices the kernel bounds, partial
// initialization read where it was written, pointer walks and one past the end
// formed but not accessed are Checked. Their nearest twins are refused by the
// checker's rules: an index past the end, an index nothing bounds, a wrapped
// unsigned index, a read of an element never written, an access one past the
// end, an offset beyond it and an access after the array's lifetime ended.
// Forms the lowering does not model are refused by name. Each case runs in
// C++17, C++20, C++23 and C++26.
//
// SPEC: MEM-011, MEM-013, MEM-018, MEM-020, MEM-047, MEM-050, MEM-055, MEM-057, MEM-062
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

#include <cstddef>
#include <cstdint>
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

// The plan of a lowered program: one chunk per scalar, and one per run of an
// array's elements.
Plan plan_of(const clangbridge::ResourceProgram& lowered) {
    Plan plan;
    for (const auto& live : lowered.live) {
        auto& entry = plan.emplace_back();
        for (const auto& object : live) {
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

// What the checker decided of one function: the producer's refusal, which
// is a rule of the checker's, or the verdict on the certificate with every
// cited proposition put to the kernel first.
struct Decided {
    std::expected<obligations::ProducedCertificate, std::string> produced = std::unexpected("not produced");
    resource::Verdict verdict;
    std::size_t proven = 0;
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
                ++decided.proven;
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
        testing::fail(__FILE__, line, named(name, standard) + " has no certificate: " + decided.produced.error());
        return;
    }
    if (decided.verdict.assurance != resource::Assurance::Checked || !decided.verdict.assumptions.empty()) {
        testing::fail(__FILE__, line, named(name, standard) + " is not checked: " + decided.verdict.refusal);
    }
}

// Refused by the rule `rule` of the checker, whether the producer met it
// while building the certificate or the checker while checking it.
void expect_refused(const Lowered& lowered, std::string_view name, std::string_view rule, std::string_view standard,
                    int line) {
    const Decided decided = decide(program_of(lowered, name));
    const std::string refusal = decided.produced ? decided.verdict.refusal : decided.produced.error();
    if (decided.produced && decided.verdict.assurance != resource::Assurance::Rejected) {
        testing::fail(__FILE__, line, named(name, standard) + " was not refused");
    } else if (refusal.find(rule) == std::string::npos) {
        testing::fail(__FILE__, line, named(name, standard) + " was refused otherwise: " + refusal);
    }
}

void expect_unmodeled(const Lowered& lowered, std::string_view name, std::string_view rule, std::string_view what,
                      std::string_view standard, int line) {
    const auto& refusal = refusal_of(lowered, name);
    if (refusal.rule != rule || refusal.message.find(what) == std::string::npos) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " was refused otherwise: " + refusal.rule + ": " + refusal.message);
    }
}

template <typename Op> std::vector<const Op*> all_of(const resource::Function& program) {
    std::vector<const Op*> found;
    for (const auto& node : program.nodes) {
        if (const auto* op = std::get_if<Op>(&node.operation)) {
            found.push_back(op);
        }
    }
    return found;
}

} // namespace

// An array is one region of its elements: acquired, begun whole, an element
// reached by an offset from the first and read one leaf at a time, ended
// whole and released. A write of one element of an indeterminate array is
// planned as its own run.
CPPL_TEST(an_array_is_lowered_as_one_region_of_its_elements) {
    const char* const source = "verified int first()\n"
                               "{\n"
                               "    int a[3] = {1, 2};\n"
                               "    return a[2];\n"
                               "}\n"
                               "verified int runs()\n"
                               "{\n"
                               "    int a[4];\n"
                               "    a[1] = 5;\n"
                               "    return a[1];\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        const auto& first = program_of(*lowered, "first");
        check_well_formed(first);
        const auto acquired = all_of<resource::Acquire>(first.program);
        CPPL_CHECK_EQ(acquired.size(), std::size_t{1});
        CPPL_CHECK(acquired.front()->leaves == resource::integer(3));
        const auto begun = all_of<resource::Begin>(first.program);
        CPPL_CHECK_EQ(begun.size(), std::size_t{1});
        CPPL_CHECK_EQ(begun.front()->leaves, std::uint32_t{3});
        CPPL_CHECK(begun.front()->established == resource::ObjectState::Initialized);
        const auto offsets = all_of<resource::Offset>(first.program);
        CPPL_CHECK_EQ(offsets.size(), std::size_t{1});
        CPPL_CHECK(offsets.front()->pointer == begun.front()->result);
        CPPL_CHECK(offsets.front()->index == resource::integer(2));
        const auto reads = all_of<resource::Read>(first.program);
        CPPL_CHECK_EQ(reads.size(), std::size_t{1});
        CPPL_CHECK(reads.front()->pointer == offsets.front()->result);
        CPPL_CHECK_EQ(reads.front()->leaves, std::uint32_t{1});
        const auto ended = all_of<resource::End>(first.program);
        CPPL_CHECK_EQ(ended.size(), std::size_t{1});
        CPPL_CHECK_EQ(ended.front()->leaves, std::uint32_t{3});

        const auto& runs = program_of(*lowered, "runs");
        check_well_formed(runs);
        std::size_t write = 0;
        for (std::size_t index = 0; index < runs.program.nodes.size(); ++index) {
            if (std::holds_alternative<resource::Write>(runs.program.nodes[index].operation)) {
                write = index;
            }
        }
        CPPL_CHECK(write != 0);
        // Where the write stands its element is a run of its own, so that the
        // write leaves it alone initialized.
        CPPL_CHECK_EQ(runs.live[write].size(), std::size_t{1});
        const auto& split = runs.live[write].front().runs;
        CPPL_CHECK_EQ(split.size(), std::size_t{3});
        if (split.size() != 3) {
            continue;
        }
        CPPL_CHECK_EQ(split[1].lo, std::uint32_t{1});
        CPPL_CHECK_EQ(split[1].hi, std::uint32_t{2});
        CPPL_CHECK(split[1].state == resource::ObjectState::Indeterminate);
        const auto& written = runs.live[write + 1].front().runs;
        CPPL_CHECK_EQ(written.size(), std::size_t{3});
        CPPL_CHECK(written.size() == 3 && written[1].state == resource::ObjectState::Initialized);
    }
}

// Constant indices, braced initialization, partial initialization read where
// it was written, routes that write different elements, a loop writing at a
// constant index, indices the kernel bounds from their type or their
// arithmetic, and an index bounded by a branch on an earlier read of the same
// unchanged version, which names both reads' value (MEM-062).
// Element values are not named (MEM-062), so arithmetic over them is
// unsigned, which is defined on every value (MEM-063).
CPPL_TEST(element_accesses_whose_bounds_are_established_are_checked) {
    const char* const source = "verified unsigned constants()\n"
                               "{\n"
                               "    unsigned a[4];\n"
                               "    a[0] = 1u;\n"
                               "    a[3] = 4u;\n"
                               "    a[0] += a[3];\n"
                               "    return a[0];\n"
                               "}\n"
                               "verified unsigned listed()\n"
                               "{\n"
                               "    unsigned b[3] = {1u};\n"
                               "    unsigned c[2] = {};\n"
                               "    unsigned d[] = {4u, 5u};\n"
                               "    return b[2] + c[1] + d[1];\n"
                               "}\n"
                               "verified int partial()\n"
                               "{\n"
                               "    int a[4];\n"
                               "    a[1] = 7;\n"
                               "    a[2] = a[1];\n"
                               "    return a[2];\n"
                               "}\n"
                               "verified unsigned routes(int x)\n"
                               "{\n"
                               "    unsigned a[3];\n"
                               "    a[2] = 0u;\n"
                               "    if (x > 0)\n"
                               "        a[0] = 1u;\n"
                               "    else\n"
                               "        a[0] = 2u;\n"
                               "    if (x > 1)\n"
                               "        a[1] = 3u;\n"
                               "    return a[0] + a[2];\n"
                               "}\n"
                               "verified unsigned looped(unsigned n)\n"
                               "{\n"
                               "    unsigned a[2] = {};\n"
                               "    for (unsigned i = 0u; i < n; ++i)\n"
                               "        a[1] = i;\n"
                               "    return a[1];\n"
                               "}\n"
                               "verified unsigned typed(unsigned char c, bool b)\n"
                               "{\n"
                               "    unsigned a[256] = {};\n"
                               "    bool f[2] = {true, false};\n"
                               "    a[c] = 1u;\n"
                               "    return a[c] + f[b];\n"
                               "}\n"
                               "verified int modulo(unsigned u)\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    return a[u % 4u];\n"
                               "}\n"
                               "verified int swapped()\n"
                               "{\n"
                               "    int a[2] = {3, 4};\n"
                               "    return 1[a];\n"
                               "}\n"
                               "verified int guarded(unsigned i)\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    if (i < 4u)\n"
                               "        return a[i];\n"
                               "    return 0;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name :
             {"constants", "listed", "partial", "routes", "looped", "typed", "modulo", "swapped", "guarded"}) {
            check_well_formed(program_of(*lowered, name));
            expect_checked(*lowered, name, standard, __LINE__);
        }
    }
}

// Pointers into an array: the array converted, `&` of an element, offsets in
// both orders and both directions, steps of a local pointer, subscripts and
// `*` through it, one past the end formed and never accessed, and a pointer
// to a scalar offset to one past it. The elements are unsigned, so their sum
// is defined on every value (MEM-063).
CPPL_TEST(pointer_walks_within_the_array_are_checked) {
    const char* const source = "verified unsigned walk()\n"
                               "{\n"
                               "    unsigned a[4] = {};\n"
                               "    unsigned* p = a;\n"
                               "    *p = 1u;\n"
                               "    ++p;\n"
                               "    p[1] = 2u;\n"
                               "    p += 2;\n"
                               "    *p = 3u;\n"
                               "    p--;\n"
                               "    p -= 1;\n"
                               "    unsigned* q = &a[1];\n"
                               "    unsigned* r = 1 + q;\n"
                               "    return *q + *(r - 1) + p[2];\n"
                               "}\n"
                               "verified int past()\n"
                               "{\n"
                               "    int a[2] = {5, 6};\n"
                               "    int* end = a + 2;\n"
                               "    int* also = &a[1];\n"
                               "    end = end - 2;\n"
                               "    return *end;\n"
                               "}\n"
                               "verified int single()\n"
                               "{\n"
                               "    int x = 1;\n"
                               "    int* p = &x;\n"
                               "    int* e = p + 1;\n"
                               "    return *p;\n"
                               "}\n"
                               "verified int written()\n"
                               "{\n"
                               "    int a[3];\n"
                               "    int* p = a + 1;\n"
                               "    *p = 4;\n"
                               "    return a[1];\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name : {"walk", "past", "single", "written"}) {
            check_well_formed(program_of(*lowered, name));
            expect_checked(*lowered, name, standard, __LINE__);
        }
    }
}

// The nearest twins, each refused by a rule of the checker: past the end, by
// no bound, by an unsigned index that wrapped, an element never written, one
// past the end accessed, `&` of the element one past the end (an indirection,
// not an offset: MEM-055), an offset beyond one past the end, and accesses
// after the array's lifetime ended.
CPPL_TEST(element_accesses_whose_bounds_fail_are_refused_by_the_checker) {
    const char* const source = "verified int beyond()\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    return a[4];\n"
                               "}\n"
                               "verified void written_beyond()\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    a[4] = 1;\n"
                               "}\n"
                               "verified int unbounded(unsigned i)\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    return a[i];\n"
                               "}\n"
                               "verified int negative(int i)\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    return a[i % 4];\n"
                               "}\n"
                               "verified int wrapped(unsigned char c)\n"
                               "{\n"
                               "    int a[256] = {};\n"
                               "    return a[c - 1u];\n"
                               "}\n"
                               "verified int unwritten()\n"
                               "{\n"
                               "    int a[4];\n"
                               "    a[0] = 1;\n"
                               "    return a[1];\n"
                               "}\n"
                               "verified int some_routes(int x)\n"
                               "{\n"
                               "    int a[2];\n"
                               "    if (x > 0)\n"
                               "        a[0] = 1;\n"
                               "    return a[0];\n"
                               "}\n"
                               "verified int itself()\n"
                               "{\n"
                               "    int a[2] = {a[1], 1};\n"
                               "    return a[0];\n"
                               "}\n"
                               "verified int past_end()\n"
                               "{\n"
                               "    int a[2] = {};\n"
                               "    int* p = a + 2;\n"
                               "    return *p;\n"
                               "}\n"
                               "verified void past_one_past()\n"
                               "{\n"
                               "    int a[2] = {};\n"
                               "    int* p = a;\n"
                               "    p += 3;\n"
                               "}\n"
                               "verified int before()\n"
                               "{\n"
                               "    int a[2] = {};\n"
                               "    int* p = a;\n"
                               "    --p;\n"
                               "    return 0;\n"
                               "}\n"
                               "verified int past_scalar()\n"
                               "{\n"
                               "    int x = 1;\n"
                               "    int* p = &x;\n"
                               "    return p[1];\n"
                               "}\n"
                               "verified int ended()\n"
                               "{\n"
                               "    int keep = 0;\n"
                               "    int* p = &keep;\n"
                               "    {\n"
                               "        int a[2] = {};\n"
                               "        p = a;\n"
                               "    }\n"
                               "    return *p;\n"
                               "}\n"
                               "verified int address_past()\n"
                               "{\n"
                               "    int a[2] = {};\n"
                               "    int* p = &a[2];\n"
                               "    return 0;\n"
                               "}\n"
                               "verified int ended_offset()\n"
                               "{\n"
                               "    int keep = 0;\n"
                               "    int* p = &keep;\n"
                               "    {\n"
                               "        int a[2] = {};\n"
                               "        p = a;\n"
                               "    }\n"
                               "    return p[1];\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name : {"beyond", "written_beyond", "unbounded", "negative", "wrapped", "past_end",
                                            "past_one_past", "before", "past_scalar", "address_past"}) {
            expect_refused(*lowered, name, "MEM-020", standard, __LINE__);
        }
        for (const std::string_view name : {"unwritten", "some_routes", "itself"}) {
            expect_refused(*lowered, name, "MEM-011", standard, __LINE__);
        }
        for (const std::string_view name : {"ended", "ended_offset"}) {
            expect_refused(*lowered, name, "MEM-013", standard, __LINE__);
        }
    }
}

// What the lowering does not model is refused by name (MEM-057).
CPPL_TEST(array_forms_the_lowering_does_not_model_are_refused_by_name) {
    const char* const source = "verified int two_dimensions()\n"
                               "{\n"
                               "    int m[2][2] = {};\n"
                               "    return 0;\n"
                               "}\n"
                               "verified int of_pointers()\n"
                               "{\n"
                               "    int x = 0;\n"
                               "    int* ps[2] = {&x, &x};\n"
                               "    return 0;\n"
                               "}\n"
                               "verified int of_doubles()\n"
                               "{\n"
                               "    double d[2] = {};\n"
                               "    return 0;\n"
                               "}\n"
                               "verified int text()\n"
                               "{\n"
                               "    char s[4] = \"abc\";\n"
                               "    return s[0];\n"
                               "}\n"
                               "verified int nested()\n"
                               "{\n"
                               "    int a[2] = {{1}, 2};\n"
                               "    return a[0];\n"
                               "}\n"
                               "verified int deduced()\n"
                               "{\n"
                               "    int a[2] = {};\n"
                               "    auto p = a;\n"
                               "    return *p;\n"
                               "}\n"
                               "verified int deduced_pointer()\n"
                               "{\n"
                               "    int a[2] = {};\n"
                               "    auto* p = a;\n"
                               "    return *p;\n"
                               "}\n"
                               "verified int whole()\n"
                               "{\n"
                               "    int a[2] = {};\n"
                               "    a;\n"
                               "    return 0;\n"
                               "}\n"
                               "verified int bound_element()\n"
                               "{\n"
                               "    int a[2] = {};\n"
                               "    int& r = a[0];\n"
                               "    return r;\n"
                               "}\n"
                               "verified int difference()\n"
                               "{\n"
                               "    int a[2] = {};\n"
                               "    int* p = a;\n"
                               "    int* q = a + 1;\n"
                               "    return static_cast<int>(q - p);\n"
                               "}\n"
                               "verified int compared()\n"
                               "{\n"
                               "    int a[2] = {};\n"
                               "    int* p = a;\n"
                               "    int* q = a + 1;\n"
                               "    if (p < q)\n"
                               "        return 1;\n"
                               "    return 0;\n"
                               "}\n"
                               "verified int diverging(int x)\n"
                               "{\n"
                               "    int a[2] = {};\n"
                               "    int* p = a;\n"
                               "    if (x > 0)\n"
                               "        ++p;\n"
                               "    return *p;\n"
                               "}\n"
                               "verified int walked(int n)\n"
                               "{\n"
                               "    int a[4] = {};\n"
                               "    int* p = a;\n"
                               "    for (int i = 0; i < n; ++i)\n"
                               "        ++p;\n"
                               "    return 0;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        expect_unmodeled(*lowered, "two_dimensions", "MEM-057", "more than one dimension", standard, __LINE__);
        expect_unmodeled(*lowered, "of_pointers", "MEM-057", "an array of", standard, __LINE__);
        expect_unmodeled(*lowered, "of_doubles", "MEM-057", "an array of", standard, __LINE__);
        expect_unmodeled(*lowered, "text", "MEM-057", "string literal", standard, __LINE__);
        expect_unmodeled(*lowered, "nested", "MEM-057", "braced list", standard, __LINE__);
        expect_unmodeled(*lowered, "deduced", "MEM-057", "'auto' deduces from an array", standard, __LINE__);
        expect_unmodeled(*lowered, "deduced_pointer", "MEM-057", "'auto' deduces from an array", standard, __LINE__);
        expect_unmodeled(*lowered, "whole", "MEM-057", "other than by its conversion to a pointer", standard, __LINE__);
        expect_unmodeled(*lowered, "bound_element", "MEM-057", "bound to an element", standard, __LINE__);
        expect_unmodeled(*lowered, "difference", "MEM-057", "on a pointer", standard, __LINE__);
        expect_unmodeled(*lowered, "compared", "MEM-055", "on a pointer", standard, __LINE__);
        expect_unmodeled(*lowered, "diverging", "MEM-057", "different elements", standard, __LINE__);
        expect_unmodeled(*lowered, "walked", "MEM-057", "different elements", standard, __LINE__);
    }
}

// Forms refused before the lowering reaches an element: an array parameter,
// a reference or a pointer to an array, and a structured binding.
CPPL_TEST(arrays_outside_local_objects_are_refused) {
    const char* const source = "verified int parameter(int a[4])\n"
                               "{\n"
                               "    return 0;\n"
                               "}\n"
                               "verified int referenced()\n"
                               "{\n"
                               "    int a[2] = {};\n"
                               "    int (&r)[2] = a;\n"
                               "    return 0;\n"
                               "}\n"
                               "verified int pointed()\n"
                               "{\n"
                               "    int a[2] = {};\n"
                               "    int (*p)[2] = &a;\n"
                               "    return 0;\n"
                               "}\n"
                               "verified int bound()\n"
                               "{\n"
                               "    int a[2] = {};\n"
                               "    auto [x, y] = a;\n"
                               "    return x;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name : {"parameter", "referenced", "pointed", "bound"}) {
            const auto& refusal = refusal_of(*lowered, name);
            CPPL_CHECK(!refusal.rule.empty());
        }
    }
}
