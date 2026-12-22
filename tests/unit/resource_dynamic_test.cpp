// Dynamic storage in the resource program (SPEC.md MEM-056): `new` and
// `delete` of scalars, `new (std::nothrow)` under its null test, the
// exceptional edge of a throwing allocation, and the leaks the certificate
// drops.
//
// Each body is lowered under the profile, its certificate produced through
// the checker's own rules and decided by the independent checker. The shape
// of the lowered program is checked first; then every memory-defined body is
// Checked with no evidence obligation; then its nearest undefined twins --
// a read and a write after `delete`, a `delete` twice, through an alias after
// the object was deleted and of a local's address, a non-throwing `new` used
// without its test, and a read of `new int` before a write -- are lowered all
// the same and refused by the checker's rules, never by the lowering; last,
// the forms MEM-056 does not admit are refused by name. Each case runs in
// C++17, C++20, C++23 and C++26.
//
// SPEC: MEM-011, MEM-012, MEM-013, MEM-014, MEM-017, MEM-018, MEM-056
// TRUST.md TCB-MEM-006

#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/context.hpp"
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

struct Document {
    kernel::Context definitions;
    resource::Certificate certificate;
    std::expected<obligations::ProducedCertificate, std::string> produced = std::unexpected("not produced");

    [[nodiscard]] resource::Verdict check() const {
        resource::Evidence evidence;
        evidence.digest = kDigest;
        evidence.context = &definitions;
        return resource::check(certificate, evidence);
    }
};

// The plan the producer is given: the chunks each node's objects are held
// by. An object whose resources are guarded is held by no chunk.
std::vector<std::vector<obligations::PlannedChunk>> plan_of(const clangbridge::ResourceProgram& lowered) {
    std::vector<std::vector<obligations::PlannedChunk>> plan;
    for (const auto& live : lowered.live) {
        auto& entry = plan.emplace_back();
        for (const auto& object : live) {
            if (!object.guarded) {
                entry.push_back(obligations::PlannedChunk{object.region, object.state, object.version});
            }
        }
    }
    return plan;
}

Document produced(const clangbridge::ResourceProgram& lowered) {
    Document document;
    resource::Function program = lowered.program;
    program.contract.implementation = "sha256:test";
    document.certificate.binding =
        resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                          std::string(kernel::kFormalCoreVersion), "c++ x86_64 memory-safe", kDigest};
    document.certificate.functions.push_back(resource::FunctionCertificate{std::move(program), {}, {}});
    const auto plan = plan_of(lowered);
    document.produced = obligations::produce_certificate(document.certificate, document.definitions, 0, plan, 0);
    return document;
}

std::string where(std::string_view name, std::string_view standard) {
    return "'" + std::string(name) + "' in " + std::string(standard);
}

void expect_checked(const Lowered& lowered, std::string_view name, std::string_view standard, int line) {
    const Document document = produced(program_of(lowered, name));
    if (!document.produced) {
        testing::fail(__FILE__, line, where(name, standard) + " has no certificate: " + document.produced.error());
        return;
    }
    if (!document.produced->obligations.empty()) {
        testing::fail(__FILE__, line, where(name, standard) + " owes evidence obligations");
    }
    const resource::Verdict verdict = document.check();
    if (verdict.assurance != resource::Assurance::Checked || !verdict.assumptions.empty()) {
        testing::fail(__FILE__, line, where(name, standard) + " is not checked: " + verdict.refusal);
    }
}

// Lowered, and refused by the checker's rule `rule` when its certificate is
// produced through the checker's own rules.
void expect_refused_by_checker(const Lowered& lowered, std::string_view name, std::string_view rule,
                               std::string_view standard, int line) {
    const auto& function = function_named(lowered, name);
    if (!function.resource_program.has_value()) {
        testing::fail(__FILE__, line,
                      where(name, standard) + " was refused by the lowering, not the checker: " +
                          (function.resource_refusal ? function.resource_refusal->message : "nothing"));
        return;
    }
    const Document document = produced(*function.resource_program);
    if (document.produced) {
        testing::fail(__FILE__, line, where(name, standard) + " was given a certificate");
    } else if (document.produced.error().find(rule) == std::string::npos) {
        testing::fail(__FILE__, line, where(name, standard) + " was refused otherwise: " + document.produced.error());
    }
}

void expect_refused_by_name(const Lowered& lowered, std::string_view name, std::string_view rule,
                            std::string_view names, std::string_view standard, int line) {
    const auto& function = function_named(lowered, name);
    if (function.resource_program.has_value() || !function.resource_refusal.has_value()) {
        testing::fail(__FILE__, line, where(name, standard) + " was not refused by the lowering");
        return;
    }
    const auto& refusal = *function.resource_refusal;
    if (refusal.rule != rule || refusal.message.find(names) == std::string::npos ||
        refusal.message.find("(SPEC.md " + std::string(rule) + ")") == std::string::npos ||
        refusal.location.line == 0) {
        testing::fail(__FILE__, line,
                      where(name, standard) + " was refused under " + refusal.rule + " as: " + refusal.message);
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

const char* const kShapes = "#include <new>\n"
                            "verified int made(int a)\n"
                            "{\n"
                            "    int b = a;\n"
                            "    int* p = new int(b);\n"
                            "    int v = *p;\n"
                            "    delete p;\n"
                            "    return v;\n"
                            "}\n"
                            "verified int quiet(int a) noexcept\n"
                            "{\n"
                            "    int* p = new int{a};\n"
                            "    delete p;\n"
                            "    return a;\n"
                            "}\n"
                            "verified void guarded()\n"
                            "{\n"
                            "    int* p = new (std::nothrow) int(5);\n"
                            "    if (p)\n"
                            "        delete p;\n"
                            "}\n";

} // namespace

// `new int(b)`: the storage is acquired, dynamic and released by the scalar
// `delete`, with an exceptional edge through the cleanup of `b` and of `a`,
// the last declared first, to `Unwind`; the initializer is read, the object
// begun initialized, and the pointer set; `delete` ends it and releases it by
// its form. In a `noexcept` function the exceptional edge terminates. A
// non-throwing `new` acquires guarded storage with no exceptional edge; its
// object begins on the not-null route of the test of its pointer.
CPPL_TEST(new_and_delete_lower_to_their_operations) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kShapes, standard);

        const auto& made = program_of(*lowered, "made");
        const resource::Function& program = made.program;
        CPPL_CHECK(program.contract.exceptional.has_value());
        CPPL_CHECK(program.contract.exceptional == resource::Outcome{});
        std::size_t dynamic = program.nodes.size();
        for (const std::size_t index : all_of_kind<resource::Acquire>(program)) {
            const auto& acquire = std::get<resource::Acquire>(program.nodes[index].operation);
            if (acquire.storage == resource::StorageKind::Dynamic) {
                dynamic = index;
                CPPL_CHECK(acquire.form == resource::ReleaseForm::DeleteScalar);
                CPPL_CHECK(!acquire.may_return_null);
            }
        }
        CPPL_CHECK(dynamic < program.nodes.size());
        if (dynamic >= program.nodes.size()) {
            continue;
        }
        const resource::Node& acquired = program.nodes[dynamic];
        CPPL_CHECK(has_edge(acquired, resource::EdgeKind::Normal));
        CPPL_CHECK(has_edge(acquired, resource::EdgeKind::Exceptional));
        std::size_t exceptional = 0;
        for (const resource::Edge& edge : acquired.edges) {
            if (edge.kind == resource::EdgeKind::Exceptional) {
                exceptional = edge.target;
            }
        }
        // b ends and is released, then a, then the function unwinds.
        const std::vector<std::size_t> cleanup = path_from(program, exceptional);
        CPPL_CHECK_EQ(cleanup.size(), std::size_t{5});
        if (cleanup.size() == 5) {
            CPPL_CHECK(std::holds_alternative<resource::End>(program.nodes[cleanup[0]].operation));
            CPPL_CHECK(std::holds_alternative<resource::Release>(program.nodes[cleanup[1]].operation));
            CPPL_CHECK(std::holds_alternative<resource::End>(program.nodes[cleanup[2]].operation));
            CPPL_CHECK(std::holds_alternative<resource::Release>(program.nodes[cleanup[3]].operation));
            CPPL_CHECK(std::holds_alternative<resource::Unwind>(program.nodes[cleanup[4]].operation));
            CPPL_CHECK(made.live[cleanup[4]].empty());
        }
        // The normal route: the read of `b`, the beginning, the pointer set.
        const std::vector<std::size_t> normal = path_from(program, dynamic);
        CPPL_CHECK(normal.size() > 4);
        if (normal.size() > 4) {
            CPPL_CHECK(std::holds_alternative<resource::Read>(program.nodes[normal[1]].operation));
            const auto* begun = std::get_if<resource::Begin>(&program.nodes[normal[2]].operation);
            CPPL_CHECK(begun != nullptr);
            if (begun != nullptr) {
                CPPL_CHECK(begun->established == resource::ObjectState::Initialized);
            }
            CPPL_CHECK(std::holds_alternative<resource::Copy>(program.nodes[normal[3]].operation));
            // The dynamic object is planned, after the automatic ones.
            CPPL_CHECK(!made.live[normal[2]].empty());
        }
        const auto releases = all_of_kind<resource::Release>(program);
        CPPL_CHECK(std::ranges::count_if(releases, [&](std::size_t index) {
                       return std::get<resource::Release>(program.nodes[index].operation).form ==
                              resource::ReleaseForm::DeleteScalar;
                   }) == 1);

        const auto& quiet = program_of(*lowered, "quiet").program;
        CPPL_CHECK(!quiet.contract.exceptional.has_value());
        CPPL_CHECK_EQ(all_of_kind<resource::Terminate>(quiet).size(), std::size_t{1});
        CPPL_CHECK(all_of_kind<resource::Unwind>(quiet).empty());

        const auto& guarded = program_of(*lowered, "guarded");
        const resource::Function& tested = guarded.program;
        const auto acquires = all_of_kind<resource::Acquire>(tested);
        CPPL_CHECK_EQ(acquires.size(), std::size_t{1});
        if (acquires.size() == 1) {
            const auto& acquire = std::get<resource::Acquire>(tested.nodes[acquires.front()].operation);
            CPPL_CHECK(acquire.may_return_null);
            CPPL_CHECK(!has_edge(tested.nodes[acquires.front()], resource::EdgeKind::Exceptional));
            CPPL_CHECK(guarded.live[acquires.front() + 1].size() == 1 &&
                       guarded.live[acquires.front() + 1].front().guarded);
        }
        const auto tests = all_of_kind<resource::TestNull>(tested);
        CPPL_CHECK_EQ(tests.size(), std::size_t{1});
        if (tests.size() == 1) {
            const resource::Node& test = tested.nodes[tests.front()];
            CPPL_CHECK(has_edge(test, resource::EdgeKind::NotNull) && has_edge(test, resource::EdgeKind::Null));
            const std::size_t opened = test.edges.front().target;
            CPPL_CHECK(test.edges.front().kind == resource::EdgeKind::NotNull);
            CPPL_CHECK(std::holds_alternative<resource::Begin>(tested.nodes[opened].operation));
        }
        CPPL_CHECK(!tested.contract.exceptional.has_value());
    }
}

// Every memory-defined body is Checked, with no evidence obligation: each
// initializer form, a write before the read of `new int`, `::new` and
// `::delete`, an assignment of `new` reading the old object, a deletion
// through a copy, a loop allocating and deleting, the exceptional path of a
// function with automatic objects and a `noexcept` one.
CPPL_TEST(new_use_and_delete_are_checked) {
    const char* const source = "#include <new>\n"
                               "verified int made(int a)\n"
                               "{\n"
                               "    int b = a;\n"
                               "    int* p = new int(b);\n"
                               "    int v = *p;\n"
                               "    delete p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified int forms(int a)\n"
                               "{\n"
                               "    int* p = new int;\n"
                               "    *p = a;\n"
                               "    int* q = new int();\n"
                               "    int* r = new int{};\n"
                               "    long* s = ::new long{7};\n"
                               "    int v = *p + *q + *r;\n"
                               "    ::delete s;\n"
                               "    delete r;\n"
                               "    delete q;\n"
                               "    delete p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified int renews(int a)\n"
                               "{\n"
                               "    int* p = new int(a);\n"
                               "    int* old = p;\n"
                               "    p = new int(*p);\n"
                               "    delete old;\n"
                               "    *p = 2;\n"
                               "    int v = *p;\n"
                               "    int* q = p;\n"
                               "    delete q;\n"
                               "    return v;\n"
                               "}\n"
                               "verified void churns(int n)\n"
                               "{\n"
                               "    int i = 0;\n"
                               "    while (i < n) {\n"
                               "        int* p = new int(i);\n"
                               "        delete p;\n"
                               "        i = i + 1;\n"
                               "    }\n"
                               "}\n"
                               "verified int quiet(int a) noexcept\n"
                               "{\n"
                               "    int* p = new int{a};\n"
                               "    delete p;\n"
                               "    return a;\n"
                               "}\n"
                               "verified bool flags(bool f) throw()\n"
                               "{\n"
                               "    bool* p = new bool(f);\n"
                               "    bool g = *p;\n"
                               "    delete p;\n"
                               "    return g;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name : {"made", "forms", "renews", "churns", "quiet"}) {
            expect_checked(*lowered, name, standard, __LINE__);
        }
        // `throw()` is not C++26's, where dynamic exception specifications
        // are gone; it is `noexcept` in C++17 to C++23.
        if (standard != "c++26") {
            expect_checked(*lowered, "flags", standard, __LINE__);
        }
    }
}

// A non-throwing `new` is used under its null test, in each spelling of one,
// and the routes meet with the object deleted on one and never made on the
// other; `delete` of one never tested makes the test itself; a pointer known
// to be null is deleted by no operation; and a test of a pointer to a local
// keeps what it designates on both routes.
CPPL_TEST(a_non_throwing_new_under_its_null_test_is_checked) {
    const char* const source = "#include <new>\n"
                               "verified int guarded()\n"
                               "{\n"
                               "    int* p = new (std::nothrow) int(5);\n"
                               "    if (p == nullptr)\n"
                               "        return 0;\n"
                               "    int v = *p;\n"
                               "    delete p;\n"
                               "    return v;\n"
                               "}\n"
                               "verified void tested()\n"
                               "{\n"
                               "    int* p = new (std::nothrow) int;\n"
                               "    if (p) {\n"
                               "        *p = 1;\n"
                               "        delete p;\n"
                               "    }\n"
                               "}\n"
                               "verified void negated()\n"
                               "{\n"
                               "    int* p = new (std::nothrow) int{};\n"
                               "    if (!p)\n"
                               "        return;\n"
                               "    int v = *p;\n"
                               "    delete p;\n"
                               "}\n"
                               "verified void reversed()\n"
                               "{\n"
                               "    int* p = new (std::nothrow) int();\n"
                               "    if (nullptr != p)\n"
                               "        delete p;\n"
                               "}\n"
                               "verified void untested()\n"
                               "{\n"
                               "    int* p = new (std::nothrow) int(2);\n"
                               "    delete p;\n"
                               "}\n"
                               "verified void nothing()\n"
                               "{\n"
                               "    int* p = nullptr;\n"
                               "    delete p;\n"
                               "}\n"
                               "verified int local(int a)\n"
                               "{\n"
                               "    int x = a;\n"
                               "    int* q = &x;\n"
                               "    if (q != nullptr && a > 0)\n"
                               "        return *q;\n"
                               "    return 0;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name :
             {"guarded", "tested", "negated", "reversed", "untested", "nothing", "local"}) {
            expect_checked(*lowered, name, standard, __LINE__);
        }
    }
}

// An object `new` made that is never deleted is leaked: the certificate drops
// its chunk and release authority, or its guarded resources, explicitly on
// the edge into the exit, and so it does with the guarded resources of a
// pointer given another value. The verdict is Checked: leak freedom is no
// goal, and no rule says otherwise (MEM-018).
CPPL_TEST(a_leak_is_dropped_explicitly) {
    const char* const source = "#include <new>\n"
                               "verified int leaks(int a)\n"
                               "{\n"
                               "    int* p = new int(a);\n"
                               "    return *p;\n"
                               "}\n"
                               "verified void loses()\n"
                               "{\n"
                               "    int* p = new (std::nothrow) int;\n"
                               "}\n"
                               "verified void moves()\n"
                               "{\n"
                               "    int* p = new (std::nothrow) int;\n"
                               "    p = nullptr;\n"
                               "    p = new int(3);\n"
                               "    p = nullptr;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name : {"leaks", "loses", "moves"}) {
            expect_checked(*lowered, name, standard, __LINE__);
            const Document document = produced(program_of(*lowered, name));
            if (!document.produced) {
                continue;
            }
            const auto& certificate = document.certificate.functions.front();
            std::size_t dropped = 0;
            for (const resource::EdgeProof& edge : certificate.edges) {
                dropped += static_cast<std::size_t>(std::ranges::count_if(edge.steps, [](const auto& step) {
                    return std::holds_alternative<resource::DropChunk>(step) ||
                           std::holds_alternative<resource::DropRelease>(step) ||
                           std::holds_alternative<resource::DropGuarded>(step);
                }));
            }
            CPPL_CHECK(dropped > 0);
        }
    }
}

// The undefined twins are lowered as written, and refused by the checker:
// a read and a write after `delete`, a second `delete`, a `delete` through a
// copy after the object was deleted, the `delete` of a local's address, a
// non-throwing `new` read without its test, and a read of `new int` before
// anything wrote it.
CPPL_TEST(use_after_free_double_free_and_mismatched_release_are_refused_by_the_checker) {
    const char* const source = "#include <new>\n"
                               "verified int reads(int a)\n"
                               "{\n"
                               "    int* p = new int(a);\n"
                               "    delete p;\n"
                               "    return *p;\n"
                               "}\n"
                               "verified void writes(int a)\n"
                               "{\n"
                               "    int* p = new int(a);\n"
                               "    delete p;\n"
                               "    *p = 2;\n"
                               "}\n"
                               "verified void twice(int a)\n"
                               "{\n"
                               "    int* p = new int(a);\n"
                               "    delete p;\n"
                               "    delete p;\n"
                               "}\n"
                               "verified void aliased(int a)\n"
                               "{\n"
                               "    int* p = new int(a);\n"
                               "    int* q = p;\n"
                               "    delete p;\n"
                               "    delete q;\n"
                               "}\n"
                               "verified void local(int a)\n"
                               "{\n"
                               "    int x = a;\n"
                               "    int* p = &x;\n"
                               "    delete p;\n"
                               "}\n"
                               "verified int untested(int a)\n"
                               "{\n"
                               "    int* p = new (std::nothrow) int(1);\n"
                               "    int v = *p;\n"
                               "    delete p;\n"
                               "    return v + a;\n"
                               "}\n"
                               "verified int unset(int a)\n"
                               "{\n"
                               "    int* p = new int;\n"
                               "    int v = *p;\n"
                               "    delete p;\n"
                               "    return v + a;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        expect_refused_by_checker(*lowered, "reads", "MEM-013", standard, __LINE__);
        expect_refused_by_checker(*lowered, "writes", "MEM-013", standard, __LINE__);
        expect_refused_by_checker(*lowered, "twice", "MEM-013", standard, __LINE__);
        expect_refused_by_checker(*lowered, "aliased", "MEM-013", standard, __LINE__);
        expect_refused_by_checker(*lowered, "local", "MEM-012", standard, __LINE__);
        expect_refused_by_checker(*lowered, "untested", "MEM-013", standard, __LINE__);
        expect_refused_by_checker(*lowered, "unset", "MEM-011", standard, __LINE__);
    }
}

// A certificate made for the good program is rejected by `check` once the
// program under it deletes twice, or releases by another form.
CPPL_TEST(a_certificate_whose_program_was_changed_is_rejected) {
    const char* const source = "#include <new>\n"
                               "verified int made(int a)\n"
                               "{\n"
                               "    int* p = new int(a);\n"
                               "    int v = *p;\n"
                               "    delete p;\n"
                               "    return v;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        Document good = produced(program_of(*lowered, "made"));
        CPPL_CHECK(good.produced.has_value());
        CPPL_CHECK(good.check().assurance == resource::Assurance::Checked);
        auto& program = good.certificate.functions.front().program;
        for (const std::size_t index : all_of_kind<resource::Release>(program)) {
            auto& release = std::get<resource::Release>(program.nodes[index].operation);
            if (release.form == resource::ReleaseForm::DeleteScalar) {
                release.form = resource::ReleaseForm::DeleteArray;
            }
        }
        const resource::Verdict verdict = good.check();
        CPPL_CHECK(verdict.assurance == resource::Assurance::Rejected);
        CPPL_CHECK(verdict.refusal.find("MEM-012") != std::string::npos);
    }
}

// What MEM-056 does not admit is refused by name, where it stands: among it a
// `new` of an array type however its type is spelled, which Clang gives the
// pointer type of a scalar `new`.
CPPL_TEST(every_form_outside_dynamic_storage_is_refused_by_name) {
    struct Refused {
        std::string_view function;
        std::string_view source;
        std::string_view rule;
        std::string_view names;
    };
    const std::vector<Refused> forms{
        {"arrays", "verified void arrays()\n{\n    int* p = new int[3];\n    delete[] p;\n}\n", "MEM-056",
         "an array 'new[]'"},
        {"mismatched", "verified void mismatched()\n{\n    int* p = new int(1);\n    delete[] p;\n}\n", "MEM-056",
         "an array 'delete[]'"},
        {"aliased", "using Three = int[3];\nverified void aliased()\n{\n    int* p = new Three();\n    delete p;\n}\n",
         "MEM-056", "a 'new' of an array type named with no '['"},
        {"aliased_bare",
         "using Three = int[3];\nverified void aliased_bare()\n{\n    int* p = new Three;\n    delete p;\n}\n",
         "MEM-056", "a 'new' of an array type named with no '['"},
        {"aliased_braced",
         "using Three = int[3];\nverified void aliased_braced()\n{\n    int* p = new Three{};\n    delete p;\n}\n",
         "MEM-056", "a 'new' of an array type named with no '['"},
        {"aliased_nothrow",
         "using Three = int[3];\nverified void aliased_nothrow()\n{\n    int* p = new (std::nothrow) Three();\n"
         "    if (p != nullptr)\n        delete p;\n}\n",
         "MEM-056", "a 'new' of an array type named with no '['"},
        {"typedefed", "typedef int Two[2];\nverified void typedefed()\n{\n    int* p = new Two();\n    delete p;\n}\n",
         "MEM-056", "a 'new' of an array type named with no '['"},
        {"member_alias",
         "struct Holder {\n    using type = int[4];\n};\nverified void member_alias()\n{\n"
         "    int* p = new Holder::type();\n    delete p;\n}\n",
         "MEM-056", "a 'new' of an array type named with no '['"},
        {"templated",
         "template <class T> using Pair = T[2];\nverified void templated()\n{\n    int* p = new Pair<int>();\n"
         "    delete p;\n}\n",
         "MEM-056", "a 'new' of an array type named with no '['"},
        {"templated_bare",
         "template <class T> using Pair = T[2];\nverified void templated_bare()\n{\n    int* p = new Pair<int>;\n"
         "    delete p;\n}\n",
         "MEM-056", "a 'new' of an array type named with no '['"},
        {"library_alias",
         "#include <type_traits>\nverified void library_alias()\n{\n"
         "    int* p = new std::remove_reference_t<int (&)[5]>();\n    delete p;\n}\n",
         "MEM-056", "a 'new' of an array type named with no '['"},
        {"transformed",
         "verified void transformed()\n{\n    int* p = new __remove_reference_t(int (&)[3])();\n    delete p;\n}\n",
         "MEM-056", "a 'new' of an array type named with no '['"},
        // With no initializer Clang gives the new-expression no extent to read.
        {"transformed_bare",
         "verified void transformed_bare()\n{\n    int* p = new __remove_reference_t(int (&)[3]);\n    delete p;\n}\n",
         "MEM-047", "the tokens of this 'new' could not be read"},
        {"places", "verified void places()\n{\n    int x = 0;\n    int* p = new (&x) int(1);\n}\n", "MEM-056",
         "a placement 'new' other than 'new (std::nothrow)'"},
        {"wraps", "verified void wraps()\n{\n    int* p = new (int)(1);\n    delete p;\n}\n", "MEM-056",
         "a parenthesized type-id"},
        {"constants", "verified void constants()\n{\n    const int* p = new const int(1);\n    delete p;\n}\n",
         "MEM-056", "cv-qualified type"},
        {"aligned",
         "typedef int wide __attribute__((aligned(64)));\nverified void aligned()\n{\n    wide* p = new wide(1);\n"
         "    delete p;\n}\n",
         "MEM-056", "over-aligned type"},
        {"replaced",
         "void* operator new(std::size_t size);\nverified void replaced()\n{\n    int* p = new int(1);\n"
         "    delete p;\n}\n",
         "MEM-056", "declares an allocation or deallocation function of its own"},
        {"dereferences", "verified int dereferences()\n{\n    return *new int(1);\n}\n", "MEM-056",
         "a 'new' other than the whole initializer of a local pointer"},
        {"tests", "verified int tests()\n{\n    if (new int(1))\n        return 1;\n    return 0;\n}\n", "MEM-056",
         "a 'new' other than the whole initializer of a local pointer"},
        {"discards", "verified void discards()\n{\n    delete new int(1);\n}\n", "MEM-056",
         "a 'new' other than the whole initializer of a local pointer"},
        {"reading", "verified void reading(int a)\n{\n    int* p = new (std::nothrow) int(a);\n    delete p;\n}\n",
         "MEM-056", "the initializer of a non-throwing 'new' that reads an object"},
        {"computed", "verified void computed() noexcept(true)\n{\n    int* p = new int(1);\n    delete p;\n}\n",
         "MEM-056", "exception specification is computed"},
        {"constant", "verified void constant()\n{\n    if (nullptr == nullptr)\n        return;\n}\n", "MEM-052", ""},
        {"steps",
         "verified void steps(int n)\n{\n    int* p = new int(1);\n    for (int i = 0; i < n; delete p)\n"
         "        i = n;\n}\n",
         "MEM-052", "a CXXDeleteExpr expression is not modeled"},
        {"sometimes",
         "verified int sometimes(int a)\n{\n    int* p = new (std::nothrow) int(1);\n"
         "    if (p != nullptr && a > 0)\n        return 1;\n    delete p;\n    return 0;\n}\n",
         "MEM-056", "the objects 'new' made that exist where routes meet here differ"},
        {"branches",
         "verified int branches(int a)\n{\n    int* p = new int(1);\n    if (a > 0)\n        delete p;\n"
         "    return a;\n}\n",
         "MEM-056", "the objects 'new' made that exist where routes meet here differ"},
    };
    for (const std::string_view standard : kStandards) {
        for (const Refused& form : forms) {
            const auto lowered = lower("#include <new>\n#include <cstddef>\n" + std::string(form.source), standard);
            expect_refused_by_name(*lowered, form.function, form.rule, form.names, standard, __LINE__);
        }
    }
}
