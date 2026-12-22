// What the resource lowering and the compile's gate must not step over
// (SPEC.md MEM-052, MEM-055, MEM-056, MEM-057, MEM-058).
//
// `&` of an lvalue designated through a pointer or a reference, and a
// reference bound to one, owe that the pointer designates an object the
// function holds: through a live one they are covered, through a null, a
// deleted, an ended or a past-the-end pointer the checker refuses them. A unit
// with an allocation function of its own, wherever it is declared or a system
// header defines it, is refused by name, and the library's own headers, a
// class's allocation functions and a header that only declares one are not.
// A function reserved to the implementation -- with C language linkage, or in
// a reserved namespace -- is not called, and one of the same name elsewhere is.
// When a unit's document is not checked, the gate removes the function at
// fault, the one the checker names or the one bisection isolates, and its
// callers, and checks the rest again: unrelated functions stay covered. Each
// case runs in C++17, C++20, C++23 and C++26, and with libc++ as well as
// libstdc++ where the library's headers matter.
//
// SPEC: MEM-012, MEM-013, MEM-020, MEM-052, MEM-055, MEM-056, MEM-057, MEM-058

#include "cppl/analysis/analyze.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/source/profile.hpp"
#include "cppl/testing/test.hpp"
#include "resource_gate.hpp"
#include "resource_isolation.hpp"
#include "resource_program_test_support.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

using namespace cppl;
using namespace resource_program_test;

namespace {

const std::string kDigest(64, 'a');
const std::string kConfiguration = "x86_64-unknown-linux-gnu;c++;memory-safe";

// Every failure of a test, reported together where the test ends.
std::vector<std::string>& failures() {
    static std::vector<std::string> list;
    return list;
}

void fail_later(int line, std::string message) {
    failures().push_back("line " + std::to_string(line) + ": " + std::move(message));
}

void settle(int line) {
    if (failures().empty()) {
        return;
    }
    std::string all;
    for (const std::string& failure : failures()) {
        all += failure + "\n";
    }
    failures().clear();
    testing::fail(__FILE__, line, all);
}

std::string named(std::string_view name, std::string_view standard) {
    return "'" + std::string(name) + "' in " + std::string(standard);
}

// As `lower`, with further arguments to Clang: a system include directory, or
// another standard library.
std::unique_ptr<Lowered> lower_with(std::string_view source, std::string_view standard,
                                    const std::vector<std::string>& extra) {
    auto lowered = std::make_unique<Lowered>();
    lowered->text = "# 1 \"main.cpp\"\n" + std::string(source);
    lowered->stream = std::make_unique<frontend::TokenStream>(frontend::lex(lowered->text, "main.cpp"));
    diagnostics::Engine engine;
    lowered->syntax = frontend::recognize(*lowered->stream, engine);
    if (engine.has_errors()) {
        testing::fail(__FILE__, __LINE__, "the unit was not recognized: " + std::string(source));
    }
    clangbridge::ParseRequest request;
    request.path = "main.cpp";
    request.arguments = {"-std=" + std::string(standard), "-x", "c++"};
    request.arguments.insert(request.arguments.end(), extra.begin(), extra.end());
    request.profile = source::MemoryProfile::MemorySafe;
    auto analyzed = analysis::analyze(*lowered->stream, lowered->syntax, {}, request);
    if (!analyzed.has_value()) {
        testing::fail(__FILE__, __LINE__, "the unit was not analyzed: " + analyzed.error());
    }
    if (analyzed->unit.has_errors) {
        std::string reported;
        for (const auto& diagnostic : analyzed->unit.diagnostics) {
            reported += diagnostic.message + "\n";
        }
        testing::fail(__FILE__, __LINE__, "Clang rejected the unit in " + std::string(standard) + ":\n" + reported);
    }
    lowered->unit = std::move(analyzed->unit);
    return lowered;
}

// The compile's gate over the functions named, in one document, as
// profile_domain.cpp puts a unit's lowered functions to it.
std::vector<std::expected<void, std::string>> gate(const Lowered& lowered, const std::vector<std::string_view>& names) {
    std::vector<driver::detail::RuntimeFunction> functions;
    for (const std::string_view name : names) {
        const auto& function = function_named(lowered, name);
        functions.push_back(driver::detail::RuntimeFunction{
            function.resource_program ? &*function.resource_program : nullptr,
            std::string(name),
            {},
            function.usr,
            function.resource_refusal ? function.resource_refusal->message : std::string()});
    }
    return driver::detail::certify_runtime_unit(functions, kDigest, kConfiguration);
}

void expect_covered(const Lowered& lowered, std::string_view name, std::string_view standard, int line) {
    const auto judged = gate(lowered, {name});
    if (!judged.front()) {
        fail_later(line, named(name, standard) + " is not covered: " + judged.front().error());
    }
}

// Lowered, and refused by the rule `rule` of the checker in the gate.
void expect_refused_by_checker(const Lowered& lowered, std::string_view name, std::string_view rule,
                               std::string_view standard, int line) {
    const auto& function = function_named(lowered, name);
    if (!function.resource_program.has_value()) {
        fail_later(line, named(name, standard) + " was refused by the lowering, not the checker: " +
                             (function.resource_refusal ? function.resource_refusal->message : "nothing"));
        return;
    }
    const auto judged = gate(lowered, {name});
    if (judged.front()) {
        fail_later(line, named(name, standard) + " was covered");
    } else if (judged.front().error().find(rule) == std::string::npos) {
        fail_later(line, named(name, standard) + " was refused otherwise: " + judged.front().error());
    }
}

void expect_refused_by_name(const Lowered& lowered, std::string_view name, std::string_view rule, std::string_view says,
                            std::string_view standard, int line) {
    const auto& function = function_named(lowered, name);
    if (function.resource_program.has_value() || !function.resource_refusal.has_value()) {
        fail_later(line, named(name, standard) + " was not refused by the lowering");
        return;
    }
    const auto& refusal = *function.resource_refusal;
    if (refusal.rule != rule || refusal.message.find(says) == std::string::npos || refusal.location.line == 0) {
        fail_later(line, named(name, standard) + " was refused under " + refusal.rule + " as: " + refusal.message);
    }
}

std::size_t members_of(const resource::Function& program) {
    std::size_t count = 0;
    for (const auto& node : program.nodes) {
        count += std::holds_alternative<resource::Member>(node.operation) ? 1 : 0;
    }
    return count;
}

// ---------------------------------------------------------------------------
// `&` of an indirection (MEM-055, MEM-057).

const char* const kDesignated = "#include <new>\n"
                                "verified int star(int a)\n"
                                "{\n"
                                "    int x = a;\n"
                                "    int* p = &x;\n"
                                "    int* q = &*p;\n"
                                "    return *q;\n"
                                "}\n"
                                "verified int parenthesized(int a)\n"
                                "{\n"
                                "    int x = a;\n"
                                "    int* p = &x;\n"
                                "    int* q = &(*(p));\n"
                                "    return *q;\n"
                                "}\n"
                                "verified int element()\n"
                                "{\n"
                                "    int a[2] = {1, 2};\n"
                                "    int* q = &a[1];\n"
                                "    return *q;\n"
                                "}\n"
                                "verified int through_pointer()\n"
                                "{\n"
                                "    int a[3] = {1, 2, 3};\n"
                                "    int* p = a;\n"
                                "    int* q = &p[2];\n"
                                "    return *q;\n"
                                "}\n"
                                "verified int referenced(int a)\n"
                                "{\n"
                                "    int x = a;\n"
                                "    int& r = x;\n"
                                "    int* q = &r;\n"
                                "    return *q;\n"
                                "}\n"
                                "verified int bound(int a)\n"
                                "{\n"
                                "    int x = a;\n"
                                "    int* p = &x;\n"
                                "    int& r = *p;\n"
                                "    return r;\n"
                                "}\n"
                                "verified int address_then_star(int a)\n"
                                "{\n"
                                "    int x = a;\n"
                                "    return *&x;\n"
                                "}\n"
                                "verified int made(int a)\n"
                                "{\n"
                                "    int* p = new int(a);\n"
                                "    int* q = &*p;\n"
                                "    int v = *q;\n"
                                "    delete p;\n"
                                "    return v;\n"
                                "}\n"
                                "verified void deleted_through(int a)\n"
                                "{\n"
                                "    int* p = new int(a);\n"
                                "    delete &*p;\n"
                                "}\n";

const char* const kUndesignated = "#include <new>\n"
                                  "verified void null_star()\n"
                                  "{\n"
                                  "    int keep = 0;\n"
                                  "    int* q = nullptr;\n"
                                  "    int* r = &*q;\n"
                                  "}\n"
                                  "verified void deleted_star(int a)\n"
                                  "{\n"
                                  "    int keep = 0;\n"
                                  "    int* p = new int(a);\n"
                                  "    delete p;\n"
                                  "    int* q = &*p;\n"
                                  "}\n"
                                  "verified void ended_star(int a)\n"
                                  "{\n"
                                  "    int keep = 0;\n"
                                  "    int* p = &keep;\n"
                                  "    {\n"
                                  "        int x = a;\n"
                                  "        p = &x;\n"
                                  "    }\n"
                                  "    int* q = &*p;\n"
                                  "}\n"
                                  "verified void past_star()\n"
                                  "{\n"
                                  "    int a[2] = {1, 2};\n"
                                  "    int* e = a + 2;\n"
                                  "    int* q = &*e;\n"
                                  "}\n"
                                  "verified void past_element()\n"
                                  "{\n"
                                  "    int a[2] = {1, 2};\n"
                                  "    int* q = &a[2];\n"
                                  "}\n"
                                  "verified void past_subscript()\n"
                                  "{\n"
                                  "    int a[2] = {1, 2};\n"
                                  "    int* p = a;\n"
                                  "    int* q = &p[2];\n"
                                  "}\n"
                                  "verified void past_scalar(int v)\n"
                                  "{\n"
                                  "    int x = v;\n"
                                  "    int* p = &x;\n"
                                  "    int* q = &p[1];\n"
                                  "}\n"
                                  "verified void delete_null()\n"
                                  "{\n"
                                  "    int keep = 0;\n"
                                  "    int* q = nullptr;\n"
                                  "    delete &*q;\n"
                                  "}\n"
                                  "verified void referenced_deleted(int a)\n"
                                  "{\n"
                                  "    int keep = 0;\n"
                                  "    int* p = new int(a);\n"
                                  "    int& r = *p;\n"
                                  "    delete p;\n"
                                  "    int* q = &r;\n"
                                  "}\n"
                                  "verified int cast_star(int a)\n"
                                  "{\n"
                                  "    int x = a;\n"
                                  "    int* p = &x;\n"
                                  "    int* q = &*static_cast<int*>(p);\n"
                                  "    return *q;\n"
                                  "}\n"
                                  "verified void deleted_bound(int a)\n"
                                  "{\n"
                                  "    int* p = new int(a);\n"
                                  "    delete p;\n"
                                  "    int& r = *p;\n"
                                  "}\n";

} // namespace

// Through a pointer or a reference that designates a live object, `&` and a
// reference's binding are covered, each owing it by one `Member`; `&` of a
// named object owes nothing.
CPPL_TEST(the_address_of_a_designated_object_is_covered) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kDesignated, standard);
        for (const std::string_view name : {"star", "parenthesized", "element", "through_pointer", "referenced",
                                            "bound", "address_then_star", "made", "deleted_through"}) {
            expect_covered(*lowered, name, standard, __LINE__);
        }
        for (const std::string_view name : {"star", "parenthesized", "element", "referenced", "bound"}) {
            check_well_formed(program_of(*lowered, name));
            if (members_of(program_of(*lowered, name).program) != 1) {
                fail_later(__LINE__, named(name, standard) + " does not owe its object by one Member");
            }
        }
        if (members_of(program_of(*lowered, "address_then_star").program) != 0) {
            fail_later(__LINE__, "'&' of a named object owes a Member in " + std::string(standard));
        }
    }
    settle(__LINE__);
}

// Through a null, deleted, ended or past-the-end pointer the indirection has
// no result, and the checker refuses what the lowering owes of it: through
// the first three no chunk is held (MEM-013), and past the end the bound
// owed is false, so no evidence meets it (MEM-020). A cast, and a binding to
// a deleted object, are refused by name.
CPPL_TEST(the_address_of_what_a_pointer_does_not_designate_is_refused) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kUndesignated, standard);
        for (const std::string_view name :
             {"null_star", "deleted_star", "ended_star", "delete_null", "referenced_deleted"}) {
            expect_refused_by_checker(*lowered, name, "MEM-013", standard, __LINE__);
        }
        for (const std::string_view name : {"past_star", "past_element", "past_subscript", "past_scalar"}) {
            expect_refused_by_checker(*lowered, name, "the logical kernel refused resource obligation", standard,
                                      __LINE__);
        }
        expect_refused_by_name(*lowered, "cast_star", "MEM-055", "a pointer given by a", standard, __LINE__);
        expect_refused_by_name(*lowered, "deleted_bound", "MEM-055", "a reference must bind to a live scalar object",
                               standard, __LINE__);
    }
    settle(__LINE__);
}

// ---------------------------------------------------------------------------
// Allocation functions of the unit's own (MEM-056).

namespace {

const char* const kMade = "verified int made(int a)\n"
                          "{\n"
                          "    int* p = new int(a);\n"
                          "    int v = *p;\n"
                          "    delete p;\n"
                          "    return v;\n"
                          "}\n";

std::vector<std::string> system_headers() {
    return {"-isystem", CPPL_TEST_SYSTEM_HEADERS};
}

} // namespace

// The library's headers define only its non-allocating placement forms, in
// libstdc++ and libc++ alike: a `new` is covered with them or without them,
// and so it is beside a class's own allocation function, which no `new` of a
// scalar calls, and a header that only declares an overload.
CPPL_TEST(the_library_placement_forms_and_class_allocation_functions_are_not_refused) {
    for (const std::string_view standard : kStandards) {
        for (const std::string_view library : {"-stdlib=libstdc++", "-stdlib=libc++"}) {
            for (const std::string_view include : {"", "#include <new>\n", "#include <memory>\n"}) {
                const auto lowered = lower_with(std::string(include) + kMade, standard, {std::string(library)});
                expect_covered(*lowered, "made", standard, __LINE__);
            }
        }
        const auto pooled = lower(std::string("#include <cstddef>\n"
                                              "struct Pooled {\n"
                                              "    static void* operator new(std::size_t size);\n"
                                              "    static void operator delete(void* p);\n"
                                              "    int v;\n"
                                              "};\n") +
                                      kMade,
                                  standard);
        expect_covered(*pooled, "made", standard, __LINE__);
        const auto declared = lower_with(std::string("#include <overload.hpp>\n") + kMade, standard, system_headers());
        expect_covered(*declared, "made", standard, __LINE__);
    }
    settle(__LINE__);
}

// A replacement a system header defines inline, and an allocation function a
// friend declaration defines, are the unit's own: refused by name.
CPPL_TEST(an_allocation_function_a_header_or_a_friend_defines_is_refused) {
    for (const std::string_view standard : kStandards) {
        const auto replaced =
            lower_with(std::string("#include <replacement.hpp>\n") + kMade, standard, system_headers());
        expect_refused_by_name(*replaced, "made", "MEM-056",
                               "declares an allocation or deallocation function of its own", standard, __LINE__);
        const auto befriended = lower(std::string("#include <cstddef>\n"
                                                  "struct Arena {\n"
                                                  "    friend void* operator new(std::size_t size, Arena* arena)\n"
                                                  "    {\n"
                                                  "        return arena;\n"
                                                  "    }\n"
                                                  "};\n") +
                                          kMade,
                                      standard);
        expect_refused_by_name(*befriended, "made", "MEM-056",
                               "declares an allocation or deallocation function of its own", standard, __LINE__);
    }
    settle(__LINE__);
}

// ---------------------------------------------------------------------------
// Functions reserved to the implementation (MEM-052, MEM-058).

namespace {

const char* const kReserved = "extern \"C\" int abs(int v)\n"
                              "{\n"
                              "    return v;\n"
                              "}\n"
                              "extern \"C\" int own_c(int v)\n"
                              "{\n"
                              "    return v;\n"
                              "}\n"
                              "namespace std {\n"
                              "int clamp_one(int v)\n"
                              "{\n"
                              "    return v;\n"
                              "}\n"
                              "} // namespace std\n"
                              "namespace n {\n"
                              "int abs(int v)\n"
                              "{\n"
                              "    return v;\n"
                              "}\n"
                              "} // namespace n\n"
                              "int abs(int v, int w)\n"
                              "{\n"
                              "    return w;\n"
                              "}\n"
                              "verified int absolute(int a)\n"
                              "{\n"
                              "    return abs(a);\n"
                              "}\n"
                              "verified int own(int a)\n"
                              "{\n"
                              "    return own_c(a);\n"
                              "}\n"
                              "verified int standard(int a)\n"
                              "{\n"
                              "    return std::clamp_one(a);\n"
                              "}\n"
                              "verified int namespaced(int a)\n"
                              "{\n"
                              "    return n::abs(a);\n"
                              "}\n"
                              "verified int overloaded(int a)\n"
                              "{\n"
                              "    return abs(a, a);\n"
                              "}\n";

} // namespace

// A call of a function with C language linkage, or of one in namespace
// `std`, is refused by name; a function of the same name in a namespace of
// the program's or with C++ linkage is called as any other.
CPPL_TEST(a_call_of_a_function_reserved_to_the_implementation_is_refused) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kReserved, standard);
        expect_refused_by_name(*lowered, "absolute", "MEM-058", "it has C language linkage", standard, __LINE__);
        expect_refused_by_name(*lowered, "own", "MEM-058", "it has C language linkage", standard, __LINE__);
        expect_refused_by_name(*lowered, "standard", "MEM-058", "the namespace 'std'", standard, __LINE__);
        for (const std::string_view name : {"namespaced", "overloaded"}) {
            if (!function_named(*lowered, name).resource_program.has_value()) {
                fail_later(__LINE__, named(name, standard) + " was refused by the lowering");
            }
        }
    }
    settle(__LINE__);
}

// ---------------------------------------------------------------------------
// Isolation of the function at fault (MEM-058).

namespace {

const char* const kIsolated = "verified void twice(int a) noexcept\n"
                              "{\n"
                              "    int* p = new int(a);\n"
                              "    delete p;\n"
                              "    delete p;\n"
                              "}\n"
                              "verified int unrelated(int a)\n"
                              "{\n"
                              "    int x = a;\n"
                              "    return x;\n"
                              "}\n"
                              "verified void caller(int a)\n"
                              "{\n"
                              "    twice(a);\n"
                              "}\n"
                              "verified void top(int a)\n"
                              "{\n"
                              "    caller(a);\n"
                              "}\n"
                              "verified int alone(int a)\n"
                              "{\n"
                              "    return unrelated(a);\n"
                              "}\n";

} // namespace

// The function the checker refuses is not covered, with the checker's rule;
// its callers, directly or not, are not covered as calling it; every other
// function of the unit is covered in the document checked again.
CPPL_TEST(a_refused_function_uncovers_its_callers_and_nothing_else) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kIsolated, standard);
        const auto judged = gate(*lowered, {"twice", "unrelated", "caller", "top", "alone"});
        if (judged[0] || judged[0].error().find("MEM-01") == std::string::npos) {
            fail_later(__LINE__, "'twice' is not refused by the checker in " + std::string(standard) + ": " +
                                     (judged[0] ? std::string("covered") : judged[0].error()));
        }
        if (!judged[1] || !judged[4]) {
            fail_later(__LINE__, "an unrelated function is not covered in " + std::string(standard));
        }
        if (judged[2] || !judged[2].error().starts_with("it calls 'twice', which is not covered: ")) {
            fail_later(__LINE__, "'caller' is not refused as calling 'twice' in " + std::string(standard));
        }
        if (judged[3] || !judged[3].error().starts_with("it calls 'caller', which is not covered: it calls 'twice'")) {
            fail_later(__LINE__, "'top' is not refused as calling 'caller' in " + std::string(standard));
        }
    }
    settle(__LINE__);
}

// Every function follows the functions it calls, so every prefix is a
// document of its own.
CPPL_TEST(the_document_is_ordered_callees_first) {
    const std::vector<std::vector<std::size_t>> calls{{1, 3}, {2}, {}, {2}, {}};
    const std::vector<std::size_t> members{0, 1, 2, 3, 4};
    const std::vector<std::size_t> order = driver::detail::callees_first(members, calls);
    std::vector<std::size_t> position(calls.size(), calls.size());
    for (std::size_t at = 0; at < order.size(); ++at) {
        position[order[at]] = at;
    }
    CPPL_CHECK(order.size() == members.size());
    for (std::size_t function = 0; function < calls.size(); ++function) {
        for (const std::size_t callee : calls[function]) {
            CPPL_CHECK(position[callee] < position[function]);
        }
    }
}

// A function the decision names is removed with no further decision; where
// none is named, bisection of the prefixes finds the one whose addition makes
// the checker refuse, in as many decisions as the document's size has binary
// digits, and gives the reason of the decision that isolated it.
CPPL_TEST(the_function_at_fault_is_named_or_bisected) {
    std::vector<std::size_t> order(1000);
    for (std::size_t index = 0; index < order.size(); ++index) {
        order[index] = index;
    }
    std::size_t decisions = 0;
    const auto refusing = [&](std::size_t culprit) {
        return [&decisions, culprit](std::span<const std::size_t> prefix) {
            ++decisions;
            const bool holds = std::ranges::find(prefix, culprit) != prefix.end();
            return driver::detail::DocumentDecision{!holds, std::nullopt,
                                                    holds ? "refused with " + std::to_string(prefix.size()) : ""};
        };
    };
    const auto named_fault = driver::detail::function_at_fault(
        order, driver::detail::DocumentDecision{false, std::size_t{17}, "named"}, refusing(3));
    CPPL_CHECK(named_fault.function == 17 && named_fault.reason == "named" && decisions == 0);
    for (const std::size_t culprit :
         {std::size_t{0}, std::size_t{1}, std::size_t{500}, std::size_t{998}, std::size_t{999}}) {
        decisions = 0;
        const auto fault = driver::detail::function_at_fault(
            order, driver::detail::DocumentDecision{false, std::nullopt, "whole"}, refusing(culprit));
        CPPL_CHECK(fault.function == culprit);
        CPPL_CHECK(decisions <= 10);
        CPPL_CHECK(fault.reason == (culprit == 999 ? "whole" : "refused with " + std::to_string(culprit + 1)));
    }
    decisions = 0;
    const auto single =
        driver::detail::function_at_fault(std::span<const std::size_t>(order).first(1),
                                          driver::detail::DocumentDecision{false, std::nullopt, "one"}, refusing(0));
    CPPL_CHECK(single.function == 0 && single.reason == "one" && decisions == 0);
}
