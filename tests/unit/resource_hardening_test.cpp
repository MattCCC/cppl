// What the resource lowering must not step over (SPEC.md MEM-055, MEM-057).
//
// `&` of an lvalue designated through a pointer or a reference, and a
// reference bound to one, owe that the pointer designates an object the
// function holds: through a live one they are covered, through a null, a
// deleted, an ended or a past-the-end pointer the checker refuses them. Each
// case runs in C++17, C++20, C++23 and C++26.
//
// SPEC: MEM-013, MEM-020, MEM-055, MEM-057

#include "cppl/clang/resource_program.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/testing/test.hpp"
#include "resource_gate.hpp"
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
