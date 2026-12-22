// Scoped object lifetimes under the memory safety profile (SPEC.md MEM-056,
// MEM-066, MEM-067, MEM-068; C++ [stmt.jump], [class.dtor], [except.ctor]).
//
// An audit of the lowering of class objects against the standard, each way:
// the destructor of every automatic object runs at every exit from its scope
// -- return, break, continue, falling off the end -- in the reverse order of
// construction, and on the exceptional edge of `new` too, and the document is
// Checked; a pointer to a member of an object whose scope ended is refused by
// the checker (MEM-013). What the lowering does not model is refused by name:
// a jump out by `goto`, a `throw`, a `try` block, a temporary of class type,
// an array of class objects, placement new, a class holding a pointer member
// (MEM-068) and a member of class type with a constructor. Each case runs in
// C++17, C++20, C++23 and C++26.
//
// SPEC: MEM-013, MEM-052, MEM-056, MEM-057, MEM-066, MEM-067, MEM-068

#include "cppl/clang/resource_program.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/testing/test.hpp"
#include "resource_objects_support.hpp"

#include <cstddef>
#include <iostream>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

using namespace cppl;
using namespace resource_objects_test;

namespace {

constexpr std::string_view kClasses = "struct Counter {\n"
                                      "    Counter(int start) : value(start), steps(0) {}\n"
                                      "    ~Counter() { steps = value; }\n"
                                      "    int value;\n"
                                      "    int steps;\n"
                                      "};\n";

std::string with_classes(std::string_view body) {
    return std::string(kClasses) + std::string(body);
}

const std::vector<Special> kSpecials{{"Counter::Counter"}, {"Counter::~Counter"}};

// The pointer arguments of the calls of `symbol`, in node order.
std::vector<resource::PointerVar> passed_to(const resource::Function& program, const std::string& symbol) {
    std::vector<resource::PointerVar> passed;
    for (const auto& node : program.nodes) {
        const auto* call = std::get_if<resource::Call>(&node.operation);
        if (call != nullptr && program.callees[call->callee].symbol == symbol && !call->pointers.empty()) {
            passed.push_back(call->pointers.front());
        }
    }
    return passed;
}

const cppl::clangbridge::ResourceProgram* program_named(const Document& document, std::string_view name) {
    for (const auto& [lowered_name, lowered] : document.programs) {
        if (lowered_name == name) {
            return &lowered;
        }
    }
    return nullptr;
}

// SPEC: MEM-056, MEM-067
CPPL_TEST(every_scope_exit_destroys_its_objects_in_reverse_order) {
    const std::string source = with_classes(
        "int returned() { Counter a(1); Counter b(2); int x = a.value; return b.value; }\n"
        "void fallen() { Counter a(1); Counter b(2); a.value = b.value; }\n"
        "int broken(bool c) { int r = 0; while (c) { Counter a(1); Counter b(2); r = b.value; break; } return r; }\n"
        "int continued(bool c) { int r = 0; while (c) { Counter a(1); if (r > 0) { break; } Counter b(2); r = 1;\n"
        "    continue; } return r; }\n"
        "int nested() { Counter a(1); { Counter b(2); { Counter c(3); } } return a.value; }\n");
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        for (const std::string_view name : {"returned", "fallen", "broken", "continued", "nested"}) {
            const Document document = lower_document(unit, kSpecials, {name});
            if (!document.refused.empty()) {
                cppl::testing::fail(__FILE__, __LINE__, named(name, standard) + ": " + document.refused);
                continue;
            }
            expect_checked(decide(document.programs), name, standard, __LINE__);
        }
        // The destructors of `returned` run on b, then on a.
        const Document returned = lower_document(unit, kSpecials, {"returned"});
        const auto* lowered = program_named(returned, "returned");
        if (lowered == nullptr) {
            cppl::testing::fail(__FILE__, __LINE__, "returned was not lowered");
            continue;
        }
        const std::string constructor = Unit::usr(unit.definition("Counter::Counter"));
        const std::string destructor = Unit::usr(unit.definition("Counter::~Counter"));
        const auto made = passed_to(lowered->program, constructor);
        const auto ended = passed_to(lowered->program, destructor);
        CPPL_CHECK(made.size() == 2);
        CPPL_CHECK(ended.size() == 2);
        if (made.size() == 2 && ended.size() == 2) {
            CPPL_CHECK(ended[0] == made[1]);
            CPPL_CHECK(ended[1] == made[0]);
        }
    }
}

// SPEC: MEM-013, MEM-056
CPPL_TEST(a_pointer_into_an_object_whose_scope_ended_is_refused_by_the_checker) {
    const std::string source =
        with_classes("int dangling() { int keep = 0; int* q = &keep; { Counter c(1); q = &c.value; } return *q; }\n"
                     "int kept() { int keep = 0; int* q = &keep; { Counter c(1); q = &c.value; *q = 2; } return *q; }\n"
                     "int inside() { Counter c(1); int* q = &c.value; *q = 2; return c.value; }\n");
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        for (const std::string_view name : {"dangling", "kept"}) {
            const Document document = lower_document(unit, kSpecials, {name});
            if (!document.refused.empty()) {
                cppl::testing::fail(__FILE__, __LINE__, named(name, standard) + ": " + document.refused);
                continue;
            }
            expect_refused(decide(document.programs), name, "MEM-013", standard, __LINE__);
        }
        const Document inside = lower_document(unit, kSpecials, {"inside"});
        if (!inside.refused.empty()) {
            cppl::testing::fail(__FILE__, __LINE__, named("inside", standard) + ": " + inside.refused);
            continue;
        }
        expect_checked(decide(inside.programs), "inside", standard, __LINE__);
    }
}

// What the lowering does not model is refused by name, never accepted.
// SPEC: MEM-052, MEM-057, MEM-066, MEM-067, MEM-068
CPPL_TEST(scope_exits_and_objects_the_lowering_does_not_model_are_refused_by_name) {
    struct Refused {
        std::string_view name;
        std::string_view rule;
        std::string_view what;
    };
    const std::string source =
        with_classes("int jumped(bool c) { { Counter a(1); if (c) { goto out; } } out: return 0; }\n"
                     "int thrown(bool c) { Counter a(1); if (c) { throw 1; } return a.value; }\n"
                     "int tried() { try { Counter a(1); return a.value; } catch (...) { return 0; } }\n"
                     "int temporary() { return Counter(1).value; }\n"
                     "int arrayed() { Counter both[2] = {Counter(1), Counter(2)}; return both[0].value; }\n"
                     "struct Box { Box() : p(new int(1)) {} ~Box() { delete p; } int* p; };\n"
                     "int boxed() { Box b; return 0; }\n"
                     "struct Holder { Holder() : c(1) {} Counter c; };\n"
                     "int held() { Holder h; return 0; }\n");
    const std::vector<Refused> cases{
        {"jumped", "MEM-052", "Goto"},         {"thrown", "MEM-052", "Throw"},      {"tried", "MEM-052", "Try"},
        {"temporary", "MEM-066", "temporary"}, {"arrayed", "MEM-057", "'Counter'"}, {"boxed", "MEM-068", "'p'"},
        {"held", "MEM-06", "Counter"},
    };
    std::string failures;
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        for (const Refused& refused : cases) {
            std::vector<Special> specials = kSpecials;
            if (refused.name == "boxed") {
                specials.push_back({"Box::Box"});
            }
            const Document document = lower_document(unit, specials, {refused.name});
            if (document.refused.find(refused.rule) == std::string::npos ||
                document.refused.find(refused.what) == std::string::npos) {
                std::cerr << "     " << named(refused.name, standard) << ": '" << document.refused << "'\n";
                failures += named(refused.name, standard) + " ";
            }
        }
    }
    if (!failures.empty()) {
        cppl::testing::fail(__FILE__, __LINE__, "not refused by name as expected: " + failures);
    }
}

} // namespace
