// Functions the resource program may not follow as returning (SPEC.md
// MEM-052, MEM-058; C++ [dcl.attr.noreturn]).
//
// Returning from a function declared `noreturn` is undefined, and Clang
// compiles a call of one as never returning, while the resource program
// follows every function and call as returning. A definition declared so --
// by `[[noreturn]]`, by `_Noreturn`, by GNU's attribute in either spelling,
// on the definition or on an earlier declaration, written out or by a macro
// -- is refused for what it is, by the lowering and by the admission of the
// erased runtime unit alike, which says why and not only that an attribute
// stands on it. A call of one is refused where it stands: of a function, of
// one declared `noreturn` only after its definition, of a member function, of
// a constructor, and of a destructor where an object of its class is
// declared. Their twins that are not declared so are lowered, and a document
// of them is Checked. Each case runs in C++17, C++20, C++23 and C++26.
//
// SPEC: MEM-052, MEM-058, MEM-065, MEM-067

#include "cppl/clang/resource_program.hpp"
#include "cppl/testing/test.hpp"
#include "resource_lowering.hpp"
#include "resource_objects_support.hpp"

#include <clang-c/Index.h>
#include <string>
#include <string_view>

using namespace cppl;
using namespace resource_objects_test;

namespace {

constexpr std::string_view kNoReturn = "declared 'noreturn'";

constexpr std::string_view kDefinitions = "[[noreturn]] void stop(unsigned x) {}\n"
                                          "__attribute__((noreturn)) void halt(unsigned x) {}\n"
                                          "[[gnu::noreturn]] void quit(unsigned x) {}\n"
                                          "[[noreturn]] void later(unsigned x);\n"
                                          "void later(unsigned x) {}\n"
                                          "_Noreturn void never(unsigned x) {}\n"
                                          "#define DEAD [[noreturn]]\n"
                                          "DEAD void expanded(unsigned x) {}\n"
                                          "void ends(unsigned x) {}\n"
                                          "__attribute__((noreturn)) void ends(unsigned x);\n"
                                          "unsigned plain(unsigned x) { return x; }\n"
                                          "[[nodiscard]] unsigned kept(unsigned x) { return x; }\n"
                                          "unsigned calls_stop(unsigned x) { stop(x); return x; }\n"
                                          "unsigned calls_halt(unsigned x) { halt(x); return x; }\n"
                                          "unsigned calls_quit(unsigned x) { quit(x); return x; }\n"
                                          "unsigned calls_later(unsigned x) { later(x); return x; }\n"
                                          "unsigned calls_never(unsigned x) { never(x); return x; }\n"
                                          "unsigned calls_expanded(unsigned x) { expanded(x); return x; }\n"
                                          "unsigned calls_ends(unsigned x) { ends(x); return x; }\n"
                                          "unsigned calls_plain(unsigned x) { unsigned y = plain(x); return y; }\n"
                                          "unsigned calls_kept(unsigned x) { unsigned y = kept(x); return y; }\n";

constexpr std::string_view kMembers = "struct Latch {\n"
                                      "    unsigned v;\n"
                                      "    [[noreturn]] void trip();\n"
                                      "    unsigned read() const { return v; }\n"
                                      "};\n"
                                      "void Latch::trip() {}\n"
                                      "struct Fuse {\n"
                                      "    [[noreturn]] Fuse(int start);\n"
                                      "    int value;\n"
                                      "};\n"
                                      "Fuse::Fuse(int start) : value(start) {}\n"
                                      "struct Trap {\n"
                                      "    Trap(int start) : value(start) {}\n"
                                      "    ~Trap() __attribute__((noreturn));\n"
                                      "    int value;\n"
                                      "};\n"
                                      "Trap::~Trap() {}\n"
                                      "struct Kept {\n"
                                      "    Kept(int start) : value(start) {}\n"
                                      "    ~Kept() {}\n"
                                      "    int value;\n"
                                      "};\n"
                                      "unsigned trips(unsigned x) { Latch l{x}; l.trip(); return x; }\n"
                                      "unsigned reads(unsigned x) { Latch l{x}; return l.read(); }\n"
                                      "int blows(int a) { Fuse f(a); return a; }\n"
                                      "int springs(int a) { Trap t(a); return a; }\n"
                                      "int holds(int a) { Kept k(a); return k.value; }\n";

// As the admission of the erased runtime unit lowers `name`, with no summary
// and no evidence of termination.
Program admit(const Unit& unit, std::string_view name) {
    const CXCursor cursor = unit.definition(name);
    return clangbridge::detail::lower_certifiable_resource_program(cursor, Unit::usr(cursor), nullptr, nullptr);
}

void expect_lowered(const Program& lowered, std::string_view name, std::string_view standard, int line) {
    if (!lowered) {
        testing::fail(__FILE__, line,
                      named(name, standard) + " was refused under " + lowered.error().rule + " as: " +
                          lowered.error().message);
    }
}

// A document refused by name under `rule`, in words holding `what`.
void expect_refused_document(const Document& document, std::string_view name, std::string_view rule,
                             std::string_view what, std::string_view standard, int line) {
    if (document.refused.empty()) {
        testing::fail(__FILE__, line, named(name, standard) + " was not refused by name");
        return;
    }
    const std::string prefix = std::string(name) + ": " + std::string(rule) + ": ";
    if (!document.refused.starts_with(prefix) || document.refused.find(what) == std::string::npos) {
        testing::fail(__FILE__, line, named(name, standard) + " was refused otherwise: " + document.refused);
    }
}

void expect_checked_document(const Document& document, std::string_view name, std::string_view standard, int line) {
    if (!document.refused.empty()) {
        testing::fail(__FILE__, line, named(name, standard) + " was refused by name: " + document.refused);
        return;
    }
    expect_checked(decide(document.programs), name, standard, line);
}

} // namespace

// A definition declared `noreturn` in any spelling, on itself or on an
// earlier declaration, is refused for what it is by the lowering and by the
// admission of the runtime unit, under MEM-052; a declaration after the
// definition does not make the definition one. A function with an attribute
// that is not `noreturn` is lowered, and the admission refuses it for its
// attribute, which it does not certify.
CPPL_TEST(a_definition_declared_noreturn_is_refused_for_what_it_is) {
    for (const std::string_view standard : kStandards) {
        const Unit unit(kDefinitions, standard);
        for (const std::string_view name : {"stop", "halt", "quit", "later"}) {
            expect_unmodeled(lower(unit, name), name, "MEM-052", kNoReturn, standard, __LINE__);
            expect_unmodeled(admit(unit, name), name, "MEM-052", kNoReturn, standard, __LINE__);
        }
        // The keyword and the macro: read, or not read and refused for that.
        for (const std::string_view name : {"never", "expanded"}) {
            expect_unmodeled(lower(unit, name), name, "MEM-052", "'noreturn'", standard, __LINE__);
            expect_unmodeled(admit(unit, name), name, "MEM-052", "'noreturn'", standard, __LINE__);
        }
        for (const std::string_view name : {"plain", "ends"}) {
            expect_lowered(lower(unit, name), name, standard, __LINE__);
            expect_lowered(admit(unit, name), name, standard, __LINE__);
        }
        expect_lowered(lower(unit, "kept"), "kept", standard, __LINE__);
        expect_unmodeled(admit(unit, "kept"), "kept", "MEM-052", "an attribute on a prior declaration is not certified",
                         standard, __LINE__);
    }
}

// A call of a function declared `noreturn` is refused where it stands, under
// MEM-058, whichever declaration of it says so: also one that follows its
// definition, by which Clang compiles the calls after it as never returning.
// A call of a function not declared so is lowered, and its document Checked.
CPPL_TEST(a_call_of_a_function_declared_noreturn_is_refused_where_it_stands) {
    for (const std::string_view standard : kStandards) {
        const Unit unit(kDefinitions, standard);
        for (const std::string_view name : {"calls_stop", "calls_halt", "calls_quit", "calls_later", "calls_ends"}) {
            expect_unmodeled(lower(unit, name), name, "MEM-058", kNoReturn, standard, __LINE__);
            expect_unmodeled(admit(unit, name), name, "MEM-058", kNoReturn, standard, __LINE__);
        }
        for (const std::string_view name : {"calls_never", "calls_expanded"}) {
            expect_unmodeled(lower(unit, name), name, "MEM-058", "'noreturn'", standard, __LINE__);
            expect_unmodeled(admit(unit, name), name, "MEM-058", "'noreturn'", standard, __LINE__);
        }
        expect_checked_document(lower_document(unit, {{"plain"}}, {"calls_plain"}), "calls_plain", standard, __LINE__);
        expect_checked_document(lower_document(unit, {{"kept"}}, {"calls_kept"}), "calls_kept", standard, __LINE__);
    }
}

// A member function, a constructor and a destructor declared `noreturn` are
// refused as definitions, and each call of one where it stands: the member
// function's, the constructor's in a declaration, and the destructor's where
// an object of its class is declared, since no object is constructed that
// could not be destroyed. Members not declared so are called, and their
// document is Checked.
CPPL_TEST(a_member_declared_noreturn_is_neither_defined_nor_called) {
    for (const std::string_view standard : kStandards) {
        const Unit unit(kMembers, standard);
        for (const std::string_view name : {"Latch::trip", "Fuse::Fuse", "Trap::~Trap"}) {
            expect_unmodeled(lower(unit, name), name, "MEM-052", kNoReturn, standard, __LINE__);
            expect_unmodeled(admit(unit, name), name, "MEM-052", kNoReturn, standard, __LINE__);
        }
        expect_refused_document(lower_document(unit, {}, {"trips"}), "trips", "MEM-058",
                                "a call of member function 'trip' is not modeled by the resource program: it is "
                                "declared 'noreturn'",
                                standard, __LINE__);
        expect_refused_document(lower_document(unit, {}, {"blows"}), "blows", "MEM-058",
                                "a call of the constructor of class 'Fuse' is not modeled by the resource program: it "
                                "is declared 'noreturn'",
                                standard, __LINE__);
        expect_refused_document(lower_document(unit, {}, {"springs"}), "springs", "MEM-058",
                                "a call of the destructor of class 'Trap' is not modeled by the resource program: it "
                                "is declared 'noreturn'",
                                standard, __LINE__);
        expect_checked_document(lower_document(unit, {{"Latch::read"}}, {"reads"}), "reads", standard, __LINE__);
        expect_checked_document(lower_document(unit, {{"Kept::Kept"}, {"Kept::~Kept"}}, {"holds"}), "holds", standard,
                                __LINE__);
    }
}
