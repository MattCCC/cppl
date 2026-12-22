// The admission of a modeled program that may iterate, given what the ordinary
// verification established of the definition's loops (SPEC.md MEM-060).
//
// A program with a cycle is admitted only where the evidence is that of this
// definition -- its identity, and the position of its name -- and names every
// loop statement of it, each told from every other by its position. Without
// evidence, with evidence that says why it establishes nothing, with evidence
// of another definition, or naming only some loops, it is refused by name; a
// loop written in a macro's expansion is refused, since its position names no
// one statement. A program with no cycle needs no evidence. Each case runs in
// C++17, C++20, C++23 and C++26.
//
// SPEC: MEM-060
// TRUST.md TCB-RES-009

#include "cppl/clang/runtime_domain.hpp"
#include "cppl/source/location.hpp"
#include "cppl/testing/test.hpp"
#include "resource_lowering.hpp"
#include "resource_objects_support.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

using namespace cppl;
using namespace resource_objects_test;

namespace {

constexpr std::string_view kLoops = "unsigned counted(unsigned n) {\n"
                                    "    unsigned i = 0u;\n"
                                    "    while (i < n) {\n"
                                    "        i = i + 1u;\n"
                                    "    }\n"
                                    "    return i;\n"
                                    "}\n"
                                    "unsigned two(unsigned n) {\n"
                                    "    unsigned i = 0u;\n"
                                    "    while (i < n) { i = i + 1u; }\n"
                                    "    for (unsigned j = 0u; j < n; j = j + 1u) { i = i + 1u; }\n"
                                    "    return i;\n"
                                    "}\n"
                                    "unsigned once(unsigned n) {\n"
                                    "    while (n != 0u) { break; }\n"
                                    "    return n;\n"
                                    "}\n"
                                    "#define SPIN(c) while (c != 0u) { c = c - 1u; }\n"
                                    "unsigned spun(unsigned n) {\n"
                                    "    SPIN(n)\n"
                                    "    return n;\n"
                                    "}\n";

source::SourceLocation at(std::uint32_t line, std::uint32_t column) {
    return source::SourceLocation{"main.cpp", line, column};
}

clangbridge::TerminationEvidences evidence(const Unit& unit, std::string_view name, source::SourceLocation definition,
                                           std::vector<source::SourceLocation> loops, std::string refusal = {}) {
    clangbridge::TerminationEvidences evidences;
    evidences.emplace(Unit::usr(unit.definition(name)),
                      clangbridge::TerminationEvidence{std::string(name), std::move(definition), std::move(loops),
                                                       std::move(refusal)});
    return evidences;
}

Program admit(const Unit& unit, std::string_view name, const clangbridge::TerminationEvidences* terminating) {
    const CXCursor cursor = unit.definition(name);
    return clangbridge::detail::lower_certifiable_resource_program(cursor, Unit::usr(cursor), nullptr, terminating);
}

bool refused_with(const Program& program, std::string_view part) {
    return !program && program.error().rule == "MEM-060" && program.error().message.find(part) != std::string::npos;
}

} // namespace

CPPL_TEST(a_loop_whose_termination_was_proven_is_admitted) {
    for (const std::string_view standard : kStandards) {
        const Unit unit(kLoops, standard);
        const auto proven = evidence(unit, "counted", at(1, 10), {at(3, 5)});
        CPPL_CHECK(admit(unit, "counted", &proven).has_value());
        const auto both = evidence(unit, "two", at(8, 10), {at(10, 5), at(11, 5)});
        CPPL_CHECK(admit(unit, "two", &both).has_value());
        // No iteration returns to the head: nothing to establish.
        CPPL_CHECK(admit(unit, "once", nullptr).has_value());
    }
}

CPPL_TEST(a_loop_without_evidence_of_its_own_definition_is_refused_by_name) {
    for (const std::string_view standard : kStandards) {
        const Unit unit(kLoops, standard);
        CPPL_CHECK(refused_with(admit(unit, "counted", nullptr), "no verification in this compilation"));
        const clangbridge::TerminationEvidences none;
        CPPL_CHECK(refused_with(admit(unit, "counted", &none), "no verification in this compilation"));
        // Evidence of another definition, under another identity.
        const auto other = evidence(unit, "two", at(8, 10), {at(3, 5)});
        CPPL_CHECK(refused_with(admit(unit, "counted", &other), "no verification in this compilation"));
        const auto why = evidence(unit, "counted", at(1, 10), {}, "it states a precondition");
        CPPL_CHECK(refused_with(admit(unit, "counted", &why),
                                "its verification does not prove that its loops end: it states a precondition"));
        // The same identity named at another place is another definition.
        const auto moved = evidence(unit, "counted", at(2, 10), {at(3, 5)});
        CPPL_CHECK(refused_with(admit(unit, "counted", &moved), "is not this runtime definition"));
    }
}

CPPL_TEST(every_loop_statement_needs_evidence_of_its_own) {
    for (const std::string_view standard : kStandards) {
        const Unit unit(kLoops, standard);
        const auto first = evidence(unit, "two", at(8, 10), {at(10, 5)});
        CPPL_CHECK(refused_with(admit(unit, "two", &first), "the loop at main.cpp:11:5 ends"));
        const auto second = evidence(unit, "two", at(8, 10), {at(11, 5)});
        CPPL_CHECK(refused_with(admit(unit, "two", &second), "the loop at main.cpp:10:5 ends"));
        // A position on the loop's line but not the statement's names nothing.
        const auto beside = evidence(unit, "counted", at(1, 10), {at(3, 6)});
        CPPL_CHECK(refused_with(admit(unit, "counted", &beside), "the loop at main.cpp:3:5 ends"));
    }
}

CPPL_TEST(a_loop_written_in_a_macro_expansion_is_refused) {
    for (const std::string_view standard : kStandards) {
        const Unit unit(kLoops, standard);
        const auto spun = evidence(unit, "spun", at(19, 10), {at(20, 5)});
        CPPL_CHECK(refused_with(admit(unit, "spun", &spun), "is written in a macro's expansion"));
    }
}
