// The modeled program of a verified body under the memory safety profile
// (SPEC.md 32.10): what the bridge lowers a body to, operation by operation,
// with every scope's objects ended and released on every exit, the versions
// of contents joined where routes meet, `&&`, `||` and `!` as routes, and
// nothing lowered at all outside the profile. Each case runs in C++17, C++20,
// C++23 and C++26. The refusals are in resource_program_test_refusals.cpp.
//
// A program is a description, not evidence: nothing here checks one, and no
// test here may be read as a memory-safety claim (RFC 0031 MSP-055).
//
// SPEC: MEM-047, MEM-048, MEM-049, MEM-050, MEM-051
// TRUST.md TCB-MEM-006

#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/testing/test.hpp"
#include "resource_program_test_support.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

using namespace cppl;
using namespace resource_program_test;

namespace {

void expect_listing(const clangbridge::ResourceProgram& lowered, std::string_view expected, std::string_view standard,
                    int line) {
    const std::string actual = listing(lowered.program);
    if (actual != expected) {
        testing::fail(__FILE__, line,
                      "in " + std::string(standard) + " the program is\n" + actual + "and not\n" +
                          std::string(expected));
    }
    check_well_formed(lowered);
}

template <typename Op> std::vector<std::size_t> nodes_holding(const resource::Function& program) {
    std::vector<std::size_t> found;
    for (std::size_t index = 0; index < program.nodes.size(); ++index) {
        if (std::holds_alternative<Op>(program.nodes[index].operation)) {
            found.push_back(index);
        }
    }
    return found;
}

} // namespace

// Parameters are acquired and begun at entry, the local where it is declared
// after its initializer's reads; at the return the local ends first, then the
// parameters, the last declared first.
CPPL_TEST(a_straight_body_acquires_begins_reads_and_releases_in_reverse) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified int sum(int a, int b)\n"
                                   "{\n"
                                   "    int c = a + b;\n"
                                   "    return c;\n"
                                   "}\n",
                                   standard);
        expect_listing(program_of(*lowered, "sum"),
                       "0 acquire p0 r0 N1\n"
                       "1 begin p1 p0 init v1 N2\n"
                       "2 acquire p2 r1 N3\n"
                       "3 begin p3 p2 init v3 N4\n"
                       "4 acquire p4 r2 N5\n"
                       "5 read l0 p1 v1 N6\n"
                       "6 read l2 p3 v3 N7\n"
                       "7 begin p5 p4 init v5 N8\n"
                       "8 read l4 p5 v5 N9\n"
                       "9 end p5 v6 N10\n"
                       "10 release p4 N11\n"
                       "11 end p3 v7 N12\n"
                       "12 release p2 N13\n"
                       "13 end p1 v8 N14\n"
                       "14 release p0 N15\n"
                       "15 return value\n",
                       standard, __LINE__);
        const auto& program = program_of(*lowered, "sum").program;
        const std::vector<kernel::Type> results{kernel::Type{kernel::IntType{32, kernel::Signedness::Signed}}};
        CPPL_CHECK(program.contract.logical_results == results);
        CPPL_CHECK_EQ(program.pointers, std::uint32_t{6});
        CPPL_CHECK_EQ(program.regions, std::uint32_t{3});
        CPPL_CHECK_EQ(program.versions, std::uint32_t{9});
        CPPL_CHECK_EQ(program.logical.size(), std::size_t{6});
        // The returned value is the read's.
        const auto& returned = std::get<resource::Return>(program.nodes[15].operation);
        CPPL_CHECK(returned.logical_results == std::vector{kernel::Term::variable(kernel::VarIndex{4})});
    }
}

// A local with no initializer begins indeterminate, a braced empty one
// initialized; a write makes the first initialized; a void function returns
// where its body ends.
CPPL_TEST(a_default_initialized_local_begins_indeterminate_and_a_write_initializes_it) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified void set()\n"
                                   "{\n"
                                   "    int x;\n"
                                   "    int y{};\n"
                                   "    x = 3;\n"
                                   "}\n",
                                   standard);
        expect_listing(program_of(*lowered, "set"),
                       "0 acquire p0 r0 N1\n"
                       "1 begin p1 p0 indet v1 N2\n"
                       "2 acquire p2 r1 N3\n"
                       "3 begin p3 p2 init v3 N4\n"
                       "4 write p1 v4 N5\n"
                       "5 end p3 v5 N6\n"
                       "6 release p2 N7\n"
                       "7 end p1 v6 N8\n"
                       "8 release p0 N9\n"
                       "9 return\n",
                       standard, __LINE__);
        const auto& lowered_set = program_of(*lowered, "set");
        // Where `x` is written, it is live and indeterminate; after, initialized.
        CPPL_CHECK(lowered_set.live[4][0].state == resource::ObjectState::Indeterminate);
        CPPL_CHECK(lowered_set.live[5][0].state == resource::ObjectState::Initialized);
    }
}

// A local's name is in scope in its own initializer, so `int x = x;` reads
// storage whose object has not begun: the read stands before the begin, for
// a checker to refuse.
CPPL_TEST(a_local_read_in_its_own_initializer_is_read_before_it_begins) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified int itself()\n"
                                   "{\n"
                                   "    int x = x + 1;\n"
                                   "    return 0;\n"
                                   "}\n",
                                   standard);
        const auto& lowered_itself = program_of(*lowered, "itself");
        expect_listing(lowered_itself,
                       "0 acquire p0 r0 N1\n"
                       "1 read l0 p0 v0 N2\n"
                       "2 begin p1 p0 init v1 N3\n"
                       "3 end p1 v2 N4\n"
                       "4 release p0 N5\n"
                       "5 return value\n",
                       standard, __LINE__);
        CPPL_CHECK(lowered_itself.live[1][0].state == resource::ObjectState::Absent);
    }
}

// Compound assignment and increment read the object, then write it; a
// discarded expression makes its reads.
CPPL_TEST(updates_read_then_write_and_a_discarded_value_reads) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified void step(int a)\n"
                                   "{\n"
                                   "    a += 2;\n"
                                   "    ++a;\n"
                                   "    a--;\n"
                                   "    a;\n"
                                   "}\n",
                                   standard);
        expect_listing(program_of(*lowered, "step"),
                       "0 acquire p0 r0 N1\n"
                       "1 begin p1 p0 init v1 N2\n"
                       "2 read l0 p1 v1 N3\n"
                       "3 write p1 v2 N4\n"
                       "4 read l2 p1 v2 N5\n"
                       "5 write p1 v3 N6\n"
                       "6 read l4 p1 v3 N7\n"
                       "7 write p1 v4 N8\n"
                       "8 read l6 p1 v4 N9\n"
                       "9 end p1 v5 N10\n"
                       "10 release p0 N11\n"
                       "11 return\n",
                       standard, __LINE__);
    }
}

// Where the arms of an `if` meet, an object written on one arm and not the
// other, or on both, has a version of the join, which the read after it
// names: neither arm's.
CPPL_TEST(versions_written_on_different_arms_are_joined) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified int pick(int a)\n"
                                   "{\n"
                                   "    int x = 0;\n"
                                   "    if (a > 0)\n"
                                   "        x = 1;\n"
                                   "    else\n"
                                   "        x = 2;\n"
                                   "    return x;\n"
                                   "}\n",
                                   standard);
        const auto& lowered_pick = program_of(*lowered, "pick");
        expect_listing(lowered_pick,
                       "0 acquire p0 r0 N1\n"
                       "1 begin p1 p0 init v1 N2\n"
                       "2 acquire p2 r1 N3\n"
                       "3 begin p3 p2 init v3 N4\n"
                       "4 read l0 p1 v1 N5\n"
                       "5 branch T6 F7\n"
                       "6 write p3 v4 N8\n"
                       "7 write p3 v5 N8\n"
                       "8 read l2 p3 v6 N9\n"
                       "9 end p3 v7 N10\n"
                       "10 release p2 N11\n"
                       "11 end p1 v8 N12\n"
                       "12 release p0 N13\n"
                       "13 return value\n",
                       standard, __LINE__);
        CPPL_CHECK(lowered_pick.live[8][1].version == resource::Version{6});
        // The branch tests `a > 0` as `bool`.
        const auto& branch = std::get<resource::Branch>(lowered_pick.program.nodes[5].operation);
        const kernel::IntType integer{32, kernel::Signedness::Signed};
        const kernel::Term tested =
            kernel::Term::primitive(kernel::PrimOp::Greater, integer,
                                    {kernel::Term::variable(kernel::VarIndex{0}), kernel::Term::literal(integer, 0)});
        CPPL_CHECK(branch.condition == kernel::Proposition::equality(kernel::Type{kernel::kBoolean}, tested,
                                                                     kernel::Term::literal(kernel::kBoolean, 1)));
    }
}

// Where an object is initialized on one arm only, it is indeterminate where
// the arms meet; one written on neither keeps its version.
CPPL_TEST(an_object_initialized_on_one_arm_is_indeterminate_at_the_join) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified void maybe(int a)\n"
                                   "{\n"
                                   "    int x;\n"
                                   "    if (a > 0)\n"
                                   "        x = 1;\n"
                                   "    a = 0;\n"
                                   "}\n",
                                   standard);
        const auto& lowered_maybe = program_of(*lowered, "maybe");
        check_well_formed(lowered_maybe);
        const std::vector<std::size_t> writes = nodes_holding<resource::Write>(lowered_maybe.program);
        CPPL_CHECK_EQ(writes.size(), std::size_t{2});
        const std::size_t after = writes[1]; // `a = 0`, where the arms have met
        CPPL_CHECK_EQ(predecessors(lowered_maybe.program, after).size(), std::size_t{2});
        CPPL_CHECK(lowered_maybe.live[after][1].state == resource::ObjectState::Indeterminate);
        CPPL_CHECK(lowered_maybe.live[after][0].version == lowered_maybe.live[writes[0]][0].version);
    }
}

// `a && b` evaluates `b` only where `a` held, and `a || b` only where it did
// not; `!` swaps the routes. Both false routes of `&&` reach the else arm.
CPPL_TEST(logical_operators_are_routes_and_each_operand_is_read_only_where_reached) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified int both(int a, int b)\n"
                                   "{\n"
                                   "    if (a > 0 && !(b > 0))\n"
                                   "        return 1;\n"
                                   "    return 0;\n"
                                   "}\n",
                                   standard);
        const auto& lowered_both = program_of(*lowered, "both");
        check_well_formed(lowered_both);
        const std::vector<std::size_t> branches = nodes_holding<resource::Branch>(lowered_both.program);
        const std::vector<std::size_t> reads = nodes_holding<resource::Read>(lowered_both.program);
        CPPL_CHECK_EQ(branches.size(), std::size_t{2});
        CPPL_CHECK_EQ(reads.size(), std::size_t{2});
        // The read of `b` is reached only by the true edge of `a > 0`.
        const auto into_b = predecessors(lowered_both.program, reads[1]);
        CPPL_CHECK_EQ(into_b.size(), std::size_t{1});
        CPPL_CHECK(into_b[0].first == branches[0]);
        CPPL_CHECK(into_b[0].second == resource::EdgeKind::True);
        // `!(b > 0)`: the true edge of `b > 0` leads where `a > 0` failing
        // does, and its false edge to `return 1`.
        const auto& second = lowered_both.program.nodes[branches[1]];
        const auto& first = lowered_both.program.nodes[branches[0]];
        CPPL_CHECK_EQ(second.edges[0].target, first.edges[1].target);
        CPPL_CHECK(second.edges[1].target != first.edges[1].target);
    }
}

// A loop's head gives every live object a version of its own, which the
// entry and each back edge reach; `break` and `continue` end the objects of
// the scopes they leave before they jump.
CPPL_TEST(a_loop_head_joins_versions_and_jumps_end_the_scopes_they_leave) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified int count(int n)\n"
                                   "{\n"
                                   "    int total = 0;\n"
                                   "    while (n > 0) {\n"
                                   "        int t = n;\n"
                                   "        if (t > 9)\n"
                                   "            break;\n"
                                   "        n = n - 1;\n"
                                   "        if (t == 3)\n"
                                   "            continue;\n"
                                   "        total += t;\n"
                                   "    }\n"
                                   "    return total;\n"
                                   "}\n",
                                   standard);
        const auto& lowered_count = program_of(*lowered, "count");
        check_well_formed(lowered_count);
        const auto& program = lowered_count.program;
        const std::vector<std::size_t> branches = nodes_holding<resource::Branch>(program);
        CPPL_CHECK_EQ(branches.size(), std::size_t{3});
        // The head is the read of `n` before the first branch: reached from
        // the entry and from three back edges (the body's end, the continue,
        // and nothing else), and its plan gives `n` and `total` versions no
        // write establishes.
        const std::size_t head = branches[0] - 1;
        CPPL_CHECK(std::holds_alternative<resource::Read>(program.nodes[head].operation));
        const auto into_head = predecessors(program, head);
        CPPL_CHECK_EQ(into_head.size(), std::size_t{3});
        const auto& head_read = std::get<resource::Read>(program.nodes[head].operation);
        CPPL_CHECK(head_read.version == lowered_count.live[head][0].version);
        for (const std::size_t write : nodes_holding<resource::Write>(program)) {
            CPPL_CHECK(!(std::get<resource::Write>(program.nodes[write].operation).version == head_read.version));
        }
        // Every edge back to the head comes from a node where `t` is no
        // longer live: three objects at most, `n`, `total` and nothing else.
        for (const auto& [from, kind] : into_head) {
            if (from > head) {
                CPPL_CHECK(std::holds_alternative<resource::Release>(program.nodes[from].operation));
                CPPL_CHECK_EQ(lowered_count.live[from].size(), std::size_t{3});
            }
        }
        // `break` ends `t` before leaving: the false edge of `t > 9` leads to
        // ending `t`, then to the read of `total` after the loop.
        const auto& on_break = program.nodes[program.nodes[branches[1]].edges[0].target];
        CPPL_CHECK(std::holds_alternative<resource::End>(on_break.operation));
    }
}

// A `for` loop's own scope holds its init's objects, ended after the loop; a
// missing condition is a branch on `true`; `continue` runs the step.
CPPL_TEST(a_for_loop_scopes_its_init_and_a_missing_condition_is_true) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified void spin(int n)\n"
                                   "{\n"
                                   "    for (int i = 0; i < n; ++i) {\n"
                                   "        if (i == 2)\n"
                                   "            continue;\n"
                                   "    }\n"
                                   "    for (;;) {\n"
                                   "        if (n > 0)\n"
                                   "            break;\n"
                                   "        n = 1;\n"
                                   "    }\n"
                                   "}\n",
                                   standard);
        const auto& lowered_spin = program_of(*lowered, "spin");
        check_well_formed(lowered_spin);
        const auto& program = lowered_spin.program;
        const std::vector<std::size_t> branches = nodes_holding<resource::Branch>(program);
        CPPL_CHECK_EQ(branches.size(), std::size_t{4});
        const kernel::Term holds = kernel::Term::literal(kernel::kBoolean, 1);
        CPPL_CHECK(std::get<resource::Branch>(program.nodes[branches[2]].operation).condition ==
                   kernel::Proposition::equality(kernel::Type{kernel::kBoolean}, holds, holds));
        // The step `++i` is reached from the body's end and from `continue`.
        std::size_t step_writes = 0;
        for (const std::size_t write : nodes_holding<resource::Write>(program)) {
            if (lowered_spin.live[write].size() == 2 && lowered_spin.live[write][1].name == "i") {
                ++step_writes;
                CPPL_CHECK_EQ(predecessors(program, write - 1).size(), std::size_t{2});
            }
        }
        CPPL_CHECK_EQ(step_writes, std::size_t{1});
    }
}

// A `do` loop runs its body first, `continue` goes to the condition, and the
// condition's true edge returns to the body's first node.
CPPL_TEST(a_do_loop_returns_to_its_body) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified void again(int n)\n"
                                   "{\n"
                                   "    do {\n"
                                   "        n = n - 1;\n"
                                   "    } while (n > 0);\n"
                                   "}\n",
                                   standard);
        expect_listing(program_of(*lowered, "again"),
                       "0 acquire p0 r0 N1\n"
                       "1 begin p1 p0 init v1 N2\n"
                       "2 read l0 p1 v2 N3\n"
                       "3 write p1 v3 N4\n"
                       "4 read l2 p1 v3 N5\n"
                       "5 branch T2 F6\n"
                       "6 end p1 v4 N7\n"
                       "7 release p0 N8\n"
                       "8 return\n",
                       standard, __LINE__);
    }
}

// Outside the profile the bridge lowers nothing: no program and no refusal,
// for a body the lowering admits and for one it refuses alike (MSP-004).
CPPL_TEST(outside_the_profile_nothing_is_lowered) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified int admitted(int a)\n"
                                   "{\n"
                                   "    return a;\n"
                                   "}\n"
                                   "verified int refused(int a)\n"
                                   "{\n"
                                   "    static int calls = 0;\n"
                                   "    return a;\n"
                                   "}\n",
                                   standard, false);
        for (const auto& function : lowered->unit.functions) {
            CPPL_CHECK(!function.resource_program.has_value());
            CPPL_CHECK(!function.resource_refusal.has_value());
        }
        const auto profiled = lower("verified int admitted(int a)\n"
                                    "{\n"
                                    "    return a;\n"
                                    "}\n",
                                    standard);
        CPPL_CHECK(program_of(*profiled, "admitted").program.contract.symbol ==
                   function_named(*profiled, "admitted").usr);
    }
}

// Only a verified function this unit defines is lowered: an ordinary
// function beside it is not.
CPPL_TEST(only_verified_definitions_are_lowered) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("int helper(int a) { return a; }\n"
                                   "verified int used(int a)\n"
                                   "{\n"
                                   "    return a;\n"
                                   "}\n",
                                   standard);
        for (const auto& function : lowered->unit.functions) {
            if (function.name == "helper") {
                CPPL_CHECK(!function.resource_program.has_value());
                CPPL_CHECK(!function.resource_refusal.has_value());
            }
        }
        check_well_formed(program_of(*lowered, "used"));
    }
}
