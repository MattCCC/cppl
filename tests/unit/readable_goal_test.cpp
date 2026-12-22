// A goal written for its author says what the kernel's proposition says: the
// same operands in the same order, every negation kept, grouped as C++ groups
// them, with the names the source gives.

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/readable.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace {

namespace k = cppl::kernel;
namespace o = cppl::obligations;

constexpr k::IntType kI32{32, k::Signedness::Signed};

// SPEC: CXXTYPE-015, DEP-009. Only the identity field belongs to the
// projector. Leave short headers, unrelated records and operands alone.
CPPL_TEST(collection_display_preserves_components_and_distinguishes_identities) {
    const std::string name = "cppl:math:seq:c:@N@$math@S@$Seq>#i";
    const auto header = "value[" + std::to_string(name.size()) + ":";
    const auto seq = header + name + "]{z;u32;}";
    const auto label = o::display_collections(seq);
    CPPL_CHECK(label.starts_with("@Seq["));
    CPPL_CHECK(label.ends_with("]{z;u32;}"));
    CPPL_CHECK_EQ(o::display_collections(seq + " = " + seq), label + " = " + label);
    CPPL_CHECK(label != o::display_collections(header + name.substr(0, name.size() - 1) + "b]{z;u32;}"));
    CPPL_CHECK_EQ(o::display_collections(header + name), header + name);
    const std::string user = "value[13:cppl:math:foo]";
    CPPL_CHECK_EQ(o::display_collections(user), user);
}

k::Term var(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

k::Term lit(k::Wide value) {
    return k::Term::literal(kI32, value);
}

k::Term prim(k::PrimOp op, std::vector<k::Term> arguments) {
    return k::Term::primitive(op, kI32, std::move(arguments));
}

k::Term boolean(k::PrimOp op, std::vector<k::Term> arguments) {
    return k::Term::primitive(op, k::kBoolean, std::move(arguments));
}

k::Term truth(bool value) {
    return k::Term::literal(k::kBoolean, value ? 1 : 0);
}

k::Proposition over(k::Proposition body) {
    return k::Proposition::for_all(k::Type{kI32}, std::move(body));
}

o::ReadableGoal read(const k::Proposition& goal, const std::vector<std::string>& names = {"x", "y"},
                     const o::Observations& observations = {}) {
    const k::Context context;
    return o::readable(context, goal, names, observations);
}

// What `condition`, stated of two integers, reads as.
std::string claimed(const k::Term& condition, bool positive = true) {
    return read(over(over(k::predicate(condition, positive)))).claim;
}

} // namespace

CPPL_TEST(a_comparison_keeps_its_operands_and_its_negation) {
    const k::Term less = prim(k::PrimOp::Less, {var(1), var(0)});
    CPPL_CHECK_EQ(claimed(less), std::string("x < y"));
    CPPL_CHECK_EQ(claimed(less, false), std::string("x >= y"));
    CPPL_CHECK_EQ(claimed(boolean(k::PrimOp::Not, {less})), std::string("x >= y"));
    CPPL_CHECK_EQ(claimed(prim(k::PrimOp::LessEqual, {var(1), lit(-3)}), false), std::string("x > -3"));
    CPPL_CHECK_EQ(claimed(prim(k::PrimOp::Equal, {var(1), var(0)}), false), std::string("x != y"));
}

CPPL_TEST(arithmetic_is_grouped_as_it_is_computed) {
    const k::Term difference = prim(k::PrimOp::SubWrap, {var(1), prim(k::PrimOp::SubWrap, {var(0), lit(1)})});
    CPPL_CHECK_EQ(claimed(prim(k::PrimOp::Less, {difference, lit(0)})), std::string("x - (y - 1) < 0"));
    const k::Term left = prim(k::PrimOp::SubWrap, {prim(k::PrimOp::SubWrap, {var(1), var(0)}), lit(1)});
    CPPL_CHECK_EQ(claimed(prim(k::PrimOp::Less, {left, lit(0)})), std::string("x - y - 1 < 0"));
    const k::Term scaled = prim(k::PrimOp::MulWrap, {prim(k::PrimOp::AddWrap, {var(1), var(0)}), lit(2)});
    CPPL_CHECK_EQ(claimed(prim(k::PrimOp::Less, {scaled, lit(0)})), std::string("(x + y) * 2 < 0"));
    const k::Term rest = prim(k::PrimOp::Remainder, {prim(k::PrimOp::Quotient, {var(1), var(0)}), lit(2)});
    CPPL_CHECK_EQ(claimed(prim(k::PrimOp::Equal, {rest, lit(0)})), std::string("x / y % 2 == 0"));
    CPPL_CHECK_EQ(claimed(prim(k::PrimOp::AddFits, {var(1), var(0)})), std::string("x + y fits i32"));
    CPPL_CHECK_EQ(claimed(prim(k::PrimOp::MulFits, {var(1), var(0)}), false), std::string("x * y does not fit i32"));
}

// `c ? a : false` is `c && a`; its negation is not `!c && !a`.
CPPL_TEST(a_choice_between_conditions_reads_as_the_connective_it_is) {
    const k::Term first = prim(k::PrimOp::Less, {var(1), lit(0)});
    const k::Term second = prim(k::PrimOp::Less, {var(0), lit(0)});
    const k::Term both = boolean(k::PrimOp::Select, {first, second, truth(false)});
    CPPL_CHECK_EQ(claimed(both), std::string("x < 0 && y < 0"));
    CPPL_CHECK_EQ(claimed(both, false), std::string("!(x < 0 && y < 0)"));
    const k::Term either = boolean(k::PrimOp::Select, {first, truth(true), second});
    CPPL_CHECK_EQ(claimed(either), std::string("x < 0 || y < 0"));
    const k::Term unless = boolean(k::PrimOp::Select, {first, second, truth(true)});
    CPPL_CHECK_EQ(claimed(unless), std::string("x >= 0 || y < 0"));
    CPPL_CHECK_EQ(claimed(boolean(k::PrimOp::Select, {either, second, truth(false)})),
                  std::string("(x < 0 || y < 0) && y < 0"));
}

CPPL_TEST(each_fact_supposed_is_written_apart) {
    const k::Term low = prim(k::PrimOp::LessEqual, {lit(0), var(1)});
    const k::Term high = prim(k::PrimOp::Less, {var(1), var(0)});
    const k::Proposition claim = k::predicate(prim(k::PrimOp::Less, {lit(0), var(0)}), true);
    const auto expected = std::vector<std::string>{"0 <= x", "x < y"};
    const auto choice = read(over(over(k::Proposition::implication(
        k::predicate(boolean(k::PrimOp::Select, {low, high, truth(false)}), true), claim))));
    CPPL_CHECK(choice.assumptions == expected);
    CPPL_CHECK_EQ(choice.claim, std::string("0 < y"));
    const auto conjunction = read(over(over(k::Proposition::implication(
        k::Proposition::conjunction(k::predicate(low, true), k::predicate(high, true)), claim))));
    CPPL_CHECK(conjunction.assumptions == expected);
    // Where the choice is not a conjunction, or is denied, it stays whole.
    const auto denied = read(over(over(k::Proposition::implication(
        k::predicate(boolean(k::PrimOp::Select, {low, high, truth(false)}), false), claim))));
    CPPL_CHECK_EQ(denied.assumptions.size(), std::size_t{1});
    CPPL_CHECK_EQ(denied.assumptions.front(), std::string("!(0 <= x && x < y)"));
}

// A fact stated before a later quantifier names the variables in scope there.
CPPL_TEST(a_fact_is_read_where_it_is_stated) {
    const auto goal =
        over(k::Proposition::implication(k::predicate(prim(k::PrimOp::Less, {var(0), lit(5)}), true),
                                         over(k::predicate(prim(k::PrimOp::Less, {var(1), var(0)}), true))));
    const auto stated = read(goal, {"x", "f(x)"});
    CPPL_CHECK_EQ(stated.assumptions.front(), std::string("x < 5"));
    CPPL_CHECK_EQ(stated.claim, std::string("x < f(x)"));
    CPPL_CHECK_EQ(read(goal, {"x"}).claim, std::string("x < binder 2"));
}

CPPL_TEST(quantifiers_and_connectives_keep_their_scope) {
    const auto above =
        k::Proposition::exists(k::Type{kI32}, k::predicate(prim(k::PrimOp::Less, {var(1), var(0)}), true));
    const auto never = k::Proposition::implication(k::predicate(prim(k::PrimOp::Equal, {var(0), lit(0)}), true),
                                                   k::Proposition::falsity());
    CPPL_CHECK_EQ(read(over(k::Proposition::conjunction(above, never)), {"x"}).claim,
                  std::string("exists (i32 v1) { x < v1 } && (x == 0 ==> false)"));
    CPPL_CHECK_EQ(read(over(k::Proposition::disjunction(never, above)), {"v1"}).claim,
                  std::string("(v1 == 0 ==> false) || exists (i32 v2) { v1 < v2 }"));
}

CPPL_TEST(a_part_of_a_value_is_written_as_the_source_writes_it) {
    const k::Type sum = k::Type::value("sum", {k::Type{k::kBoolean}, k::Type{kI32}});
    o::Observations observations;
    observations["sum"] = {o::Observation{"", ".has_value()"}, o::Observation{"std::get<0>(", ")"}};
    const auto goal = k::Proposition::for_all(
        sum, k::Proposition::implication(
                 k::predicate(k::Term::project(sum, 0, var(0)), false),
                 k::predicate(prim(k::PrimOp::Less, {k::Term::project(sum, 1, var(0)), lit(3)}), true)));
    const auto stated = read(goal, {"held"}, observations);
    CPPL_CHECK_EQ(stated.assumptions.front(), std::string("!held.has_value()"));
    CPPL_CHECK_EQ(stated.claim, std::string("std::get<0>(held) < 3"));
    CPPL_CHECK_EQ(read(goal, {"held"}).claim, std::string("held.1 < 3"));
}
