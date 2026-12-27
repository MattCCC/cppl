// Arithmetic evidence tests (unit_arithmetic_test): a premise that states a
// comparison as a value, `int(r) == int(x > 0)`, the promoted equality a `bool`
// postcondition `result == (x > 0)` states. Arithmetic reads the comparison
// there as an unknown zero or one, so the search takes cases on it and
// restates the premise with its value, as it does a goal that computes a
// comparison as an integer; every step is put to the kernel.
// arithmetic_test.cpp states the trust invariant under test.

#include "arithmetic_test_support.hpp"
#include "boolean_cases.hpp"
#include "converted_booleans.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"
#include "refuter.hpp"
#include "selections.hpp"

#include <cstdint>
#include <utility>
#include <vector>

using namespace arithmetic_test_detail;

// FORALL-001, EQ-007. Two directions at one key establish equality
// of the observations. Neither a subset nor a different key suffices.
CPPL_TEST(pointwise_equivalence_identifies_boolean_observations) {
    const auto key = type(k::kMathInteger);
    const auto flags = k::Type::value("cppl:math:lookup", {key, type(k::kBoolean)});
    const auto left = k::Term::element(flags, var(2), var(0));
    const auto right = k::Term::element(flags, var(1), var(0));
    const auto same = quantify({key}, equal(k::kBoolean, left, right));
    const auto forward = k::Proposition::implication(k::predicate(left, true), k::predicate(right, true));
    const auto backward = k::Proposition::implication(k::predicate(right, true), k::predicate(left, true));
    const auto claim = [&](const k::Proposition& condition) {
        return quantify({flags, flags}, imply_all({quantify({key}, condition)}, same));
    };
    const k::Context context;
    const auto other = k::Term::element(flags, var(2), lit(k::kMathInteger, 0));
    const auto wrong = k::Proposition::implication(k::predicate(right, true), k::predicate(other, true));
    for (const auto& pair :
         {k::Proposition::conjunction(forward, backward), k::Proposition::conjunction(backward, forward)}) {
        const auto goal = claim(pair);
        const auto proof = proposal(context, goal);
        CPPL_CHECK(proof.has_value());
        CPPL_CHECK(accepted(context, goal, proof->proof));
        for (const auto& invalid :
             {claim(forward), claim(backward), claim(k::Proposition::conjunction(forward, wrong))}) {
            CPPL_CHECK(!accepted(context, invalid, proof->proof));
            CPPL_CHECK(not_accepted_from_automation(context, invalid));
        }
    }
}

// SPEC: EQ-007, PROOF-002. Opposite observations exclude equality
// of the two indices only when both the domain and values match.
CPPL_TEST(opposite_guarded_reads_exclude_a_shared_key) {
    constexpr auto z = k::kMathInteger;
    const auto flags = k::Type::value("cppl:math:lookup", {type(z), type(k::kBoolean)});
    const auto values = k::Type::value("cppl:math:lookup", {type(z), type(z)});
    const auto zero = lit(z, 0);
    const auto positive = [&](k::Term domain, k::Term counts, const k::Term& index, bool expected) {
        const auto active = k::Term::element(flags, std::move(domain), index);
        const auto count = k::Term::element(values, std::move(counts), index);
        return holds(k::PrimOp::Less, z, zero, select(z, active, count, zero), expected);
    };
    const auto indicator = select(z, compare(k::PrimOp::Equal, z, var(0), var(1)), lit(z, 1), zero);
    const auto claim = [&](k::Term domain, k::Term counts) {
        const auto first = positive(var(3), var(2), var(0), true);
        const auto second = positive(std::move(domain), std::move(counts), var(1), false);
        return quantify({flags, values, flags, values, type(z), type(z)},
                        imply_all({first, second}, holds(k::PrimOp::Less, z, zero, indicator, false)));
    };
    const k::Context context;
    const auto goal = claim(var(3), var(2));
    const auto proof = proposal(context, goal);
    CPPL_CHECK(proof.has_value());
    CPPL_CHECK(accepted(context, goal, proof->proof));
    for (const auto& invalid : {claim(var(5), var(2)), claim(var(3), var(4))}) {
        CPPL_CHECK(!accepted(context, invalid, proof->proof));
        CPPL_CHECK(not_accepted_from_automation(context, invalid));
    }
}

namespace {

k::Term promoted(k::Term boolean) {
    return k::Term::primitive(k::PrimOp::Convert, kI32, {std::move(boolean)});
}

// `int(r) == int(comparison)`, as a postcondition `result == (comparison)`
// states it of a call's result `r`.
k::Proposition result_is(const k::Term& result, k::Term comparison) {
    return equal(kI32, promoted(result), promoted(std::move(comparison)));
}

k::Proposition is(const k::Term& boolean, bool value) {
    return k::Proposition::equality(type(k::kBoolean), boolean, lit(k::kBoolean, value ? 1 : 0));
}

// forall x: u32. forall r: bool. premises -> conclusion, with x = #1, r = #0.
k::Proposition over_result(std::vector<k::Proposition> premises, k::Proposition conclusion) {
    return quantify({type(kU32), type(k::kBoolean)}, imply_all(std::move(premises), std::move(conclusion)));
}

const k::Term kResult = var(0);
const k::Term kX = var(1);

} // namespace

// SPEC: EQ-007, FORALL-001. A fresh key can be inserted once without
// raising any multiplicity above one. The support and counts are
// separate reads. The count outside the support is unconstrained.
CPPL_TEST(conditional_insertion_transports_the_key_and_preserves_the_other_counts) {
    constexpr auto z = k::kMathInteger;
    const auto support = k::Type::value("cppl:math:lookup", {type(z), type(k::kBoolean)});
    const auto counts = k::Type::value("cppl:math:lookup", {type(z), type(z)});
    const auto count = [&](const k::Term& index, bool bound) {
        const auto present = k::Term::element(support, var(bound ? 4 : 3), index);
        const auto value = k::Term::element(counts, var(bound ? 3 : 2), index);
        return select(z, present, value, lit(z, 0));
    };
    const auto small = k::Proposition::for_all(type(z), holds(k::PrimOp::LessEqual, z, count(var(0), true), lit(z, 1)));
    const auto fresh = equal(z, count(var(1), false), lit(z, 0));
    const k::Context context;
    for (const bool reverse : {true, false}) {
        const auto test =
            reverse ? compare(k::PrimOp::NotEqual, z, var(1), var(0)) : compare(k::PrimOp::Equal, z, var(0), var(1));
        const auto extra = select(z, test, lit(z, reverse ? 0 : 1), lit(z, reverse ? 1 : 0));
        const auto total = add(z, count(var(0), false), extra);
        const auto claim = [&](std::vector<k::Proposition> premises) {
            return quantify({support, counts, type(z), type(z)},
                            imply_all(std::move(premises), holds(k::PrimOp::LessEqual, z, total, lit(z, 1))));
        };
        const auto goal = claim({small, fresh});
        const auto proof = proposal(context, goal);
        CPPL_CHECK(proof.has_value());
        CPPL_CHECK(accepted(context, goal, proof->proof));
        for (const auto& only : {small, fresh}) {
            const auto incomplete = claim({only});
            CPPL_CHECK(!accepted(context, incomplete, proof->proof));
            CPPL_CHECK(not_accepted_from_automation(incomplete));
        }
    }
}

// SPEC: EQ-007, PROOF-002. The chosen index is allowed to equal the
// length. Only a strictly smaller index carries the promised value.
CPPL_TEST(guarded_read_needs_the_bound_and_the_same_table) {
    constexpr auto z = k::kMathInteger;
    const auto lookup = k::Type::value("cppl:math:lookup", {type(z), type(z)});
    const auto at = [&](const k::Term& table, const k::Term& index) {
        return k::Term::element(lookup, table, index);
    };
    const auto index = var(0);
    const auto chosen = var(1);
    const auto length = var(2);
    const auto read = at(var(3), index);
    const auto test = compare(k::PrimOp::Equal, z, chosen, index);
    const auto result = select(z, test, lit(z, 1), read);
    const auto present = compare(k::PrimOp::Less, z, index, length);
    const auto zero = lit(z, 0);
    const auto matches = compare(k::PrimOp::Equal, z, read, zero);
    const k::Context context;
    for (const bool optional : {false, true}) {
        const auto seen = optional ? select(k::kBoolean, present, matches, lit(k::kBoolean, 0)) : matches;
        const auto claim = [&](bool strict, const k::Term& table) {
            const auto inside = holds(strict ? k::PrimOp::Less : k::PrimOp::LessEqual, z, index, length);
            const auto bound = holds(k::PrimOp::Less, z, chosen, length);
            const auto value = equal(z, at(table, chosen), zero);
            const auto promised = k::Proposition::implication(bound, k::Proposition::conjunction(bound, value));
            const auto valid = holds(k::PrimOp::LessEqual, z, chosen, length);
            return quantify({lookup, lookup, type(z), type(z), type(z)},
                            imply_all({valid, promised, is(seen, false), inside}, equal(z, result, read)));
        };
        const auto goal = claim(true, var(3));
        const auto proof = proposal(context, goal);
        CPPL_CHECK(proof.has_value());
        CPPL_CHECK(accepted(context, goal, proof->proof));
        for (const auto& changed : {claim(false, var(3)), claim(true, var(4))}) {
            CPPL_CHECK(!accepted(context, changed, proof->proof));
            CPPL_CHECK(not_accepted_from_automation(changed));
        }
    }
}

// SPEC: EQ-007, PROOF-002. Half-open intervals include the largest
// lower endpoint and exclude the smallest upper endpoint. The same
// nested guards occur in both the comparison and its result.
CPPL_TEST(nested_interval_guards_preserve_both_endpoints) {
    constexpr auto z = k::kMathInteger;
    const auto minimum = [&](const k::Term& a, const k::Term& b) {
        return select(z, compare(k::PrimOp::Less, z, a, b), a, b);
    };
    const auto count = [&](const k::Term& lo, const k::Term& hi, bool open, bool closed) {
        const auto lower = compare(open ? k::PrimOp::Less : k::PrimOp::LessEqual, z, lo, var(0));
        const auto upper = compare(closed ? k::PrimOp::LessEqual : k::PrimOp::Less, z, var(0), hi);
        const auto inside = select(k::kBoolean, lower, upper, lit(k::kBoolean, 0));
        return select(z, inside, lit(z, 1), lit(z, 0));
    };
    const auto overlap = minimum(count(var(4), var(3), false, false), count(var(2), var(1), false, false));
    const auto lo = select(z, compare(k::PrimOp::Greater, z, var(4), var(2)), var(4), var(2));
    const auto hi = minimum(var(3), var(1));
    const auto claim = [&](bool open, bool closed_upper) {
        return closed(z, 5, {}, equal(z, overlap, count(lo, hi, open, closed_upper)));
    };
    const k::Context context;
    const auto goal = claim(false, false);
    const auto proof = proposal(context, goal);
    CPPL_CHECK(proof.has_value());
    CPPL_CHECK(accepted(context, goal, proof->proof));
    for (const auto& changed : {claim(true, false), claim(false, true)}) {
        CPPL_CHECK(!accepted(context, changed, proof->proof));
        CPPL_CHECK(not_accepted_from_automation(changed));
    }
}

// SPEC: EQ-007. The position immediately before the end of a suffix
// names the same element as the last position in the whole range.
CPPL_TEST(arithmetic_read_congruence_keeps_the_table_and_exact_position) {
    constexpr auto z = k::kMathInteger;
    const auto lookup = k::Type::value("cppl:math:lookup", {type(z), type(z)});
    const auto start = var(2);
    const auto size = var(1);
    const auto position = var(0);
    const auto one = lit(z, 1);
    const auto last = sub(z, size, one);
    const auto suffix = sub(z, size, start);
    const auto source = k::Term::element(lookup, var(3), add(z, start, position));
    const auto claim = [&](const k::Term& table, const k::Term& offset) {
        const auto target = k::Term::element(lookup, table, offset);
        const auto inside = holds(k::PrimOp::Less, z, position, suffix);
        const auto final = holds(k::PrimOp::LessEqual, z, suffix, add(z, position, one));
        return quantify({lookup, lookup, type(z), type(z), type(z)},
                        imply_all({inside, final}, equal(z, source, target)));
    };
    const k::Context context;
    const auto goal = claim(var(3), last);
    const auto proof = proposal(context, goal);
    CPPL_CHECK(proof.has_value());
    CPPL_CHECK(accepted(context, goal, proof->proof));
    for (const auto& changed : {claim(var(4), last), claim(var(3), sub(z, last, one))}) {
        CPPL_CHECK(!accepted(context, changed, proof->proof));
        CPPL_CHECK(not_accepted_from_automation(changed));
    }
}

// SPEC: ARITH-015, EQ-007. The guard can be reached through a pure
// definition and the promoted value of a verified call's return flag.
CPPL_TEST(checked_call_flag_replays_only_with_the_same_definition_and_guard) {
    const k::DefId id{1};
    const auto definition = [&](int increment) {
        const auto fits = binary(k::PrimOp::AddFits, kU32, var(0), lit(kU32, increment));
        return unary_definition(id, "overflow", kU32, k::kBoolean,
                                k::Term::primitive(k::PrimOp::Not, k::kBoolean, {fits}));
    };
    k::Context context;
    k::Context changed;
    CPPL_CHECK(context.define(definition(2)).has_value());
    CPPL_CHECK(changed.define(definition(1)).has_value());
    const auto flag = result_is(kResult, k::Term::call(id, {kX}));
    const auto goal = [&](bool overflow) {
        return over_result({flag, is(kResult, overflow)}, holds(k::PrimOp::AddFits, kU32, kX, lit(kU32, 2)));
    };
    const auto proof = proposal(context, goal(false));
    CPPL_CHECK(proof.has_value());
    CPPL_CHECK(accepted(context, goal(false), proof->proof));
    CPPL_CHECK(!accepted(changed, goal(false), proof->proof));
    CPPL_CHECK(!accepted(context, goal(true), proof->proof));
    CPPL_CHECK(!proven(context, goal(true)));
}

// SPEC: ARITH-015. A flag is a value. Even when it can be decided
// without cases, the proof must use exactly the range in scope.
CPPL_TEST(checked_product_flag_requires_the_proved_bounds) {
    const auto flag = binary(k::PrimOp::MulFits, kI8, var(1), var(0));
    const auto fits = equal(kI32, promoted(flag), lit(kI32, 1));
    const auto bounded = [&](int upper) {
        return closed(kI8, 2,
                      {holds(k::PrimOp::GreaterEqual, kI8, var(1), lit(kI8, 0)),
                       holds(k::PrimOp::LessEqual, kI8, var(1), lit(kI8, 8)),
                       holds(k::PrimOp::GreaterEqual, kI8, var(0), lit(kI8, 0)),
                       holds(k::PrimOp::LessEqual, kI8, var(0), lit(kI8, upper))},
                      fits);
    };
    const k::Context context;
    const auto evidence = proposal(context, bounded(15));
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(accepted(context, bounded(15), evidence->proof));
    CPPL_CHECK(!accepted(context, bounded(16), evidence->proof));
    CPPL_CHECK(not_accepted_from_automation(bounded(16)));
    CPPL_CHECK(not_accepted_from_automation(closed(kI8, 2, {}, fits)));
}

// SPEC: CXXTYPE-012, EQ-007. Truncated subtraction is nonnegative. In
// the branch where both subtractions are taken, either comparison can
// be false, but each implies the other under the same branch guards.
CPPL_TEST(promoted_comparisons_share_only_the_guards_in_scope) {
    const auto z = k::kMathInteger;
    const auto zero = lit(z, 0);
    const auto remainder = [&](const k::Term& n) {
        return select(z, compare(k::PrimOp::Less, z, var(2), n), zero, sub(z, var(2), n));
    };
    const auto left = compare(k::PrimOp::LessEqual, z, remainder(var(1)), var(0));
    const auto right = compare(k::PrimOp::LessEqual, z, remainder(var(0)), var(1));
    const auto nonnegative = [&](const k::Term& value) {
        return holds(k::PrimOp::LessEqual, z, zero, value);
    };
    const auto goal = result_is(left, right);
    const auto guarded = closed(z, 3, {nonnegative(var(2)), nonnegative(var(1)), nonnegative(var(0))}, goal);
    // At m = 0, n = 1, p = -1 the left side is false and the right side is true.
    const auto missing = closed(z, 3, {nonnegative(var(2)), nonnegative(var(1))}, goal);
    const k::Context context;
    const auto evidence = proposal(context, guarded);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(accepted(context, guarded, evidence->proof));
    CPPL_CHECK(!accepted(context, missing, evidence->proof));
    CPPL_CHECK(not_accepted_from_automation(missing));
}

// SPEC: ARITH-007, EQ-007. Promoted equalities over signed remainders
// still need the ordinary proof search before a conditional retry.
CPPL_TEST(promoted_remainder_comparisons_keep_their_arithmetic_search) {
    const auto z = k::kMathInteger;
    const auto even = [&](k::Term n) {
        return compare(k::PrimOp::Equal, z, binary(k::PrimOp::Remainder, z, std::move(n), lit(z, 2)), lit(z, 0));
    };
    const auto next = add(z, var(0), lit(z, 1));
    const auto same = result_is(even(add(z, next, lit(z, 1))), even(var(0)));
    CPPL_CHECK(proven(closed(z, 1, {}, same)));
    CPPL_CHECK(not_accepted_from_automation(closed(z, 1, {}, result_is(even(next), even(var(0))))));
}

CPPL_TEST(promoted_boolean_result_true_gives_its_comparison) {
    CPPL_CHECK(
        proven(over_result({result_is(kResult, compare(k::PrimOp::Greater, kU32, kX, lit(kU32, 0))), is(kResult, true)},
                           holds(k::PrimOp::Greater, kU32, kX, lit(kU32, 0)))));
}

CPPL_TEST(promoted_boolean_result_false_gives_the_comparison_failing) {
    CPPL_CHECK(proven(
        over_result({result_is(kResult, compare(k::PrimOp::Greater, kU32, kX, lit(kU32, 0))), is(kResult, false)},
                    equal(kU32, kX, lit(kU32, 0)))));
}

CPPL_TEST(promoted_boolean_result_decides_a_selection_on_its_comparison) {
    const k::Term positive = compare(k::PrimOp::Greater, kU32, kX, lit(kU32, 0));
    CPPL_CHECK(proven(over_result({result_is(kResult, positive), is(kResult, true)},
                                  equal(kU32, lit(kU32, 1), select(kU32, positive, lit(kU32, 1), lit(kU32, 0))))));
    CPPL_CHECK(proven(over_result({result_is(kResult, positive), is(kResult, false)},
                                  equal(kU32, lit(kU32, 0), select(kU32, positive, lit(kU32, 1), lit(kU32, 0))))));
}

// SPEC: ARITH-014, ARITH-010. The guard selects a wrap only at the
// matching width. A changed width or increment invalidates the evidence.
CPPL_TEST(a_negative_guard_selects_a_machine_result_at_its_own_width) {
    const auto goal = [](k::IntType width, int increment) {
        const auto guard = holds(k::PrimOp::Equal, width, var(0), lit(width, 4294967295), false);
        const auto next = add(width, var(0), lit(width, increment));
        return closed(width, 1, {}, k::Proposition::disjunction(guard, equal(width, next, lit(width, 0))));
    };
    const k::Context context;
    const auto evidence = proposal(context, goal(kU32, 1));
    CPPL_CHECK(evidence.has_value());
    if (evidence) {
        CPPL_CHECK(accepted(context, goal(kU32, 1), evidence->proof));
        CPPL_CHECK(!accepted(context, goal(kU64, 1), evidence->proof));
        CPPL_CHECK(!accepted(context, goal(kU32, 2), evidence->proof));
    }
    CPPL_CHECK(not_accepted_from_automation(goal(kU64, 1)));
    CPPL_CHECK(not_accepted_from_automation(goal(kU32, 2)));
}

CPPL_TEST(a_disjunction_can_select_on_its_right_operand_alone) {
    const auto zero = lit(kU32, 0);
    const auto one = lit(kU32, 1);
    const auto is_zero = equal(kU32, var(0), zero);
    const auto positive = compare(k::PrimOp::Greater, kU32, var(0), zero);
    const auto value = select(kU32, positive, one, zero);
    const auto goal = k::Proposition::disjunction(is_zero, equal(kU32, value, one));
    const auto selected = cppl::automation::selection_in(goal, {});
    CPPL_CHECK(selected.has_value());
    if (selected) {
        CPPL_CHECK(selected->term == value);
        CPPL_CHECK(!selected->count.has_value());
    }
    CPPL_CHECK(proven(closed(kU32, 1, {}, goal)));
    const auto wrong = k::Proposition::disjunction(is_zero, equal(kU32, value, zero));
    CPPL_CHECK(not_accepted_from_automation(closed(kU32, 1, {}, wrong)));
}

CPPL_TEST(promoted_boolean_result_of_an_equality_gives_it) {
    const k::Term zero = compare(k::PrimOp::Equal, kU32, kX, lit(kU32, 0));
    CPPL_CHECK(proven(over_result({result_is(kResult, zero), is(kResult, true)}, equal(kU32, kX, lit(kU32, 0)))));
    CPPL_CHECK(proven(over_result({result_is(kResult, zero), is(kResult, false)},
                                  holds(k::PrimOp::NotEqual, kU32, kX, lit(kU32, 0)))));
}

// A loop's exit: the condition's call is false, and the invariant bounds the
// local, which is then exactly the bound.
CPPL_TEST(promoted_boolean_result_false_at_loop_exit_gives_the_bound) {
    CPPL_CHECK(
        proven(over_result({holds(k::PrimOp::LessEqual, kU32, kX, lit(kU32, 10)),
                            result_is(kResult, compare(k::PrimOp::Less, kU32, kX, lit(kU32, 10))), is(kResult, false)},
                           equal(kU32, kX, lit(kU32, 10)))));
}

// The same exit, from a postcondition stated as an equivalence: the comparison
// it is premised on is taken cases on.
CPPL_TEST(equivalent_boolean_result_false_at_loop_exit_gives_the_bound) {
    const k::Proposition below = holds(k::PrimOp::Less, kU32, kX, lit(kU32, 10));
    const k::Proposition equivalence = k::Proposition::conjunction(
        k::Proposition::implication(is(kResult, true), below), k::Proposition::implication(below, is(kResult, true)));
    CPPL_CHECK(
        proven(over_result({holds(k::PrimOp::LessEqual, kU32, kX, lit(kU32, 10)), equivalence, is(kResult, false)},
                           equal(kU32, kX, lit(kU32, 10)))));
}

// The comparison occurs only in implication guards. Exercise the split
// directly so a fallback table search cannot mask its disappearance.
CPPL_TEST(an_implication_guard_supplies_both_cases_of_a_comparison) {
    const auto condition = compare(k::PrimOp::Less, kU32, kX, lit(kU32, 10));
    const auto goal = is(kResult, true);
    const auto yes = k::Proposition::implication(is(condition, true), goal);
    const auto no = k::Proposition::implication(is(condition, false), goal);
    cppl::automation::BooleanSearch search;
    search.premises = [&] {
        return std::vector{yes, no};
    };
    search.supposing = [&](const k::Proposition& branch, const auto&) {
        // Under the branch hypothesis (#0), the two implications are
        // #2 and #1. Apply the one that matches this branch.
        const bool positive = branch == is(condition, true);
        const auto rule = k::ProofTerm::hypothesis(k::HypothesisIndex{positive ? 2U : 1U});
        return k::ProofTerm::implication_introduction(
            branch, k::ProofTerm::implication_elimination(positive ? yes : no, rule,
                                                          k::ProofTerm::hypothesis(k::HypothesisIndex{0})));
    };
    cppl::automation::BooleanBudget budget;
    budget.tabling = true;
    budget.connecting = true;
    auto split = cppl::automation::boolean_case_split(goal, search, budget);
    CPPL_CHECK(split.has_value());
    auto body = k::ProofTerm::implication_introduction(yes, k::ProofTerm::implication_introduction(no, *split));
    auto proof =
        k::ProofTerm::forall_introduction(type(kU32), k::ProofTerm::forall_introduction(type(k::kBoolean), body));
    const k::Context context;
    CPPL_CHECK(accepted(context, over_result({yes, no}, goal), proof));
    CPPL_CHECK(!accepted(context, over_result({yes, yes}, goal), proof));
    CPPL_CHECK(not_accepted_from_automation(over_result({yes}, goal)));
}

CPPL_TEST(promoted_boolean_result_gives_no_more_than_its_comparison) {
    CPPL_CHECK(not_accepted_from_automation(
        over_result({result_is(kResult, compare(k::PrimOp::Greater, kU32, kX, lit(kU32, 0))), is(kResult, true)},
                    holds(k::PrimOp::Greater, kU32, kX, lit(kU32, 5)))));
    CPPL_CHECK(not_accepted_from_automation(
        over_result({result_is(kResult, compare(k::PrimOp::Greater, kU32, kX, lit(kU32, 5))), is(kResult, false)},
                    equal(kU32, kX, lit(kU32, 0)))));
}

// Without the result's value nothing follows about the comparison.
CPPL_TEST(promoted_boolean_result_unknown_gives_nothing) {
    CPPL_CHECK(not_accepted_from_automation(
        over_result({result_is(kResult, compare(k::PrimOp::Greater, kU32, kX, lit(kU32, 0)))},
                    holds(k::PrimOp::Greater, kU32, kX, lit(kU32, 0)))));
}

// A goal that computes a comparison as an integer, as `(x > 0) + 7u` does
// (C++ [conv.prom]): cases on the comparison, each restating the goal with its
// value.
CPPL_TEST(comparison_converted_to_an_integer_is_its_value) {
    const k::Term positive = compare(k::PrimOp::Greater, kU32, var(0), lit(kU32, 0));
    const k::Term widened = k::Term::primitive(k::PrimOp::Convert, kU32, {positive});
    CPPL_CHECK(proven(quantify({type(kU32)}, equal(kU32, add(kU32, widened, lit(kU32, 7)),
                                                   select(kU32, positive, lit(kU32, 8), lit(kU32, 7))))));
    CPPL_CHECK(proven(quantify({type(kU32)}, imply_all({holds(k::PrimOp::Greater, kU32, var(0), lit(kU32, 0))},
                                                       equal(kU32, add(kU32, widened, lit(kU32, 7)), lit(kU32, 8))))));
}

// `b ^= x` on two booleans: the exclusive or of their values at the promoted
// type, `b + x - 2 * (b & x)` with the common bit a product of remainders,
// converted back as whether it is not 0.
k::Term exclusive(const k::Term& left, const k::Term& right) {
    const auto bit = [](const k::Term& boolean) {
        return binary(k::PrimOp::Remainder, kI32, promoted(boolean), lit(kI32, 2));
    };
    return compare(k::PrimOp::NotEqual, kI32,
                   sub(kI32, add(kI32, promoted(left), promoted(right)),
                       mul(kI32, lit(kI32, 2), mul(kI32, bit(left), bit(right)))),
                   lit(kI32, 0));
}

CPPL_TEST(an_operator_on_two_booleans_is_settled_by_their_values) {
    const k::Term differ = compare(k::PrimOp::NotEqual, kI32, promoted(var(1)), promoted(var(0)));
    CPPL_CHECK(proven(quantify({type(k::kBoolean), type(k::kBoolean)}, result_is(exclusive(var(1), var(0)), differ))));
}

CPPL_TEST(an_operator_on_two_comparisons_is_settled_by_their_outcomes) {
    const k::Term below = compare(k::PrimOp::Less, kI32, var(1), var(0));
    const k::Term positive = compare(k::PrimOp::Greater, kI32, var(0), lit(kI32, 0));
    const k::Term differ = compare(k::PrimOp::NotEqual, kI32, promoted(below), promoted(positive));
    CPPL_CHECK(proven(quantify({type(kI32), type(kI32)}, result_is(exclusive(below, positive), differ))));
}

CPPL_TEST(an_operator_on_two_booleans_is_no_other_operator) {
    const k::Term either = select(k::kBoolean, var(1), lit(k::kBoolean, 1), var(0));
    CPPL_CHECK(not_accepted_from_automation(
        quantify({type(k::kBoolean), type(k::kBoolean)}, result_is(exclusive(var(1), var(0)), either))));
}

CPPL_TEST(comparison_converted_to_an_integer_is_no_other_value) {
    const k::Term positive = compare(k::PrimOp::Greater, kU32, var(0), lit(kU32, 0));
    const k::Term widened = k::Term::primitive(k::PrimOp::Convert, kU32, {positive});
    CPPL_CHECK(not_accepted_from_automation(
        quantify({type(kU32)},
                 equal(kU32, add(kU32, widened, lit(kU32, 7)), select(kU32, positive, lit(kU32, 7), lit(kU32, 8))))));
    CPPL_CHECK(not_accepted_from_automation(
        quantify({type(kU32)}, equal(kU32, add(kU32, widened, lit(kU32, 7)), lit(kU32, 8)))));
    CPPL_CHECK(not_accepted_from_automation(
        quantify({type(kU32)}, imply_all({holds(k::PrimOp::Greater, kU32, var(0), lit(kU32, 0), false)},
                                         equal(kU32, add(kU32, widened, lit(kU32, 7)), lit(kU32, 8))))));
}

namespace {

// a, b, n : i32 as #2, #1, #0, and the comparisons a < n and b < n.
const k::Term kFirst = compare(k::PrimOp::Less, kI32, var(2), var(0));
const k::Term kSecond = compare(k::PrimOp::Less, kI32, var(1), var(0));

k::Term converted_to(const k::IntType& target, k::Term value) {
    return k::Term::primitive(k::PrimOp::Convert, target, {std::move(value)});
}

// What `converted_boolean_facts` derives from `relation` (hypothesis 1) and
// `stated` (hypothesis 0) over the three binders.
std::vector<k::ArithmeticFact> derive_from(const k::Proposition& relation, const k::Proposition& stated) {
    const k::Context context;
    cppl::automation::Refuter refuter(context);
    const std::vector<k::Type> binders{type(kI32), type(kI32), type(kI32)};
    std::vector<k::ArithmeticFact> known;
    known.push_back({relation, k::Box<k::ProofTerm>{k::ProofTerm::hypothesis(k::HypothesisIndex{1})}});
    known.push_back({stated, k::Box<k::ProofTerm>{k::ProofTerm::hypothesis(k::HypothesisIndex{0})}});
    return cppl::automation::converted_boolean_facts(refuter, binders, known);
}

// Whether the kernel accepts `evidence` for `conclusion` under the two
// premises and the three binders.
bool closes(const k::Proposition& relation, const k::Proposition& stated, const k::Proposition& conclusion,
            const k::ProofTerm& evidence) {
    auto proof =
        k::ProofTerm::implication_introduction(relation, k::ProofTerm::implication_introduction(stated, evidence));
    for (int binder = 0; binder < 3; ++binder) {
        proof = k::ProofTerm::forall_introduction(type(kI32), std::move(proof));
    }
    const k::Context context;
    return accepted(context, quantify({type(kI32), type(kI32), type(kI32)}, imply_all({relation, stated}, conclusion)),
                    proof);
}

} // namespace

// SPEC: ARITH-008, EQ-007. A Boolean converted to an integer type is 0 or 1
// there, and the two differ at every width, the one-bit signed type and `@Z`
// included, so `T(a < n) == T(b < n)` gives the value of either comparison
// from the value of the other.
CPPL_TEST(equal_converted_booleans_give_each_others_value) {
    for (const k::IntType& target : {kI32, kU8, kI1, k::kMathInteger}) {
        const auto relation = equal(target, converted_to(target, kFirst), converted_to(target, kSecond));
        for (const bool value : {true, false}) {
            const auto derived = derive_from(relation, is(kFirst, value));
            CPPL_CHECK(derived.size() == 1);
            if (derived.size() != 1) {
                continue;
            }
            CPPL_CHECK(derived[0].proposition == is(kSecond, value));
            CPPL_CHECK(closes(relation, is(kFirst, value), is(kSecond, value), *derived[0].evidence));
            CPPL_CHECK(!closes(relation, is(kFirst, value), is(kSecond, !value), *derived[0].evidence));
            CPPL_CHECK(!closes(relation, is(kFirst, !value), is(kSecond, value), *derived[0].evidence));
        }
        const auto back = derive_from(relation, is(kSecond, true));
        CPPL_CHECK(back.size() == 1);
        if (back.size() == 1) {
            CPPL_CHECK(back[0].proposition == is(kFirst, true));
        }
    }
}

// `T(a < n) != T(b < n)`, stated as the kernel states a failed equality test
// and as the inequality test holding, makes the values opposite; the
// equality test stated true makes them equal.
CPPL_TEST(unequal_converted_booleans_give_opposite_values) {
    const auto first = converted_to(kI32, kFirst);
    const auto second = converted_to(kI32, kSecond);
    for (const auto& relation : {is(compare(k::PrimOp::Equal, kI32, first, second), false),
                                 is(compare(k::PrimOp::NotEqual, kI32, first, second), true)}) {
        for (const bool value : {true, false}) {
            const auto derived = derive_from(relation, is(kFirst, value));
            CPPL_CHECK(derived.size() == 1);
            if (derived.size() != 1) {
                continue;
            }
            CPPL_CHECK(derived[0].proposition == is(kSecond, !value));
            CPPL_CHECK(closes(relation, is(kFirst, value), is(kSecond, !value), *derived[0].evidence));
            CPPL_CHECK(!closes(relation, is(kFirst, value), is(kSecond, value), *derived[0].evidence));
        }
    }
    const auto same = derive_from(is(compare(k::PrimOp::Equal, kI32, first, second), true), is(kFirst, false));
    CPPL_CHECK(same.size() == 1);
    if (same.size() == 1) {
        CPPL_CHECK(same[0].proposition == is(kSecond, false));
    }
}

// Nothing follows without a value stated for one side, from a conversion of
// values that are not Booleans, or for a Boolean whose truth is not its being
// 1 (a negation states its operand's value instead).
CPPL_TEST(converted_booleans_give_nothing_else) {
    const auto relation = equal(kI32, converted_to(kI32, kFirst), converted_to(kI32, kSecond));
    CPPL_CHECK(derive_from(relation, holds(k::PrimOp::Less, kI32, var(2), var(1))).empty());
    const auto low = converted_to(kU8, var(2));
    const auto other = converted_to(kU8, var(1));
    CPPL_CHECK(
        derive_from(equal(kI32, converted_to(kI32, low), converted_to(kI32, other)), equal(kU8, low, lit(kU8, 1)))
            .empty());
    const auto negated = k::Term::primitive(k::PrimOp::Not, k::kBoolean, {kSecond});
    CPPL_CHECK(
        derive_from(equal(kI32, converted_to(kI32, kFirst), converted_to(kI32, negated)), is(kFirst, true)).empty());
    CPPL_CHECK(
        derive_from(equal(kI32, converted_to(kI32, kFirst), converted_to(kI32, kFirst)), is(kFirst, true)).empty());
}

namespace {

k::Term negation_of(const k::Term& boolean) {
    return k::Term::primitive(k::PrimOp::Not, k::kBoolean, {boolean});
}

} // namespace

// SPEC: ARITH-008, EQ-007. `T(!b)` compared with a constant, as the condition
// `static_cast<long>(!b)` compares it with 0, is the value of `b` at every
// width, the one-bit signed type and `@Z` included. Where the other value is
// stated, the two contradict each other; where the same one is, nothing is new.
CPPL_TEST(a_converted_negation_compared_with_a_constant_gives_the_value) {
    const auto unrelated = holds(k::PrimOp::Less, kI32, var(2), var(1));
    for (const k::IntType& target : {kI32, kU8, kI1, k::kMathInteger}) {
        const auto once = converted_to(target, negation_of(kSecond));
        const auto twice = converted_to(target, negation_of(negation_of(kSecond)));
        const auto zero = lit(target, 0);
        const std::vector<std::pair<k::Proposition, bool>> relations{
            {is(compare(k::PrimOp::NotEqual, target, once, zero), true), false},
            {is(compare(k::PrimOp::NotEqual, target, zero, once), true), false},
            {is(compare(k::PrimOp::NotEqual, target, twice, zero), true), true},
            {is(compare(k::PrimOp::NotEqual, target, once, zero), false), true},
            {is(compare(k::PrimOp::Equal, target, once, zero), true), true},
            {equal(target, once, zero), true}};
        for (const auto& [relation, value] : relations) {
            for (const auto& stated : {unrelated, is(kSecond, !value)}) {
                const auto derived = derive_from(relation, stated);
                CPPL_CHECK(derived.size() == 1);
                if (derived.size() != 1) {
                    continue;
                }
                CPPL_CHECK(derived[0].proposition == is(kSecond, value));
                CPPL_CHECK(closes(relation, stated, is(kSecond, value), *derived[0].evidence));
                CPPL_CHECK(!closes(relation, stated, is(kSecond, !value), *derived[0].evidence));
            }
            CPPL_CHECK(derive_from(relation, is(kSecond, value)).empty());
        }
    }
}

// Nothing follows from a comparison both values satisfy, from one with a value
// that is no constant, from a conversion without a negation, which arithmetic
// reads itself, or for the negation of an equality, whose truth is stated by the
// equality.
CPPL_TEST(a_converted_negation_gives_nothing_else) {
    const auto unrelated = holds(k::PrimOp::Less, kI32, var(2), var(1));
    const auto once = converted_to(kI32, negation_of(kSecond));
    CPPL_CHECK(derive_from(holds(k::PrimOp::Less, kI32, once, lit(kI32, 2)), unrelated).empty());
    CPPL_CHECK(derive_from(holds(k::PrimOp::NotEqual, kI32, once, var(2)), unrelated).empty());
    CPPL_CHECK(
        derive_from(holds(k::PrimOp::NotEqual, kI32, converted_to(kI32, kSecond), lit(kI32, 0)), unrelated).empty());
    const auto matches = compare(k::PrimOp::Equal, kI32, var(1), var(0));
    CPPL_CHECK(
        derive_from(holds(k::PrimOp::NotEqual, kI32, converted_to(kI32, negation_of(matches)), lit(kI32, 0)), unrelated)
            .empty());
}

// The search uses it: under the condition `T(!b) != 0`, `b ? 0 : 1` is 1 and no
// other value, and `b` cannot hold as well.
CPPL_TEST(a_converted_negation_selects_on_its_operand) {
    for (const k::IntType& target : {kI32, kU8, k::kMathInteger}) {
        const auto condition =
            holds(k::PrimOp::NotEqual, target, converted_to(target, negation_of(var(0))), lit(target, 0));
        const auto selected = [&](std::int64_t value) {
            return equal(kI32, lit(kI32, value), select(kI32, var(0), lit(kI32, 0), lit(kI32, 1)));
        };
        const auto under = [&](std::vector<k::Proposition> premises, k::Proposition conclusion) {
            return quantify({type(k::kBoolean)}, imply_all(std::move(premises), std::move(conclusion)));
        };
        CPPL_CHECK(proven(under({condition}, selected(1))));
        CPPL_CHECK(not_accepted_from_automation(under({condition}, selected(0))));
        CPPL_CHECK(proven(under({condition, is(var(0), true)}, k::Proposition::falsity())));
        CPPL_CHECK(not_accepted_from_automation(under({condition, is(var(0), false)}, k::Proposition::falsity())));
    }
}

// The search uses the derived value: a read guarded by `j < n` where
// `(i < n) == (j < n)` and `i < n` are supposed, as a premise list with a
// promoted equality states it. Without `i < n`, or with it failing, the
// bound does not follow, and the one-bit conversion of a byte, which is not
// injective, gives nothing.
CPPL_TEST(equal_converted_comparisons_bound_the_other_index) {
    const auto z = k::kMathInteger;
    const auto below = [&](const k::Term& index) {
        return compare(k::PrimOp::Less, z, index, var(0));
    };
    const auto relation = equal(kI32, converted_to(kI32, below(var(2))), converted_to(kI32, below(var(1))));
    const auto bound = holds(k::PrimOp::Less, z, var(1), var(0));
    CPPL_CHECK(proven(closed(z, 3, {is(below(var(2)), true), relation}, bound)));
    CPPL_CHECK(proven(closed(z, 3, {relation, is(below(var(2)), false)}, is(below(var(1)), false))));
    CPPL_CHECK(not_accepted_from_automation(closed(z, 3, {relation}, bound)));
    CPPL_CHECK(not_accepted_from_automation(closed(z, 3, {is(below(var(2)), false), relation}, bound)));
    const auto bit = [](const k::Term& value) {
        return converted_to(k::kBoolean, value);
    };
    CPPL_CHECK(not_accepted_from_automation(
        closed(kU8, 2, {equal(k::kBoolean, bit(var(1)), bit(var(0))), equal(kU8, var(1), lit(kU8, 1))},
               equal(kU8, var(0), lit(kU8, 1)))));
}
