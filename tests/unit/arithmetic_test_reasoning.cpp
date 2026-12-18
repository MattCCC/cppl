// Arithmetic evidence tests (unit_arithmetic_test): closed facts, order,
// wrap-aware steps, linear transport, connectives, quantifiers, conditional
// arithmetic and definition unfolding. arithmetic_test.cpp states the
// trust invariant under test.

#include "arithmetic_test_support.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"
#include "selections.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

using namespace arithmetic_test_detail;

// SPEC: INDUCT-001, CXXTYPE-012. Two independent predicates over
// naturals each have their own zero and closure premise.
CPPL_TEST(guarded_induction_below_conjunction_keeps_separate_hypotheses) {
    const auto z = k::kMathInteger;
    const auto lookup = k::Type::value("cppl:math:lookup", {type(z), type(k::kBoolean)});
    const auto at = [&](std::uint32_t channel, k::Term index) {
        return k::predicate(k::Term::element(lookup, var(channel), std::move(index)), true);
    };
    const auto natural = holds(k::PrimOp::LessEqual, z, lit(z, 0), var(0));
    const auto step = [&](std::uint32_t channel) {
        return closed(z, 1, {natural, at(channel, var(0))}, at(channel, add(z, var(0), lit(z, 1))));
    };
    const auto both =
        k::Proposition::conjunction(closed(z, 1, {natural}, at(2, var(0))), closed(z, 1, {natural}, at(1, var(0))));
    const auto left = at(1, lit(z, 0));
    const auto right = at(0, lit(z, 0));
    CPPL_CHECK(proven(quantify({lookup, lookup}, imply_all({left, right, step(2), step(1)}, both))));
    CPPL_CHECK(not_accepted_from_automation(quantify({lookup, lookup}, imply_all({left, right, step(2)}, both))));
    CPPL_CHECK(not_accepted_from_automation(quantify({lookup, lookup}, imply_all({left, step(2), step(1)}, both))));
}

// SPEC: INDUCT-001, INDUCT-005, PROOFSRC-004. Trying the wrong
// alternative first must leave the other side available for induction.
CPPL_TEST(induction_under_disjunction_checks_the_chosen_side) {
    const k::Context context;
    const auto z = k::kMathInteger;
    const auto lookup = k::Type::value("cppl:math:lookup", {type(z), type(k::kBoolean)});
    const auto at = [&](std::uint32_t channel, k::Term index) {
        return k::predicate(k::Term::element(lookup, var(channel), std::move(index)), true);
    };
    const auto natural = holds(k::PrimOp::LessEqual, z, lit(z, 0), var(0));
    const auto step = closed(z, 1, {natural, at(1, var(0))}, at(1, add(z, var(0), lit(z, 1))));
    const auto base = at(0, lit(z, 0));
    const auto all = closed(z, 1, {natural}, at(1, var(0)));
    const auto wrong = k::Proposition::falsity();
    for (const bool right : {false, true}) {
        const auto goal = right ? k::Proposition::disjunction(wrong, all) : k::Proposition::disjunction(all, wrong);
        const auto claim = quantify({lookup}, imply_all({base, step}, goal));
        const auto evidence = proposal(context, claim);
        CPPL_CHECK(evidence.has_value());
        CPPL_CHECK(evidence->strategy == "automatic-induction");
        CPPL_CHECK(accepted(context, claim, evidence->proof));
        for (const auto& only : {base, step}) {
            const auto incomplete = quantify({lookup}, imply_all({only}, goal));
            CPPL_CHECK(!accepted(context, incomplete, evidence->proof));
            CPPL_CHECK(not_accepted_from_automation(context, incomplete));
        }
    }
}

// SPEC: CXXTYPE-011, INDUCT-001, ARITH-007
CPPL_TEST(exact_products_are_ordered_by_the_sign_of_the_multiplier) {
    const auto z = k::kMathInteger;
    const auto x = var(0);
    const auto y = var(1);
    const auto n = var(2);
    const auto zero = lit(z, 0);
    const auto ordered = holds(k::PrimOp::Less, z, x, y);
    const auto positive = holds(k::PrimOp::Less, z, zero, n);
    const auto conclusion = holds(k::PrimOp::Less, z, mul(z, x, n), mul(z, y, n));
    CPPL_CHECK(proven(closed(z, 3, {ordered, positive}, conclusion)));
    CPPL_CHECK(not_accepted_from_automation(closed(z, 3, {ordered}, conclusion)));
    CPPL_CHECK(proven(closed(z, 1, {}, holds(k::PrimOp::LessEqual, z, zero, mul(z, x, x)))));
    CPPL_CHECK(not_accepted_from_automation(closed(z, 1, {}, holds(k::PrimOp::Less, z, zero, mul(z, x, x)))));
}

// SPEC: ARITH-003, EQ-002. Scale both sides in the original ring.
CPPL_TEST(odd_multiplication_cancels_only_at_the_proved_width_and_coefficient) {
    const k::Context context;
    for (std::uint16_t width = 3; width <= 64; ++width) {
        const k::IntType integer{width, k::Signedness::Unsigned};
        const auto coefficient = k::wrap_into(integer, 0x9E3779B97F4A7C15ULL);
        const auto claim = [&](k::Wide factor) {
            const auto c = k::Term::literal(integer, factor);
            return closed(integer, 2, {equal(integer, mul(integer, c, var(0)), mul(integer, var(1), c))},
                          equal(integer, var(0), var(1)));
        };
        const auto odd = claim(coefficient);
        const auto evidence = proposal(context, odd);
        CPPL_CHECK(evidence.has_value());
        CPPL_CHECK(accepted(context, odd, evidence->proof));
        CPPL_CHECK(!accepted(context, claim(coefficient - 1), evidence->proof));
    }
    const auto even = lit(kU32, 1000002);
    const auto collide = equal(kU32, mul(kU32, even, var(1)), mul(kU32, even, var(0)));
    CPPL_CHECK(not_accepted_from_automation(closed(kU32, 2, {collide}, equal(kU32, var(1), var(0)))));
}

// SPEC: EQ-009, ARITH-003. The reduced equation alone permits
// collisions. Including one more value in the range gives a false goal.
CPPL_TEST(even_multiplication_preserves_order_information_only_with_range_evidence) {
    const k::Context context;
    for (unsigned lost = 1; lost <= 3; ++lost) {
        const auto factor = lit(kU32, 1000003U << lost);
        const auto end = 1U << (32 - lost);
        const auto same = equal(kU32, mul(kU32, var(0), factor), mul(kU32, var(1), factor));
        const auto claim = [&](unsigned upper) {
            return closed(kU32, 3,
                          {same, holds(k::PrimOp::Less, kU32, var(0), lit(kU32, upper)),
                           holds(k::PrimOp::Less, kU32, var(1), lit(kU32, end)),
                           holds(k::PrimOp::Less, kU32, var(1), var(2))},
                          holds(k::PrimOp::LessEqual, kU32, add(kU32, var(0), lit(kU32, 1)), var(2)));
        };
        auto evidence = proposal(context, claim(end));
        CPPL_CHECK(evidence.has_value());
        CPPL_CHECK(accepted(context, claim(end), evidence->proof));
        CPPL_CHECK(!accepted(context, claim(end + 1), evidence->proof));
        CPPL_CHECK(not_accepted_from_automation(claim(end + 1)));
    }
}

// SPEC: ARITH-007, DEFINEDBEHAVIOR-002
CPPL_TEST(a_nonzero_quotient_requires_an_entire_divisor) {
    const k::Context context;
    for (const auto integer : {kU8, kI8, kU64, kI64, k::kMathInteger}) {
        const auto x = var(0);
        const auto d = var(1);
        const auto zero = lit(integer, 0);
        const auto q = binary(k::PrimOp::Quotient, integer, x, d);
        const auto r = binary(k::PrimOp::Remainder, integer, x, d);
        const auto positive = holds(k::PrimOp::Less, integer, zero, d);
        const auto full = holds(k::PrimOp::LessEqual, integer, d, x);
        const auto nonzero = holds(k::PrimOp::Equal, integer, q, zero, false);
        const auto claim = closed(integer, 2, {positive, full}, nonzero);
        const auto evidence = proposal(context, claim);
        CPPL_CHECK(evidence.has_value());
        CPPL_CHECK(accepted(context, claim, evidence->proof));
        const auto shortfall = holds(k::PrimOp::Less, integer, x, d);
        const auto wrong = closed(integer, 2, {positive, shortfall}, nonzero);
        CPPL_CHECK(!accepted(context, wrong, evidence->proof));
        CPPL_CHECK(not_accepted_from_automation(wrong));
        CPPL_CHECK(not_accepted_from_automation(closed(integer, 2, {full}, nonzero)));
        const auto same = equal(integer, r, x);
        CPPL_CHECK(proven(closed(integer, 2, {positive, equal(integer, q, zero)}, same)));
        CPPL_CHECK(not_accepted_from_automation(closed(integer, 2, {positive}, same)));
    }
}

CPPL_TEST(symbolic_divisor_is_specialized_only_under_checked_bounds) {
    for (const auto integer : {kU32, kI32, k::kMathInteger}) {
        const auto x = var(0);
        const auto d = var(1);
        const auto q = binary(k::PrimOp::Quotient, integer, x, d);
        const auto r = binary(k::PrimOp::Remainder, integer, x, d);
        const auto lower = holds(k::PrimOp::LessEqual, integer, lit(integer, 2), d);
        const auto upper = holds(k::PrimOp::LessEqual, integer, d, lit(integer, 5));
        const auto identity = equal(integer, add(integer, mul(integer, q, d), r), x);
        CPPL_CHECK(proven(closed(integer, 2, {lower, upper}, identity)));
        const auto wrong = equal(integer, mul(integer, q, d), x);
        CPPL_CHECK(not_accepted_from_automation(closed(integer, 2, {lower, upper}, wrong)));
    }
}

// SPEC: FLOAT-003, STDMODEL-003. A tag selects a floating comparison.
// The two zero encodings compare equal but remain distinct data.
CPPL_TEST(tagged_floating_comparison_uses_the_exact_payload) {
    const auto format = k::FloatFormat::Binary64;
    const k::Type floating{k::FloatType{format}};
    const auto boolean = type(k::kBoolean);
    const auto slot = k::Type::value("slot", {boolean, floating});
    const auto tag = k::Term::project(slot, 0, var(1));
    const auto payload = k::Term::project(slot, 1, var(1));
    const auto positive = k::Term::float_literal(format, 0);
    const auto negative = k::Term::float_literal(format, 0x8000000000000000ULL);
    const auto same = k::Term::float_primitive(k::FloatOp::FEq, floating, {payload, positive});
    const auto answer = select(k::kBoolean, tag, same, lit(k::kBoolean, 0));
    const auto claim = [&](const k::Proposition& conclusion) {
        return quantify({slot, boolean},
                        imply_all({k::predicate(tag, true), k::Proposition::equality(floating, payload, negative),
                                   k::Proposition::equality(boolean, var(0), answer)},
                                  conclusion));
    };
    CPPL_CHECK(proven(claim(k::predicate(var(0), true))));
    CPPL_CHECK(not_accepted_from_automation(claim(k::predicate(var(0), false))));
    CPPL_CHECK(not_accepted_from_automation(claim(k::Proposition::equality(floating, payload, positive))));
}

// SPEC: FLOAT-002, FLOAT-003. Adjacent integer inputs can round to
// the same binary32 value. The next one must not inherit that bound.
CPPL_TEST(rounded_integer_upper_bound_has_the_rounded_endpoint) {
    const auto format = k::FloatFormat::Binary32;
    const k::Type floating{k::FloatType{format}};
    const auto rounded = k::Term::float_primitive(k::FloatOp::FOfInt, floating, {var(0)});
    const auto endpoint = k::Term::float_literal(format, 0x4b800000U);
    const auto at_most = k::Proposition::equality(
        type(k::kBoolean), k::Term::float_primitive(k::FloatOp::FLe, floating, {rounded, endpoint}),
        lit(k::kBoolean, 1));
    const auto up_to = [&](int bound) {
        return closed(kI32, 1, {holds(k::PrimOp::LessEqual, kI32, var(0), lit(kI32, bound))}, at_most);
    };
    CPPL_CHECK(proven(up_to(16777217)));
    CPPL_CHECK(not_accepted_from_automation(up_to(16777218)));
}

// -----------------------------------------------------------------------------
// Closed arithmetic facts and machine-range reasoning.
// -----------------------------------------------------------------------------

CPPL_TEST(reflexive_integer_equality_is_proven) {
    const auto x = var(0);
    CPPL_CHECK(proven(closed(kU32, 1, {}, equal(kU32, x, x))));
}

CPPL_TEST(mutually_expanding_equalities_do_not_exhaust_memory) {
    const auto x = var(0);
    const auto y = var(1);
    const auto xy = equal(kU32, x, add(kU32, y, y));
    const auto yx = equal(kU32, y, add(kU32, x, x));
    // Both premises hold at x = y = 0.
    CPPL_CHECK(not_accepted_from_automation(closed(kU32, 2, {xy, yx}, equal(kU32, x, lit(kU32, 1)))));
    const auto three = equal(kU32, y, lit(kU32, 3));
    CPPL_CHECK(proven(closed(kU32, 2, {xy, three}, equal(kU32, x, lit(kU32, 6)))));
}

// SPEC: EQ-002, EQ-007, PROOF-002. All eight orientations of a
// three-step computation state the same equalities, including at wrap.
CPPL_TEST(each_equation_can_introduce_a_value_on_either_side) {
    const auto step = [](const k::Term& x) {
        return add(kU32, binary(k::PrimOp::MulWrap, kU32, x, var(3)), lit(kU32, 1));
    };
    const auto residue = [](const k::Term& x) {
        return binary(k::PrimOp::Remainder, kU32, x, lit(kU32, 71));
    };
    const auto computed = step(step(step(var(4))));
    for (unsigned order = 0; order != 8; ++order) {
        std::vector<k::Proposition> premises;
        for (std::uint32_t i = 0; i != 3; ++i) {
            const auto expr = step(var(i == 0 ? 4 : 3 - i));
            const auto value = var(2 - i);
            premises.push_back((order & (1u << i)) ? equal(kU32, expr, value) : equal(kU32, value, expr));
        }
        CPPL_CHECK(proven(closed(kU32, 5, premises, equal(kU32, residue(var(0)), residue(computed)))));
        const auto other = residue(add(kU32, computed, lit(kU32, 1)));
        CPPL_CHECK(not_accepted_from_automation(closed(kU32, 5, premises, equal(kU32, residue(var(0)), other))));
    }
}

// SPEC: EQ-007. The leaf is opaque to arithmetic. The middle equation
// mentions neither side of the goal until the outer steps expose it.
CPPL_TEST(projected_values_close_by_reflexivity_after_reversing_the_chain) {
    const auto leaf = k::Type::value("Leaf", {type(kU32)});
    const auto inner = k::Type::value("Inner", {leaf, leaf});
    const auto middle = k::Type::value("Middle", {inner});
    const auto outer = k::Type::value("Outer", {middle});
    const auto a = k::Term::project(outer, 0, var(3));
    const auto b = k::Term::project(middle, 0, a);
    const std::array links{k::Proposition::equality(inner, k::Term::project(middle, 0, var(2)), var(1)),
                           k::Proposition::equality(middle, var(2), a),
                           k::Proposition::equality(leaf, k::Term::project(inner, 0, var(1)), var(0))};
    std::array order{0u, 1u, 2u};
    do {
        const auto through = [&](std::uint32_t slot) {
            const auto goal = k::Proposition::equality(leaf, var(0), k::Term::project(inner, slot, b));
            return quantify({outer, middle, inner, leaf},
                            imply_all({links[order[0]], links[order[1]], links[order[2]]}, goal));
        };
        CPPL_CHECK(proven(through(0)));
        CPPL_CHECK(not_accepted_from_automation(through(1)));
    } while (std::ranges::next_permutation(order).found);
}

CPPL_TEST(distinct_constants_are_not_proven_equal) {
    CPPL_CHECK(not_accepted_from_automation(equal(kU32, lit(kU32, 1), lit(kU32, 2))));
}

CPPL_TEST(unsigned_variable_is_always_at_least_zero) {
    const auto x = var(0);
    CPPL_CHECK(proven(closed(kU8, 1, {}, holds(k::PrimOp::GreaterEqual, kU8, x, lit(kU8, 0)))));
}

CPPL_TEST(unsigned_8_variable_is_always_at_most_255) {
    const auto x = var(0);
    CPPL_CHECK(proven(closed(kU8, 1, {}, holds(k::PrimOp::LessEqual, kU8, x, lit(kU8, 255)))));
}

CPPL_TEST(signed_8_variable_is_always_at_least_minus_128) {
    const auto x = var(0);
    CPPL_CHECK(proven(closed(kI8, 1, {}, holds(k::PrimOp::GreaterEqual, kI8, x, lit(kI8, -128)))));
}

CPPL_TEST(signed_8_variable_is_always_at_most_127) {
    const auto x = var(0);
    CPPL_CHECK(proven(closed(kI8, 1, {}, holds(k::PrimOp::LessEqual, kI8, x, lit(kI8, 127)))));
}

CPPL_TEST(unsigned_8_variable_is_not_always_below_255) {
    const auto x = var(0);
    CPPL_CHECK(not_accepted_from_automation(closed(kU8, 1, {}, holds(k::PrimOp::Less, kU8, x, lit(kU8, 255)))));
}

CPPL_TEST(signed_8_variable_is_not_always_nonnegative) {
    const auto x = var(0);
    CPPL_CHECK(not_accepted_from_automation(closed(kI8, 1, {}, holds(k::PrimOp::GreaterEqual, kI8, x, lit(kI8, 0)))));
}

// -----------------------------------------------------------------------------
// Order reasoning.
// -----------------------------------------------------------------------------

CPPL_TEST(strict_order_is_transitive) {
    const auto z = var(0);
    const auto y = var(1);
    const auto x = var(2);
    CPPL_CHECK(proven(closed(kU32, 3, {holds(k::PrimOp::Less, kU32, x, y), holds(k::PrimOp::Less, kU32, y, z)},
                             holds(k::PrimOp::Less, kU32, x, z))));
}

CPPL_TEST(non_strict_order_is_transitive) {
    const auto z = var(0);
    const auto y = var(1);
    const auto x = var(2);
    CPPL_CHECK(
        proven(closed(kI32, 3, {holds(k::PrimOp::LessEqual, kI32, x, y), holds(k::PrimOp::LessEqual, kI32, y, z)},
                      holds(k::PrimOp::LessEqual, kI32, x, z))));
}

CPPL_TEST(strict_order_implies_non_strict_order) {
    const auto y = var(0);
    const auto x = var(1);
    CPPL_CHECK(proven(closed(kU32, 2, {holds(k::PrimOp::Less, kU32, x, y)}, holds(k::PrimOp::LessEqual, kU32, x, y))));
}

CPPL_TEST(antisymmetry_yields_equality) {
    const auto y = var(0);
    const auto x = var(1);
    CPPL_CHECK(
        proven(closed(kI32, 2, {holds(k::PrimOp::LessEqual, kI32, x, y), holds(k::PrimOp::LessEqual, kI32, y, x)},
                      equal(kI32, x, y))));
}

CPPL_TEST(strict_order_is_irreflexive) {
    const auto x = var(0);
    CPPL_CHECK(proven(closed(kI32, 1, {}, holds(k::PrimOp::Less, kI32, x, x, false))));
}

CPPL_TEST(strict_order_is_asymmetric) {
    const auto y = var(0);
    const auto x = var(1);
    CPPL_CHECK(
        proven(closed(kI32, 2, {holds(k::PrimOp::Less, kI32, x, y)}, holds(k::PrimOp::Less, kI32, y, x, false))));
}

CPPL_TEST(non_strict_order_does_not_imply_strict_order) {
    const auto y = var(0);
    const auto x = var(1);
    CPPL_CHECK(not_accepted_from_automation(
        closed(kI32, 2, {holds(k::PrimOp::LessEqual, kI32, x, y)}, holds(k::PrimOp::Less, kI32, x, y))));
}

CPPL_TEST(equality_implies_both_order_directions) {
    const auto y = var(0);
    const auto x = var(1);
    const auto premise = equal(kI32, x, y);
    const auto conclusion = k::Proposition::conjunction(holds(k::PrimOp::LessEqual, kI32, x, y),
                                                        holds(k::PrimOp::GreaterEqual, kI32, x, y));
    CPPL_CHECK(proven(closed(kI32, 2, {premise}, conclusion)));
}

CPPL_TEST(contradictory_strict_cycle_proves_arbitrary_arithmetic_goal) {
    const auto z = var(0);
    const auto y = var(1);
    const auto x = var(2);
    CPPL_CHECK(proven(closed(kU32, 3,
                             {holds(k::PrimOp::Less, kU32, x, y), holds(k::PrimOp::Less, kU32, y, z),
                              holds(k::PrimOp::LessEqual, kU32, z, x)},
                             equal(kU32, x, lit(kU32, 7)))));
}

CPPL_TEST(noncontradictory_equal_bounds_do_not_prove_arbitrary_value) {
    const auto y = var(0);
    const auto x = var(1);
    CPPL_CHECK(not_accepted_from_automation(
        closed(kU32, 2, {holds(k::PrimOp::LessEqual, kU32, x, y), holds(k::PrimOp::LessEqual, kU32, y, x)},
               equal(kU32, x, lit(kU32, 7)))));
}

// -----------------------------------------------------------------------------
// Wrap-aware increment/decrement reasoning.
// -----------------------------------------------------------------------------

CPPL_TEST(unsigned_increment_is_monotone_below_maximum) {
    const auto x = var(0);
    CPPL_CHECK(proven(closed(kU8, 1, {holds(k::PrimOp::Less, kU8, x, lit(kU8, 255))},
                             holds(k::PrimOp::Greater, kU8, add(kU8, x, lit(kU8, 1)), x))));
}

CPPL_TEST(unsigned_increment_is_not_globally_monotone) {
    const auto x = var(0);
    CPPL_CHECK(
        not_accepted_from_automation(closed(kU8, 1, {}, holds(k::PrimOp::Greater, kU8, add(kU8, x, lit(kU8, 1)), x))));
}

CPPL_TEST(signed_increment_is_monotone_below_maximum) {
    const auto x = var(0);
    CPPL_CHECK(proven(closed(kI8, 1, {holds(k::PrimOp::Less, kI8, x, lit(kI8, 127))},
                             holds(k::PrimOp::Greater, kI8, add(kI8, x, lit(kI8, 1)), x))));
}

CPPL_TEST(signed_increment_is_not_globally_monotone) {
    const auto x = var(0);
    CPPL_CHECK(
        not_accepted_from_automation(closed(kI8, 1, {}, holds(k::PrimOp::Greater, kI8, add(kI8, x, lit(kI8, 1)), x))));
}

CPPL_TEST(unsigned_decrement_is_monotone_above_zero) {
    const auto x = var(0);
    CPPL_CHECK(proven(closed(kU8, 1, {holds(k::PrimOp::Greater, kU8, x, lit(kU8, 0))},
                             holds(k::PrimOp::Less, kU8, sub(kU8, x, lit(kU8, 1)), x))));
}

CPPL_TEST(unsigned_decrement_is_not_globally_monotone) {
    const auto x = var(0);
    CPPL_CHECK(
        not_accepted_from_automation(closed(kU8, 1, {}, holds(k::PrimOp::Less, kU8, sub(kU8, x, lit(kU8, 1)), x))));
}

CPPL_TEST(signed_decrement_is_monotone_above_minimum) {
    const auto x = var(0);
    CPPL_CHECK(proven(closed(kI8, 1, {holds(k::PrimOp::Greater, kI8, x, lit(kI8, -128))},
                             holds(k::PrimOp::Less, kI8, sub(kI8, x, lit(kI8, 1)), x))));
}

CPPL_TEST(signed_decrement_is_not_globally_monotone) {
    const auto x = var(0);
    CPPL_CHECK(
        not_accepted_from_automation(closed(kI8, 1, {}, holds(k::PrimOp::Less, kI8, sub(kI8, x, lit(kI8, 1)), x))));
}

CPPL_TEST(loop_step_preserves_upper_bound_when_strictly_below_it) {
    const auto n = var(1);
    const auto i = var(0);
    CPPL_CHECK(proven(closed(kU32, 2, {holds(k::PrimOp::LessEqual, kU32, i, n), holds(k::PrimOp::Less, kU32, i, n)},
                             holds(k::PrimOp::LessEqual, kU32, add(kU32, i, lit(kU32, 1)), n))));
}

CPPL_TEST(loop_step_without_strict_bound_is_not_valid) {
    const auto n = var(1);
    const auto i = var(0);
    CPPL_CHECK(not_accepted_from_automation(closed(kU32, 2, {holds(k::PrimOp::LessEqual, kU32, i, n)},
                                                   holds(k::PrimOp::LessEqual, kU32, add(kU32, i, lit(kU32, 1)), n))));
}

CPPL_TEST(loop_exit_pins_counter_to_bound) {
    const auto n = var(1);
    const auto i = var(0);
    CPPL_CHECK(
        proven(closed(kU32, 2, {holds(k::PrimOp::LessEqual, kU32, i, n), holds(k::PrimOp::Less, kU32, i, n, false)},
                      equal(kU32, i, n))));
}

CPPL_TEST(loop_exit_without_invariant_does_not_pin_counter) {
    const auto n = var(1);
    const auto i = var(0);
    CPPL_CHECK(
        not_accepted_from_automation(closed(kU32, 2, {holds(k::PrimOp::Less, kU32, i, n, false)}, equal(kU32, i, n))));
}

// -----------------------------------------------------------------------------
// Linear expression and equality transport.
// -----------------------------------------------------------------------------

CPPL_TEST(add_zero_is_identity) {
    const auto x = var(0);
    CPPL_CHECK(proven(closed(kU32, 1, {}, equal(kU32, add(kU32, x, lit(kU32, 0)), x))));
}

CPPL_TEST(subtract_zero_is_identity) {
    const auto x = var(0);
    CPPL_CHECK(proven(closed(kI32, 1, {}, equal(kI32, sub(kI32, x, lit(kI32, 0)), x))));
}

CPPL_TEST(subtract_self_is_zero_modulo_machine_width) {
    const auto x = var(0);
    CPPL_CHECK(proven(closed(kU32, 1, {}, equal(kU32, sub(kU32, x, x), lit(kU32, 0)))));
}

CPPL_TEST(addition_is_commutative_modulo_machine_width) {
    const auto y = var(0);
    const auto x = var(1);
    CPPL_CHECK(proven(closed(kU32, 2, {}, equal(kU32, add(kU32, x, y), add(kU32, y, x)))));
}

CPPL_TEST(addition_is_associative_modulo_machine_width) {
    const auto z = var(0);
    const auto y = var(1);
    const auto x = var(2);
    CPPL_CHECK(proven(closed(kU16, 3, {}, equal(kU16, add(kU16, add(kU16, x, y), z), add(kU16, x, add(kU16, y, z))))));
}

CPPL_TEST(equal_terms_remain_equal_after_same_increment) {
    const auto y = var(0);
    const auto x = var(1);
    CPPL_CHECK(proven(
        closed(kU32, 2, {equal(kU32, x, y)}, equal(kU32, add(kU32, x, lit(kU32, 1)), add(kU32, y, lit(kU32, 1))))));
}

CPPL_TEST(equal_terms_can_be_substituted_into_order_relation) {
    const auto z = var(0);
    const auto y = var(1);
    const auto x = var(2);
    CPPL_CHECK(proven(
        closed(kI32, 3, {equal(kI32, x, y), holds(k::PrimOp::Less, kI32, y, z)}, holds(k::PrimOp::Less, kI32, x, z))));
}

CPPL_TEST(accumulator_follows_counter_equality_to_exit) {
    const auto a = var(3);
    const auto n = var(2);
    const auto i = var(1);
    const auto r = var(0);
    CPPL_CHECK(proven(closed(kU32, 4,
                             {equal(kU32, r, mul(kU32, a, i)), holds(k::PrimOp::LessEqual, kU32, i, n),
                              holds(k::PrimOp::Less, kU32, i, n, false)},
                             equal(kU32, r, mul(kU32, a, n)))));
}

CPPL_TEST(accumulator_without_exit_equality_is_not_pinned_to_final_product) {
    const auto a = var(3);
    const auto n = var(2);
    const auto i = var(1);
    const auto r = var(0);
    CPPL_CHECK(not_accepted_from_automation(
        closed(kU32, 4, {equal(kU32, r, mul(kU32, a, i)), holds(k::PrimOp::LessEqual, kU32, i, n)},
               equal(kU32, r, mul(kU32, a, n)))));
}

// -----------------------------------------------------------------------------
// Conjunction, implication and disjunction.
// -----------------------------------------------------------------------------

CPPL_TEST(conjunction_goal_is_composed_from_arithmetic_facts) {
    const auto x = var(0);
    const auto premise = k::Proposition::conjunction(holds(k::PrimOp::Less, kU32, x, lit(kU32, 10)),
                                                     holds(k::PrimOp::Greater, kU32, x, lit(kU32, 0)));
    const auto increment = add(kU32, x, lit(kU32, 1));
    const auto conclusion = k::Proposition::conjunction(holds(k::PrimOp::LessEqual, kU32, increment, lit(kU32, 10)),
                                                        holds(k::PrimOp::GreaterEqual, kU32, increment, lit(kU32, 1)));
    CPPL_CHECK(proven(closed(kU32, 1, {premise}, conclusion)));
}

CPPL_TEST(missing_left_conjunct_cannot_prove_full_conclusion) {
    const auto x = var(0);
    const auto below_ten = holds(k::PrimOp::Less, kU32, x, lit(kU32, 10));
    const auto positive = holds(k::PrimOp::Greater, kU32, x, lit(kU32, 0));
    const auto increment = add(kU32, x, lit(kU32, 1));
    const auto conclusion = k::Proposition::conjunction(holds(k::PrimOp::LessEqual, kU32, increment, lit(kU32, 10)),
                                                        holds(k::PrimOp::GreaterEqual, kU32, increment, lit(kU32, 1)));
    CPPL_CHECK(not_accepted_from_automation(closed(kU32, 1, {positive}, conclusion)));
    // `below_ten` alone already entails both conjuncts over u32, so it is a
    // completeness case rather than a soundness case.
    CPPL_CHECK(proven(closed(kU32, 1, {below_ten}, conclusion)));
}

CPPL_TEST(nested_implications_compose_transitively) {
    const auto z = var(0);
    const auto y = var(1);
    const auto x = var(2);
    CPPL_CHECK(proven(closed(kI32, 3, {holds(k::PrimOp::Less, kI32, x, y), holds(k::PrimOp::Less, kI32, y, z)},
                             holds(k::PrimOp::Less, kI32, x, z))));
}

CPPL_TEST(disjunction_premise_requires_both_cases_to_support_goal) {
    const auto x = var(0);
    const auto outside = k::Proposition::disjunction(holds(k::PrimOp::LessEqual, kI32, x, lit(kI32, 0)),
                                                     holds(k::PrimOp::GreaterEqual, kI32, x, lit(kI32, 10)));
    const auto goal = closed(kI32, 1, {outside}, holds(k::PrimOp::NotEqual, kI32, x, lit(kI32, 5)));
    CPPL_CHECK(proven(goal));
}

CPPL_TEST(one_disjunction_branch_not_supporting_goal_causes_rejection) {
    const auto x = var(0);
    const auto maybe_small = k::Proposition::disjunction(holds(k::PrimOp::LessEqual, kI32, x, lit(kI32, 0)),
                                                         holds(k::PrimOp::LessEqual, kI32, x, lit(kI32, 10)));
    CPPL_CHECK(not_accepted_from_automation(
        closed(kI32, 1, {maybe_small}, holds(k::PrimOp::NotEqual, kI32, x, lit(kI32, 5)))));
}

CPPL_TEST(arithmetic_fact_can_introduce_left_disjunct) {
    const auto x = var(0);
    const auto goal = k::Proposition::disjunction(holds(k::PrimOp::Less, kI32, x, lit(kI32, 10)),
                                                  holds(k::PrimOp::Greater, kI32, x, lit(kI32, 100)));
    CPPL_CHECK(proven(closed(kI32, 1, {holds(k::PrimOp::Less, kI32, x, lit(kI32, 10))}, goal)));
}

CPPL_TEST(arithmetic_fact_can_introduce_right_disjunct) {
    const auto x = var(0);
    const auto goal = k::Proposition::disjunction(holds(k::PrimOp::Less, kI32, x, lit(kI32, -100)),
                                                  holds(k::PrimOp::Greater, kI32, x, lit(kI32, 10)));
    CPPL_CHECK(proven(closed(kI32, 1, {holds(k::PrimOp::Greater, kI32, x, lit(kI32, 10))}, goal)));
}

CPPL_TEST(total_order_trichotomy_is_proven) {
    const auto y = var(0);
    const auto x = var(1);
    const auto goal = k::Proposition::disjunction(
        holds(k::PrimOp::Less, kI8, x, y),
        k::Proposition::disjunction(equal(kI8, x, y), holds(k::PrimOp::Greater, kI8, x, y)));
    CPPL_CHECK(proven(closed(kI8, 2, {}, goal)));
}

// -----------------------------------------------------------------------------
// Quantifier and de Bruijn discipline.
// -----------------------------------------------------------------------------

CPPL_TEST(two_binders_use_innermost_var_zero) {
    const auto outer = var(1);
    const auto inner = var(0);
    CPPL_CHECK(proven(closed(kU32, 2, {equal(kU32, outer, inner)}, equal(kU32, inner, outer))));
}

CPPL_TEST(three_binder_chain_preserves_indices) {
    const auto outer = var(2);
    const auto middle = var(1);
    const auto inner = var(0);
    CPPL_CHECK(
        proven(closed(kU32, 3, {equal(kU32, outer, middle), equal(kU32, middle, inner)}, equal(kU32, outer, inner))));
}

CPPL_TEST(out_of_scope_debruijn_index_makes_goal_unprovable) {
    const auto malformed = closed(kU32, 1, {}, equal(kU32, var(1), var(1)));
    CPPL_CHECK(not_accepted_from_automation(malformed));
}

CPPL_TEST(mixed_binder_types_are_checked_exactly) {
    // forall u32 outer. forall i32 inner. inner == inner
    const auto goal = quantify({type(kU32), type(kI32)}, equal(kI32, var(0), var(0)));
    CPPL_CHECK(proven(goal));
}

CPPL_TEST(mixed_binder_type_confusion_is_rejected) {
    // Var{1} is u32, but the equality falsely claims it is i32.
    const auto goal = quantify({type(kU32), type(kI32)}, equal(kI32, var(1), var(1)));
    CPPL_CHECK(not_accepted_from_automation(goal));
}

// SPEC: FORALL-001, PROOF-002, CASE-014. A cut at the first
// argument leaves a second binder under the shifted hypothesis.
// A false conclusion can close any goal only after both guards.
CPPL_TEST(contradiction_from_dependent_instances_checks_every_guard) {
    const k::Context context;
    for (const auto& t : {kU8, kU32, kI32}) {
        const auto one = lit(t, 1);
        const auto zero = lit(t, 0);
        const auto impossible = equal(t, zero, one);
        const auto successor = equal(t, var(0), add(t, var(1), one));
        const auto first = k::Proposition::disjunction(k::Proposition::conjunction(impossible, successor), successor);
        const auto claim = [&](const k::Proposition& guard) {
            // Exercise a chain longer than the independent short
            // specialization search. Every prefix holds even in the
            // refused twin, where only the final guard is false.
            std::vector<k::Proposition> guards{successor};
            for (unsigned offset = 2; offset <= 13; ++offset) {
                guards.push_back(equal(t, add(t, var(0), lit(t, offset - 1)), add(t, var(1), lit(t, offset))));
            }
            guards.push_back(guard);
            const auto body = closed(t, 1, std::move(guards), k::Proposition::falsity());
            return closed(t, 1, {closed(t, 1, {first}, body)}, impossible);
        };
        const auto valid = claim(successor);
        const auto evidence = proposal(context, valid);
        CPPL_CHECK(evidence.has_value());
        CPPL_CHECK(accepted(context, valid, evidence->proof));
        const auto absent = claim(k::Proposition::conjunction(successor, impossible));
        CPPL_CHECK(!accepted(context, absent, evidence->proof));
        CPPL_CHECK(not_accepted_from_automation(absent));
    }
}

// SPEC: FORALL-001, PROOF-002. Both disjuncts must entail the same
// conclusion. Replay against the opposite premise and a changed scope.
CPPL_TEST(a_guarded_alternative_remains_a_disjunction_at_every_binder_depth) {
    const k::Context context;
    for (std::uint32_t depth = 1; depth <= 4; ++depth) {
        const auto key = equal(kU8, var(0), add(kU8, var(1), lit(kU8, 1)));
        const auto a = var(3);
        const auto b = var(2);
        const auto left = k::Proposition::conjunction(holds(k::PrimOp::LessEqual, kU8, a, var(0)),
                                                      holds(k::PrimOp::LessEqual, kU8, var(0), b));
        const auto right = holds(k::PrimOp::Less, kU8, a, b);
        const auto goal = [&](bool reverse, bool changed) {
            const auto other = changed ? holds(k::PrimOp::Less, kU8, b, a) : right;
            const auto sides =
                reverse ? k::Proposition::disjunction(other, left) : k::Proposition::disjunction(left, other);
            const auto premise = closed(kU8, 1, {key}, sides);
            const auto claim = holds(k::PrimOp::LessEqual, kU8, var(depth + 2), var(depth + 1));
            return closed(kU8, 3, {premise}, closed(kU8, depth, {}, claim));
        };
        const auto evidence = proposal(context, goal(false, false));
        CPPL_CHECK(evidence.has_value());
        CPPL_CHECK(accepted(context, goal(false, false), evidence->proof));
        CPPL_CHECK(!accepted(context, goal(true, false), evidence->proof));
        CPPL_CHECK(proven(goal(true, false)));
        CPPL_CHECK(!accepted(context, goal(false, true), evidence->proof));
        CPPL_CHECK(not_accepted_from_automation(goal(false, true)));
    }
}

CPPL_TEST(quantifier_order_is_semantically_significant) {
    const auto good = quantify({type(kU32), type(kI32)}, equal(kI32, var(0), var(0)));
    const auto bad = quantify({type(kI32), type(kU32)}, equal(kI32, var(0), var(0)));
    CPPL_CHECK(proven(good));
    CPPL_CHECK(not_accepted_from_automation(bad));
}

// -----------------------------------------------------------------------------
// Conditional arithmetic.
// -----------------------------------------------------------------------------

CPPL_TEST(select_of_two_bounded_constants_is_bounded_for_every_condition) {
    const auto condition = var(0);
    const auto chosen = select(kU8, condition, lit(kU8, 3), lit(kU8, 5));
    const auto goal = quantify({type(k::kBoolean)}, holds(k::PrimOp::LessEqual, kU8, chosen, lit(kU8, 5)));
    CPPL_CHECK(proven(goal));
}

CPPL_TEST(select_is_not_equal_to_one_branch_for_every_condition_when_branches_differ) {
    const auto condition = var(0);
    const auto chosen = select(kU8, condition, lit(kU8, 3), lit(kU8, 5));
    const auto goal = quantify({type(k::kBoolean)}, equal(kU8, chosen, lit(kU8, 3)));
    CPPL_CHECK(not_accepted_from_automation(goal));
}

CPPL_TEST(select_of_identical_branches_equals_that_branch) {
    // forall x:u8. forall c:bool. select(c, x, x) == x
    const auto x = var(1);
    const auto condition = var(0);
    const auto chosen = select(kU8, condition, x, x);
    const auto goal = quantify({type(kU8), type(k::kBoolean)}, equal(kU8, chosen, x));
    CPPL_CHECK(proven(goal));
}

CPPL_TEST(select_case_reasoning_preserves_common_upper_bound) {
    // forall x y c. x <= 100 -> y <= 100 -> select(c,x,y) <= 100
    const auto x = var(2);
    const auto y = var(1);
    const auto condition = var(0);
    const auto chosen = select(kU8, condition, x, y);
    auto body = imply_all(
        {holds(k::PrimOp::LessEqual, kU8, x, lit(kU8, 100)), holds(k::PrimOp::LessEqual, kU8, y, lit(kU8, 100))},
        holds(k::PrimOp::LessEqual, kU8, chosen, lit(kU8, 100)));
    CPPL_CHECK(proven(quantify({type(kU8), type(kU8), type(k::kBoolean)}, std::move(body))));
}

// `a <= 7 && a <= 7 -> z <= 3 && 3 <= z`: a fact about `z` an implication in
// scope concludes, whose premise arithmetic proves of `a`. The pass that takes
// the selections the premises decide first uses no such implication.
k::Proposition concludes_three(const k::Term& a, const k::Term& z) {
    const auto within = holds(k::PrimOp::LessEqual, kI32, a, lit(kI32, 7));
    return k::Proposition::implication(k::Proposition::conjunction(within, within),
                                       k::Proposition::conjunction(holds(k::PrimOp::LessEqual, kI32, z, lit(kI32, 3)),
                                                                   holds(k::PrimOp::LessEqual, kI32, lit(kI32, 3), z)));
}

CPPL_TEST(a_selection_on_the_right_of_a_disjunctive_goal_is_taken_cases_on) {
    // forall x w a z. a <= 3 -> (a <= 7 -> z == 3) -> (w <= x) == false || (x < w ? 9 : z) == 3
    const auto x = var(3);
    const auto w = var(2);
    const auto a = var(1);
    const auto z = var(0);
    const auto chosen = select(kI32, compare(k::PrimOp::Less, kI32, x, w), lit(kI32, 9), z);
    const auto goal = [&](std::int64_t value) {
        return closed(kI32, 4, {holds(k::PrimOp::LessEqual, kI32, a, lit(kI32, 3)), concludes_three(a, z)},
                      k::Proposition::disjunction(holds(k::PrimOp::LessEqual, kI32, w, x, false),
                                                  equal(kI32, chosen, lit(kI32, value))));
    };
    CPPL_CHECK(proven(goal(3)));
    CPPL_CHECK(not_accepted_from_automation(goal(9)));
}

CPPL_TEST(a_case_the_premises_exclude_is_closed_before_the_selections_inside_it) {
    // forall z x y4..y0. 5 <= x -> (y0 <= 7 -> z == 3) -> y0 <= 5 -> ... -> y4 <= 5 ->
    //     (x < y0 ? 9 : 0) + ... + (x < y4 ? 9 : 0) + z == 3
    // Each condition fails. Taking the other selections apart under its other
    // outcome would cost 2^5 cases, past what one search may take.
    constexpr std::uint32_t kSelections = 5;
    const auto x = var(kSelections);
    const auto z = var(kSelections + 1);
    std::vector<k::Proposition> premises{holds(k::PrimOp::LessEqual, kI32, lit(kI32, 5), x),
                                         concludes_three(var(0), z)};
    auto sum = z;
    for (std::uint32_t index = 0; index < kSelections; ++index) {
        premises.push_back(holds(k::PrimOp::LessEqual, kI32, var(index), lit(kI32, 5)));
        const auto condition = compare(k::PrimOp::Less, kI32, x, var(index));
        sum = add(kI32, select(kI32, condition, lit(kI32, 9), lit(kI32, 0)), sum);
    }
    CPPL_CHECK(proven(closed(kI32, kSelections + 2, premises, equal(kI32, sum, lit(kI32, 3)))));
    CPPL_CHECK(not_accepted_from_automation(closed(kI32, kSelections + 2, premises, equal(kI32, sum, lit(kI32, 12)))));
}

// -----------------------------------------------------------------------------
// Definition unfolding in arithmetic.
// -----------------------------------------------------------------------------

// SPEC: EQ-007, FORALL-001. A conditional in the right arm can be
// exposed at its own scope, even after passing other atomic goals.
CPPL_TEST(conditional_search_respects_its_scope_and_leaf_budget) {
    const k::DefId id{4};
    const auto t = kU32;
    const auto x = var(0);
    const auto y = var(1);
    const auto zero = lit(t, 0);
    const auto value = select(t, compare(k::PrimOp::Less, t, x, lit(t, 10)), x, zero);
    k::Context context;
    CPPL_CHECK(context.define(unary_definition(id, "small", t, t, value)).has_value());
    const auto call = k::Term::call(id, {x});
    const auto plain = equal(t, x, y);
    const auto right = equal(t, zero, call);
    const auto scoped = k::Proposition::disjunction(plain, closed(t, 1, {}, right));
    CPPL_CHECK(!cppl::automation::alternative_selection(context, scoped));
    auto goal = k::Proposition::conjunction(plain, right);
    for (unsigned leaves = 2; leaves < 32; ++leaves)
        goal = k::Proposition::disjunction(plain, goal);
    const auto picked = cppl::automation::alternative_selection(context, goal);
    CPPL_CHECK(picked.has_value());
    CPPL_CHECK(picked->lhs == call);
    CPPL_CHECK(picked->rhs == value);
    CPPL_CHECK(!cppl::automation::alternative_selection(context, k::Proposition::disjunction(plain, goal)));
}

// SPEC: EQ-001, EQ-007, PROOF-002. Neither the guard nor a
// constant argument occurs in these goals. The only source for
// the case split is the definition of the callee.
CPPL_TEST(an_opaque_choice_splits_both_endpoints_even_when_neither_guard_is_in_the_goal) {
    const k::DefId id{3};
    k::Context context;
    const auto t = kU32;
    const auto pick = select(t, compare(k::PrimOp::Less, t, var(2), var(1)), var(2), var(0));
    const k::Definition definition{id, "pick", {type(t), type(t), type(t)}, type(t), pick};
    CPPL_CHECK(context.define(definition).has_value());
    const auto x = var(3);
    const auto y = var(2);
    const auto z = var(1);
    const auto w = var(0);
    for (const bool reverse : {true, false}) {
        const auto side = [&](const k::Term& fallback, const k::Term& selected) {
            const auto term = k::Term::call(id, {x, y, fallback});
            return reverse ? equal(t, selected, term) : equal(t, term, selected);
        };
        const auto alternatives = [&](const k::Proposition& left, const k::Proposition& right) {
            return closed(t, 4, {}, k::Proposition::disjunction(left, right));
        };
        CPPL_CHECK(proven(context, alternatives(side(z, x), side(z, z))));
        CPPL_CHECK(!proven(context, alternatives(side(z, x), side(z, w))));
        const auto first = k::Proposition::conjunction(side(z, x), side(w, x));
        const auto second = k::Proposition::conjunction(side(z, z), side(w, w));
        const auto pair = alternatives(first, second);
        const auto evidence = proposal(context, pair);
        CPPL_CHECK(evidence.has_value());
        CPPL_CHECK(accepted(context, pair, evidence->proof));
        const auto wrong = k::Proposition::conjunction(side(z, z), side(w, z));
        CPPL_CHECK(!accepted(context, alternatives(first, wrong), evidence->proof));
        CPPL_CHECK(!proven(context, alternatives(first, wrong)));
    }
}

// SPEC: EQ-001, EQ-002, EQ-007, PROOF-002, FORALL-001. A
// conditional occurrence may sit to either side of either equality.
// Replaying at a changed definition must check the unfolding again.
CPPL_TEST(conditional_alternatives_replay_the_original_definition_under_binders) {
    const k::DefId id{1};
    for (const auto& t : {kU8, kU32, kI32}) {
        const auto definition = [&](unsigned offset) {
            return unary_definition(
                id, "chosen", t, t,
                select(t, compare(k::PrimOp::Less, t, var(0), lit(t, 17)), lit(t, 3), add(t, var(0), lit(t, offset))));
        };
        k::Context context;
        k::Context changed;
        CPPL_CHECK(context.define(definition(1)).has_value());
        CPPL_CHECK(changed.define(definition(2)).has_value());
        for (std::uint32_t depth = 1; depth <= 3; ++depth) {
            const auto x = var(depth);
            const auto h = var(0);
            const auto chosen = k::Term::call(id, {x});
            for (const bool reverse : {true, false}) {
                const auto goal = [&](const k::Term& fallback, const k::Term& offset) {
                    const auto same = [&](const k::Term& expected) {
                        const auto written = add(t, chosen, offset);
                        const auto required = add(t, h, expected);
                        return reverse ? equal(t, required, written) : equal(t, written, required);
                    };
                    const auto first =
                        k::Proposition::conjunction(same(lit(t, 3)), holds(k::PrimOp::Less, t, x, lit(t, 17)));
                    const auto other =
                        k::Proposition::conjunction(holds(k::PrimOp::LessEqual, t, lit(t, 17), x), same(fallback));
                    return closed(t, depth + 1, {}, k::Proposition::disjunction(first, other));
                };
                const auto incremented = add(t, x, lit(t, 1));
                const auto original = goal(incremented, h);
                const auto proof = proposal(context, original);
                CPPL_CHECK(proof.has_value());
                CPPL_CHECK(accepted(context, original, proof->proof));
                CPPL_CHECK(!accepted(changed, original, proof->proof));
                CPPL_CHECK(!accepted(context, goal(x, h), proof->proof));
                CPPL_CHECK(!accepted(context, goal(incremented, x), proof->proof));
                CPPL_CHECK(!proven(context, goal(x, h)));
            }
        }
    }
}

CPPL_TEST(total_definition_can_be_unfolded_for_reflexive_arithmetic_goal) {
    k::Context context;
    const k::DefId inc_id{1};
    const auto define_result = context.define(unary_definition(inc_id, "inc", kU8, kU8, add(kU8, var(0), lit(kU8, 1))));
    CPPL_CHECK(define_result.has_value());

    const auto x = var(0);
    const auto call = k::Term::call(inc_id, {x});
    const auto goal = closed(kU8, 1, {}, equal(kU8, call, add(kU8, x, lit(kU8, 1))));
    CPPL_CHECK(proven(context, goal));
}

CPPL_TEST(definition_chain_unfolds_deterministically) {
    k::Context context;
    const k::DefId inc_id{1};
    const k::DefId twice_id{2};
    CPPL_CHECK(context.define(unary_definition(inc_id, "inc", kU8, kU8, add(kU8, var(0), lit(kU8, 1)))).has_value());
    CPPL_CHECK(context
                   .define(unary_definition(twice_id, "twice_inc", kU8, kU8,
                                            k::Term::call(inc_id, {k::Term::call(inc_id, {var(0)})})))
                   .has_value());

    const auto x = var(0);
    const auto call = k::Term::call(twice_id, {x});
    const auto expected = add(kU8, add(kU8, x, lit(kU8, 1)), lit(kU8, 1));
    CPPL_CHECK(proven(context, closed(kU8, 1, {}, equal(kU8, call, expected))));
}

CPPL_TEST(duplicate_definition_id_is_rejected) {
    k::Context context;
    const k::DefId id{7};
    CPPL_CHECK(context.define(unary_definition(id, "first", kU8, kU8, var(0))).has_value());
    const auto second = context.define(unary_definition(id, "second", kU8, kU8, var(0)));
    CPPL_CHECK(!second.has_value());
    CPPL_CHECK_EQ(second.error().kind, k::CoreErrorKind::DuplicateDefinition);
}

CPPL_TEST(definition_call_to_unknown_id_is_rejected) {
    k::Context context;
    const auto result =
        context.define(unary_definition(k::DefId{2}, "bad", kU8, kU8, k::Term::call(k::DefId{99}, {var(0)})));
    CPPL_CHECK(!result.has_value());
    CPPL_CHECK_EQ(result.error().kind, k::CoreErrorKind::UnknownDefinition);
}

CPPL_TEST(definition_call_with_wrong_arity_is_rejected) {
    k::Context context;
    const k::DefId id{1};
    CPPL_CHECK(context.define(unary_definition(id, "id", kU8, kU8, var(0))).has_value());
    const auto term = k::Term::call(id, {});
    const auto typed = k::type_of(context, {}, term);
    CPPL_CHECK(!typed.has_value());
    CPPL_CHECK_EQ(typed.error().kind, k::CoreErrorKind::ArityMismatch);
}

CPPL_TEST(self_recursive_definition_is_rejected_by_construction) {
    k::Context context;
    const k::DefId self{1};
    const auto result = context.define(unary_definition(self, "self", kU8, kU8, k::Term::call(self, {var(0)})));
    CPPL_CHECK(!result.has_value());
    CPPL_CHECK_EQ(result.error().kind, k::CoreErrorKind::UnknownDefinition);
}
