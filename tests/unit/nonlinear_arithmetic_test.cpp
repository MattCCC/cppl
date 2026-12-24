// The nonlinear automation proposes; the kernel decides (nonlinear.hpp). A
// product of bounded unknowns is bounded by lemmas the kernel checks, and each
// lemma, and each use of it, is a proof term the kernel accepts or refuses on
// its own. A false bound gets no evidence the kernel accepts, a lemma whose
// constants would let a product wrap is never built, and a lemma's statement
// with another's proof is refused (SPEC.md ARITH-003, ARITH-006; KERNEL.md 12).

#include "cppl/automation/evidence.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"
#include "evidence_size.hpp"
#include "nonlinear_detail.hpp"
#include "refuter.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <ranges>
#include <utility>
#include <vector>

namespace {

namespace k = cppl::kernel;
namespace d = cppl::automation::detail;

constexpr k::IntType kU32{32, k::Signedness::Unsigned};
constexpr k::IntType kI32{32, k::Signedness::Signed};
constexpr k::IntType kI8{8, k::Signedness::Signed};

k::Term var(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

k::Term lit(k::IntType type, k::Wide value) {
    return k::Term::literal(type, value);
}

k::Term mul(k::IntType type, k::Term lhs, k::Term rhs) {
    return k::Term::primitive(k::PrimOp::MulWrap, type, {std::move(lhs), std::move(rhs)});
}

// `lhs <= rhs` at `type`.
k::Proposition le(k::IntType type, k::Term lhs, k::Term rhs) {
    return d::at_most(type, std::move(lhs), std::move(rhs));
}

// forall x y : T. premises -> conclusion, with x as #1 and y as #0.
k::Proposition over_two(k::IntType type, std::vector<k::Proposition> premises, k::Proposition conclusion) {
    for (auto& premise : std::views::reverse(premises)) {
        conclusion = k::Proposition::implication(std::move(premise), std::move(conclusion));
    }
    return k::Proposition::for_all(k::Type{type}, k::Proposition::for_all(k::Type{type}, std::move(conclusion)));
}

// Both factors in [low, high].
std::vector<k::Proposition> both_within(k::IntType type, k::Wide low, k::Wide high) {
    return {le(type, lit(type, low), var(1)), le(type, var(1), lit(type, high)), le(type, lit(type, low), var(0)),
            le(type, var(0), lit(type, high))};
}

bool proven(const k::Proposition& goal) {
    static const k::Context context;
    const auto evidence = cppl::automation::propose(context, goal);
    return evidence.has_value() && k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value();
}

bool refused(const k::Proposition& goal) {
    static const k::Context context;
    const auto evidence = cppl::automation::propose(context, goal);
    return !evidence.has_value() || !k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value();
}

} // namespace

// SPEC: ARITH-005, ARITH-006, CONSTRUCT-036. Sample a field and a
// non-corner shift count together. Neither the other field nor another
// binder of the same type is constrained by this sample.
CPPL_TEST(refutation_checks_literal_inputs_against_the_entire_context) {
    const k::Context context;
    cppl::automation::Refuter refuter(context);
    const auto record = k::Type::value("Field", {k::Type{kI8}, k::Type{kI8}});
    const std::vector<k::Type> binders{record, record, k::Type{kI32}};
    const auto field = [&](std::uint32_t binder, std::uint32_t index) {
        return k::Term::primitive(k::PrimOp::Convert, kI32, {k::Term::project(record, index, var(binder))});
    };
    const auto fixed = [&](k::Term term, k::Wide value) {
        return k::Proposition::equality(k::Type{kI32}, lit(kI32, value), std::move(term));
    };
    std::vector<k::Proposition> facts{k::Proposition::conjunction(fixed(field(2, 0), -3), fixed(var(0), 7))};
    const auto false_goal = fixed(mul(kI32, field(2, 0), var(0)), -20);
    CPPL_CHECK(refuter.fails(binders, facts, false_goal));
    CPPL_CHECK(!refuter.fails(binders, facts, fixed(mul(kI32, field(2, 0), var(0)), -21)));
    CPPL_CHECK(!refuter.fails(binders, facts, fixed(field(2, 1), 0)));
    CPPL_CHECK(!refuter.fails(binders, facts, fixed(field(1, 0), 0)));
    // A computed post-state may refer to both inputs. Swapping the
    // post-state into the pre-state position would invalidate the sample.
    facts.push_back(k::Proposition::equality(k::Type{kI32}, field(1, 0), mul(kI32, field(2, 0), var(0))));
    CPPL_CHECK(refuter.fails(binders, facts, fixed(field(1, 0), -20)));
    CPPL_CHECK(!refuter.fails(binders, facts, fixed(field(1, 0), -21)));
    facts.push_back(fixed(var(0), 8));
    CPPL_CHECK(!refuter.fails(binders, facts, false_goal));
    facts.back() = fixed(field(2, 0), 253);
    CPPL_CHECK(!refuter.fails(binders, facts, false_goal));
}

// SPEC: ARITH-006, INDUCT-001. Changing an endpoint, a direction,
// or a sign invalidates the comparison of the two products.
CPPL_TEST(products_with_independent_factors_use_both_orders_and_signs) {
    constexpr auto z = k::kMathInteger;
    const auto zero = lit(z, 0);
    const auto one = lit(z, 1);
    const auto ordered = [&](bool strict, bool reverse, bool signed_factor) {
        const auto step = [&](const k::Term& small, const k::Term& large) {
            return le(z, small, strict ? d::minus(z, large, one) : large);
        };
        auto claim = step(mul(z, var(3), var(2)), mul(z, var(0), var(1)));
        auto goal = over_two(z,
                             {le(z, signed_factor ? lit(z, -2) : zero, var(3)), le(z, zero, var(2)),
                              step(var(3), var(1)), reverse ? step(var(0), var(2)) : step(var(2), var(0))},
                             std::move(claim));
        return k::Proposition::for_all(k::Type{z}, k::Proposition::for_all(k::Type{z}, std::move(goal)));
    };
    const k::Context context;
    for (const bool strict : {false, true}) {
        const auto goal = ordered(strict, false, false);
        const auto evidence = cppl::automation::propose(context, goal);
        CPPL_CHECK(evidence.has_value());
        CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
        for (const auto& invalid : {ordered(strict, true, false), ordered(strict, false, true)}) {
            CPPL_CHECK(!k::check(context, invalid, evidence->proof, k::CoreLimits{}));
            CPPL_CHECK(refused(invalid));
        }
    }
}

// SPEC: ARITH-006, PROOF-002. Product comparisons cancel only
// with an established direction and a strictly positive multiplier.
CPPL_TEST(order_from_products_needs_a_positive_multiplier) {
    constexpr auto z = k::kMathInteger;
    const auto claim = [&](int low) {
        auto body = over_two(z, {le(z, lit(z, low), var(2)), le(z, mul(z, var(2), var(1)), mul(z, var(0), var(2)))},
                             le(z, var(1), var(0)));
        return k::Proposition::for_all(k::Type{z}, std::move(body));
    };
    CPPL_CHECK(proven(claim(1)));
    CPPL_CHECK(refused(claim(0)));
    CPPL_CHECK(refused(claim(-1)));
}

CPPL_TEST(ordered_gap_bounds_twice_the_product_for_signed_integers) {
    constexpr auto z = k::kMathInteger;
    const auto squares = k::Term::primitive(k::PrimOp::AddWrap, z, {mul(z, var(1), var(1)), mul(z, var(0), var(0))});
    const auto claim = [&](int scale) {
        return over_two(z, {}, le(z, mul(z, lit(z, scale), mul(z, var(0), var(1))), squares));
    };
    const k::Context context;
    const auto proof = cppl::automation::propose(context, claim(2));
    CPPL_CHECK(proof.has_value());
    CPPL_CHECK(k::check(context, claim(2), proof->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(!k::check(context, claim(3), proof->proof, k::CoreLimits{}));
    CPPL_CHECK(refused(claim(3)));
}

CPPL_TEST(product_bounds_sum_from_two_onwards) {
    constexpr auto z = k::kMathInteger;
    const auto claim = [&](int low) {
        const auto sum = k::Term::primitive(k::PrimOp::AddWrap, z, {var(1), var(0)});
        return over_two(z, {le(z, lit(z, low), var(1)), le(z, lit(z, 2), var(0))}, le(z, sum, mul(z, var(1), var(0))));
    };
    CPPL_CHECK(proven(claim(2)));
    CPPL_CHECK(refused(claim(1)));
}

CPPL_TEST(product_of_bounded_unsigned_values_is_bounded) {
    CPPL_CHECK(proven(over_two(kU32, both_within(kU32, 0, 99), le(kU32, mul(kU32, var(1), var(0)), lit(kU32, 9801)))));
}

// SPEC: ARITH-006, ARITH-007. The same coefficient may admit a zero
// factor under the non-strict guard. Replaying a strict proof must fail.
CPPL_TEST(quotient_guards_preserve_strict_and_weak_product_signs) {
    const k::Context context;
    for (const auto type : {kI8, kI32}) {
        const auto zero = lit(type, 0);
        for (const bool negative : {false, true}) {
            const auto toward = [&](const k::Term& a, const k::Term& b) {
                return negative ? le(type, b, a) : le(type, a, b);
            };
            const auto bound = lit(type, negative ? k::minimum_value(type) : k::maximum_value(type));
            const auto q = k::Term::primitive(k::PrimOp::Quotient, type, {bound, var(0)});
            const auto unit = lit(type, negative ? -1 : 1);
            const auto claim = [&](const k::Term& edge, const k::Term& result) {
                return over_two(type, {le(type, lit(type, 1), var(0)), toward(edge, var(1)), toward(var(1), q)},
                                toward(result, mul(type, var(1), var(0))));
            };
            const auto strict = claim(unit, unit);
            auto evidence = cppl::automation::propose(context, strict);
            CPPL_CHECK(evidence.has_value());
            CPPL_CHECK(k::check(context, strict, evidence->proof, k::CoreLimits{}).has_value());
            CPPL_CHECK(!k::check(context, claim(zero, unit), evidence->proof, k::CoreLimits{}).has_value());
            CPPL_CHECK(proven(claim(zero, zero)));
            CPPL_CHECK(refused(claim(zero, unit)));
        }
    }
}

// SPEC: ARITH-008. A signed target can hold the unsigned product.
// The same evidence fails when the source guard permits one extra value.
CPPL_TEST(quotient_guard_bounds_an_unsigned_product_before_conversion) {
    const k::Context context;
    for (const auto limit : {127, 32767, 2147483647}) {
        const auto bound = [&](k::Wide dividend) {
            const auto q = k::Term::primitive(k::PrimOp::Quotient, kU32, {lit(kU32, dividend), var(0)});
            return over_two(kU32, {le(kU32, lit(kU32, 1), var(0)), le(kU32, var(1), q)},
                            le(kU32, mul(kU32, var(1), var(0)), lit(kU32, limit)));
        };
        const auto goal = bound(limit);
        const auto wider = bound(static_cast<k::Wide>(limit) + 1);
        auto evidence = cppl::automation::propose(context, goal);
        CPPL_CHECK(evidence.has_value());
        CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
        CPPL_CHECK(!k::check(context, wider, evidence->proof, k::CoreLimits{}).has_value());
        CPPL_CHECK(refused(wider));
    }
}

CPPL_TEST(bound_one_below_the_greatest_product_is_refused) {
    CPPL_CHECK(refused(over_two(kU32, both_within(kU32, 0, 99), le(kU32, mul(kU32, var(1), var(0)), lit(kU32, 9800)))));
}

CPPL_TEST(signed_product_bounded_below_by_the_least_corner) {
    CPPL_CHECK(
        proven(over_two(kI32, both_within(kI32, -100, 100), le(kI32, lit(kI32, -10000), mul(kI32, var(1), var(0))))));
    CPPL_CHECK(
        refused(over_two(kI32, both_within(kI32, -100, 100), le(kI32, lit(kI32, -9999), mul(kI32, var(1), var(0))))));
}

// SPEC: ARITH-006. 46340 squared fits in int, but translating either
// entire interval to start at zero doubles the greatest product.
CPPL_TEST(signed_product_corners_hold_when_a_translated_range_would_overflow) {
    const auto product = mul(kI32, var(1), var(0));
    const auto guards = both_within(kI32, -46340, 46340);
    CPPL_CHECK(proven(over_two(kI32, guards, le(kI32, product, lit(kI32, 2147395600)))));
    CPPL_CHECK(proven(over_two(kI32, guards, le(kI32, lit(kI32, -2147395600), product))));
    CPPL_CHECK(refused(over_two(kI32, guards, le(kI32, product, lit(kI32, 2147395599)))));
    CPPL_CHECK(refused(over_two(kI32, guards, le(kI32, lit(kI32, -2147395599), product))));
}

// SPEC: ARITH-006, INDUCT-001. Over the integers the distance
// from one gives a lower bound only on the strictly positive arm.
// Both 0 and 1 refute the corresponding strict inequality.
CPPL_TEST(integer_square_bounds_its_factor_including_zero) {
    constexpr auto z = k::kMathInteger;
    const auto square = mul(z, var(0), var(0));
    const auto at_least = [&](const k::Term& bound) {
        return k::Proposition::for_all(k::Type{z}, le(z, bound, square));
    };
    const auto goal = at_least(var(0));
    const auto strict = at_least(k::Term::primitive(k::PrimOp::AddWrap, z, {var(0), lit(z, 1)}));
    const k::Context context;
    const auto evidence = cppl::automation::propose(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(!k::check(context, strict, evidence->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(refused(strict));
    CPPL_CHECK(proven(at_least(k::Term::primitive(k::PrimOp::SubWrap, z, {lit(z, 0), var(0)}))));
}

// SPEC: CXXTYPE-005, PROOF-002, INDUCT-001. A common integer
// factor may have either sign. Zero invalidates either cancellation.
CPPL_TEST(integer_product_cancellation_needs_the_common_factor_to_be_nonzero) {
    constexpr auto z = k::kMathInteger;
    const k::Context context;
    const auto factor = var(2);
    const auto equal = k::Proposition::equality(k::Type{z}, var(1), var(0));
    const auto nonzero = [&](const k::Term& value) {
        return k::predicate(k::Term::primitive(k::PrimOp::Equal, z, {value, lit(z, 0)}), false);
    };
    for (const bool reverse : {false, true}) {
        const auto lhs = mul(z, factor, var(1));
        const auto rhs = mul(z, var(0), factor);
        const auto claim = [&](const k::Term& guard, const k::Term& other) {
            const auto products = k::Proposition::equality(k::Type{z}, reverse ? other : lhs, reverse ? lhs : other);
            return k::Proposition::for_all(k::Type{z}, over_two(z, {nonzero(guard), products}, equal));
        };
        const auto goal = claim(factor, rhs);
        const auto evidence = cppl::automation::propose(context, goal);
        CPPL_CHECK(evidence.has_value());
        CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
        for (const auto& mutation : {claim(var(1), rhs), claim(factor, mul(z, var(0), var(1)))}) {
            CPPL_CHECK(!k::check(context, mutation, evidence->proof, k::CoreLimits{}).has_value());
            CPPL_CHECK(refused(mutation));
        }
    }
}

// SPEC: CXXTYPE-005, ARITH-003. The alternative for zero is necessary.
// The same reasoning is invalid for modular multiplication.
CPPL_TEST(integer_fixed_products_retain_the_zero_alternative) {
    constexpr auto z = k::kMathInteger;
    const auto fixed = k::Proposition::equality(k::Type{z}, var(0), mul(z, var(1), var(0)));
    const auto unit = k::Proposition::equality(k::Type{z}, var(1), lit(z, 1));
    const auto zero = k::Proposition::equality(k::Type{z}, var(0), lit(z, 0));
    const auto goal = over_two(z, {fixed}, k::Proposition::disjunction(unit, zero));
    const auto missing = over_two(z, {fixed}, unit);
    const k::Context context;
    const auto evidence = cppl::automation::propose(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(!k::check(context, missing, evidence->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(refused(missing));
    const auto even = mul(kU32, var(1), lit(kU32, 2));
    const auto wrapped = k::Proposition::equality(k::Type{kU32}, even, mul(kU32, lit(kU32, 2), var(0)));
    CPPL_CHECK(refused(over_two(kU32, {wrapped}, k::Proposition::equality(k::Type{kU32}, var(1), var(0)))));
}

// SPEC: CXXTYPE-005, PROOF-002. In either orientation the zero
// product can force the other operand to vanish, never both.
CPPL_TEST(integer_zero_products_cancel_only_the_nonzero_operand) {
    constexpr auto z = k::kMathInteger;
    const auto zero = lit(z, 0);
    const auto product = k::Proposition::equality(k::Type{z}, mul(z, var(0), var(1)), zero);
    const auto left = k::Proposition::equality(k::Type{z}, var(0), zero);
    const auto right = k::Proposition::equality(k::Type{z}, var(1), zero);
    CPPL_CHECK(proven(over_two(z, {product}, k::Proposition::disjunction(right, left))));
    CPPL_CHECK(refused(over_two(z, {product}, k::Proposition::conjunction(left, right))));
    for (const bool reverse : {false, true}) {
        const auto guard = k::predicate(k::Term::primitive(k::PrimOp::Equal, z, {var(reverse ? 1 : 0), zero}), false);
        CPPL_CHECK(proven(over_two(z, {product, guard}, reverse ? left : right)));
        CPPL_CHECK(refused(over_two(z, {product, guard}, reverse ? right : left)));
    }
}

// SPEC: CXXTYPE-011, INDUCT-001. A nonnegative dividend is d*q+r
// with 0 <= r < d. At the excluded endpoint r=d, both results change.
CPPL_TEST(integer_division_uses_strict_remainder_bounds) {
    constexpr auto z = k::kMathInteger;
    const k::Type type{z};
    const k::Context context;
    const auto zero = lit(z, 0);
    const auto one = lit(z, 1);
    const auto d = var(1);
    const auto r = var(0);
    const auto x = k::Term::primitive(k::PrimOp::AddWrap, z, {mul(z, d, var(2)), r});
    for (const bool quotient : {false, true}) {
        const auto result = k::Term::primitive(quotient ? k::PrimOp::Quotient : k::PrimOp::Remainder, z, {x, d});
        const auto claim = [&](const k::Term& bound) {
            return k::Proposition::for_all(type,
                                           over_two(z, {le(z, zero, x), le(z, zero, r), le(z, one, d), le(z, bound, d)},
                                                    k::Proposition::equality(type, result, quotient ? var(2) : r)));
        };
        const auto goal = claim(k::Term::primitive(k::PrimOp::AddWrap, z, {r, one}));
        const auto evidence = cppl::automation::propose(context, goal);
        CPPL_CHECK(evidence.has_value());
        CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
        CPPL_CHECK(!k::check(context, claim(r), evidence->proof, k::CoreLimits{}).has_value());
        CPPL_CHECK(refused(claim(r)));
    }
}

// SPEC: CXXTYPE-011. The order changes with the divisor's sign.
// Truncation toward zero also rules out rounding negative inputs down.
CPPL_TEST(integer_quotient_order_checks_divisor_and_dividend_signs) {
    constexpr auto z = k::kMathInteger;
    const k::Type type{z};
    const auto zero = lit(z, 0);
    const auto one = lit(z, 1);
    const auto divide = [&](const k::Term& x) {
        return k::Term::primitive(k::PrimOp::Quotient, z, {x, var(0)});
    };
    const auto order = [&](const k::Proposition& sign) {
        return k::Proposition::for_all(type, over_two(z, {sign, le(z, zero, var(2)), le(z, var(2), var(1))},
                                                      le(z, divide(var(2)), divide(var(1)))));
    };
    const auto positive = le(z, one, var(0));
    CPPL_CHECK(proven(order(positive)));
    CPPL_CHECK(refused(order(le(z, var(0), lit(z, -1)))));
    const auto product = mul(z, divide(var(1)), var(0));
    CPPL_CHECK(proven(over_two(z, {positive, le(z, zero, var(1))}, le(z, product, var(1)))));
    CPPL_CHECK(refused(over_two(z, {positive}, le(z, product, var(1)))));
}

// SPEC: CXXTYPE-011, EQ-007. The total core includes zero. Negating
// just the dividend changes the sign, negating just the divisor preserves it.
CPPL_TEST(signed_remainders_track_both_operand_signs) {
    constexpr auto z = k::kMathInteger;
    const auto x = var(1);
    const auto divisor = var(0);
    const auto negative = [&](const k::Term& t) {
        return d::minus(z, lit(z, 0), t);
    };
    const auto rem = [&](const k::Term& a, const k::Term& b) {
        return k::Term::primitive(k::PrimOp::Remainder, z, {a, b});
    };
    const auto r = rem(x, divisor);
    const k::Context context;
    for (const bool flip_x : {true, false}) {
        for (const bool flip_d : {true, false}) {
            if (!flip_x && !flip_d)
                continue;
            const auto lhs = rem(flip_x ? negative(x) : x, flip_d ? negative(divisor) : divisor);
            const auto claim = [&](bool reverse) {
                return over_two(z, {}, k::Proposition::equality(k::Type{z}, lhs, reverse ? negative(r) : r));
            };
            const auto goal = claim(flip_x);
            const auto evidence = cppl::automation::propose(context, goal);
            CPPL_CHECK(evidence.has_value());
            CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
            const auto changed = claim(!flip_x);
            CPPL_CHECK(!k::check(context, changed, evidence->proof, k::CoreLimits{}).has_value());
            CPPL_CHECK(refused(changed));
        }
    }
}

// SPEC: CXXTYPE-011, EQ-007. Congruent values have the same remainder
// when they are on the same side of zero. Truncation permits different
// results if the sum and the reduced sum have opposite signs.
CPPL_TEST(integer_remainder_congruence_preserves_sign_and_both_operands) {
    constexpr auto z = k::kMathInteger;
    const k::Type type{z};
    const auto d = var(0);
    const auto x = var(2);
    const auto y = var(1);
    const auto rem = [&](const k::Term& value) {
        return k::Term::primitive(k::PrimOp::Remainder, z, {value, d});
    };
    const k::Context context;
    for (const auto op : {k::PrimOp::AddWrap, k::PrimOp::MulWrap}) {
        const auto combined = [&](const k::Term& a, const k::Term& b) {
            return rem(k::Term::primitive(op, z, {a, b}));
        };
        const auto claim = [&](const k::Term& lower, const k::Term& rhs) {
            return k::Proposition::for_all(
                type, over_two(z, {le(z, lower, x), le(z, lit(z, 0), y), le(z, lit(z, 1), d)},
                               k::Proposition::equality(type, combined(x, y), combined(rem(x), rem(rhs)))));
        };
        const auto goal = claim(lit(z, 0), y);
        const auto evidence = cppl::automation::propose(context, goal);
        CPPL_CHECK(evidence.has_value());
        CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
        const auto changed = op == k::PrimOp::AddWrap ? claim(lit(z, -4), y) : claim(lit(z, 0), x);
        CPPL_CHECK(!k::check(context, changed, evidence->proof, k::CoreLimits{}).has_value());
        CPPL_CHECK(refused(changed));
    }
}

// SPEC: CXXTYPE-011, FORALL-001. Both endpoints hide nested
// divisions. Dropping exactness of x/d invalidates the equation.
CPPL_TEST(quotient_of_a_remainder_requires_exact_divisor_reduction) {
    constexpr auto z = k::kMathInteger;
    const k::Type type{z};
    const auto n = var(2);
    const auto x = var(1);
    const auto d = var(0);
    const auto one = lit(z, 1);
    const auto quotient = [&](const k::Term& t) {
        return k::Term::primitive(k::PrimOp::Quotient, z, {t, d});
    };
    const auto rem = [&](const k::Term& a, const k::Term& b) {
        return k::Term::primitive(k::PrimOp::Remainder, z, {a, b});
    };
    const auto result = k::Proposition::equality(type, quotient(rem(n, x)), rem(quotient(n), quotient(x)));
    std::vector premises{le(z, lit(z, 0), n), le(z, one, d), le(z, one, x), le(z, one, quotient(x))};
    const auto missing = k::Proposition::for_all(type, over_two(z, premises, result));
    premises.push_back(k::Proposition::equality(type, rem(x, d), lit(z, 0)));
    const auto goal = k::Proposition::for_all(type, over_two(z, premises, result));
    const k::Context context;
    const auto evidence = cppl::automation::propose(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(!k::check(context, missing, evidence->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(refused(missing));
}

// SPEC: EQ-007, CXXTYPE-011. A chain d | x | y permits a
// reduction through x. The first exact division is essential even
// if the remainder of y by x is zero.
CPPL_TEST(exact_divisions_compose_only_with_the_required_remainders) {
    constexpr auto z = k::kMathInteger;
    const k::Type type{z};
    const auto zero = lit(z, 0);
    const auto one = lit(z, 1);
    const auto d = var(0);
    const auto x = var(1);
    const auto y = var(2);
    const auto rem = [&](const k::Term& n, const k::Term& m) {
        return k::Term::primitive(k::PrimOp::Remainder, z, {n, m});
    };
    for (const bool exact : {false, true}) {
        const auto claim = [&](const k::Term& r) {
            std::vector premises{le(z, one, d), le(z, one, x), le(z, zero, y),
                                 k::Proposition::equality(type, rem(x, d), r)};
            if (exact)
                premises.push_back(k::Proposition::equality(type, rem(y, x), zero));
            const auto result = k::Proposition::equality(type, rem(y, d), exact ? zero : rem(rem(y, x), d));
            return k::Proposition::for_all(type, over_two(z, std::move(premises), result));
        };
        const k::Context context;
        const auto goal = claim(zero);
        const auto evidence = cppl::automation::propose(context, goal);
        CPPL_CHECK(evidence.has_value());
        CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
        const auto wrong = claim(one);
        CPPL_CHECK(!k::check(context, wrong, evidence->proof, k::CoreLimits{}).has_value());
        CPPL_CHECK(refused(wrong));
    }
}

// SPEC: CXXTYPE-011. For positive integers, mutual divisibility
// bounds each by the other. A single direction is insufficient.
CPPL_TEST(mutual_divisibility_requires_both_exact_divisions) {
    constexpr auto z = k::kMathInteger;
    const k::Type type{z};
    const auto one = lit(z, 1);
    const auto divides = [&](const k::Term& n, const k::Term& m) {
        return k::Proposition::equality(type, k::Term::primitive(k::PrimOp::Remainder, z, {n, m}), lit(z, 0));
    };
    const auto result = k::Proposition::equality(type, var(0), var(1));
    std::vector premises{le(z, one, var(0)), le(z, one, var(1)), divides(var(0), var(1))};
    const auto missing = over_two(z, premises, result);
    premises.push_back(divides(var(1), var(0)));
    const k::Context context;
    const auto goal = over_two(z, premises, result);
    const auto evidence = cppl::automation::propose(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(!k::check(context, missing, evidence->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(refused(missing));
}

// SPEC: EQ-007, CXXTYPE-011. The residue modulo d*p has
// quotient (n/d)%p when divided by d. Changing the outer
// modulus to d*(p+1) invalidates the first reconstruction.
CPPL_TEST(quotient_of_a_remainder_checks_the_outer_modulus) {
    constexpr auto z = k::kMathInteger;
    const k::Type type{z};
    const auto n = var(2);
    const auto d = var(1);
    const auto p = var(0);
    const auto one = lit(z, 1);
    const auto quotient = [&](const k::Term& x) {
        return k::Term::primitive(k::PrimOp::Quotient, z, {x, d});
    };
    const auto claim = [&](const k::Term& factor) {
        const auto residual = k::Term::primitive(k::PrimOp::Remainder, z, {quotient(n), p});
        const auto reduced = k::Term::primitive(k::PrimOp::Remainder, z, {n, mul(z, d, factor)});
        const auto result = k::Proposition::equality(type, residual, quotient(reduced));
        return k::Proposition::for_all(type, over_two(z, {le(z, lit(z, 0), n), le(z, one, d), le(z, one, p)}, result));
    };
    const k::Context context;
    const auto goal = claim(p);
    const auto evidence = cppl::automation::propose(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
    const auto changed = claim(k::Term::primitive(k::PrimOp::AddWrap, z, {p, one}));
    CPPL_CHECK(!k::check(context, changed, evidence->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(refused(changed));
}

// SPEC: CXXTYPE-011, EQ-007. Scaling a reconstruction scales the
// remainder as well. A further offset has to fit below the scale.
CPPL_TEST(scaled_integer_division_bounds_the_offset_strictly) {
    constexpr auto z = k::kMathInteger;
    const k::Type type{z};
    const k::Context context;
    const auto x = var(3);
    const auto d = var(2);
    const auto c = var(1);
    const auto r = var(0);
    const auto add = [](const k::Term& a, const k::Term& b) {
        return k::Term::primitive(k::PrimOp::AddWrap, k::kMathInteger, {a, b});
    };
    const auto rem = [](const k::Term& a, const k::Term& b) {
        return k::Term::primitive(k::PrimOp::Remainder, k::kMathInteger, {a, b});
    };
    const auto result =
        k::Proposition::equality(type, rem(add(mul(z, c, x), r), mul(z, c, d)), add(mul(z, c, rem(x, d)), r));
    const auto claim = [&](const k::Term& limit) {
        auto body = over_two(
            z, {le(z, lit(z, 0), x), le(z, lit(z, 1), d), le(z, lit(z, 1), c), le(z, lit(z, 0), r), le(z, limit, c)},
            result);
        return k::Proposition::for_all(type, k::Proposition::for_all(type, std::move(body)));
    };
    const auto goal = claim(add(r, lit(z, 1)));
    auto evidence = cppl::automation::propose(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(!k::check(context, claim(r), evidence->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(refused(claim(r)));
}

// SPEC: CXXTYPE-011. The two positive divisors multiply. Reusing the
// first divisor for the second must invalidate the same evidence.
CPPL_TEST(nested_integer_quotients_prove_the_intermediate_sign) {
    constexpr auto z = k::kMathInteger;
    const k::Type type{z};
    const auto divide = [](const k::Term& x, const k::Term& d) {
        return k::Term::primitive(k::PrimOp::Quotient, k::kMathInteger, {x, d});
    };
    const auto claim = [&](const k::Term& d) {
        const auto lhs = divide(divide(var(2), var(1)), var(0));
        const auto rhs = divide(var(2), mul(z, var(1), d));
        return k::Proposition::for_all(
            type, over_two(z, {le(z, lit(z, 0), var(2)), le(z, lit(z, 1), var(1)), le(z, lit(z, 1), var(0))},
                           k::Proposition::equality(type, lhs, rhs)));
    };
    CPPL_CHECK(proven(claim(var(0))));
    CPPL_CHECK(refused(claim(var(1))));
}

// SPEC: CXXTYPE-005, PROOF-002. Removing the sign guard admits
// the second unit of the integer ring, since (-1)*(-1) = 1.
CPPL_TEST(positive_integer_products_require_a_sign_before_bounding_factors) {
    constexpr auto z = k::kMathInteger;
    const k::Type type{z};
    const auto one = lit(z, 1);
    const auto unit = k::Proposition::equality(type, mul(z, var(0), var(1)), one);
    const auto factors = k::Proposition::conjunction(k::Proposition::equality(type, var(0), one),
                                                     k::Proposition::equality(type, var(1), one));
    CPPL_CHECK(proven(over_two(z, {unit, le(z, lit(z, 0), var(0))}, factors)));
    CPPL_CHECK(refused(over_two(z, {unit}, factors)));
    CPPL_CHECK(refused(over_two(z, {le(z, one, mul(z, var(0), var(1)))}, factors)));
}

// SPEC: CXXTYPE-011. A decomposition does not have to mention /
// or %. If the first offset can reach d, the coefficients may differ.
CPPL_TEST(integer_decompositions_have_unique_coefficients_and_offsets) {
    constexpr auto z = k::kMathInteger;
    const k::Type type{z};
    const auto d = var(4);
    const auto sum = [&](const k::Term& q, const k::Term& r) {
        return k::Term::primitive(k::PrimOp::AddWrap, z, {mul(z, q, d), r});
    };
    const auto equal = k::Proposition::equality(type, sum(var(3), var(1)), sum(var(2), var(0)));
    const auto result = k::Proposition::conjunction(k::Proposition::equality(type, var(3), var(2)),
                                                    k::Proposition::equality(type, var(1), var(0)));
    const auto claim = [&](const k::Term& first_limit) {
        const auto limit = d::minus(z, d, lit(z, 1));
        auto body = over_two(z,
                             {le(z, lit(z, 0), var(1)), le(z, var(1), first_limit), le(z, lit(z, 0), var(0)),
                              le(z, var(0), limit), equal},
                             result);
        for (int i = 0; i < 3; ++i)
            body = k::Proposition::for_all(type, std::move(body));
        return body;
    };
    CPPL_CHECK(proven(claim(d::minus(z, d, lit(z, 1)))));
    CPPL_CHECK(refused(claim(d)));
}

// SPEC: CXXTYPE-012, EQ-007. Conversion of an exact integer to
// itself is provable even under a product. Narrowing is different.
CPPL_TEST(integer_conversion_under_products_preserves_the_operand_type) {
    constexpr auto z = k::kMathInteger;
    const auto claim = [&](const k::Term& y) {
        return over_two(z, {},
                        k::Proposition::equality(k::Type{z}, d::converted(z, mul(z, var(0), var(1))),
                                                 mul(z, d::converted(z, var(0)), d::converted(z, y))));
    };
    CPPL_CHECK(proven(claim(var(1))));
    CPPL_CHECK(refused(claim(d::converted(kI8, var(1)))));
}

// SPEC: CXXTYPE-011, ARITH-002. The Boolean comparison is promoted
// to int on both sides. A strict comparison omits the equality case.
CPPL_TEST(promoted_comparisons_are_proved_from_quotient_order) {
    constexpr auto z = k::kMathInteger;
    const auto quotient = k::Term::primitive(k::PrimOp::Quotient, z, {var(1), var(0)});
    const auto flag = [](k::PrimOp op, const k::Term& x, const k::Term& y) {
        return d::converted(kI32, k::Term::primitive(op, k::kMathInteger, {x, y}));
    };
    const auto claim = [&](k::PrimOp op) {
        const auto goal = k::Proposition::equality(k::Type{kI32}, flag(k::PrimOp::LessEqual, var(2), quotient),
                                                   flag(op, mul(z, var(2), var(0)), var(1)));
        return k::Proposition::for_all(k::Type{z},
                                       over_two(z, {le(z, lit(z, 0), var(1)), le(z, lit(z, 1), var(0))}, goal));
    };
    CPPL_CHECK(proven(claim(k::PrimOp::LessEqual)));
    CPPL_CHECK(refused(claim(k::PrimOp::Less)));
}

// SPEC: EQ-007, CXXTYPE-011. The proof for a promoted comparison
// must establish its Boolean value on both branches. An equality of
// the compared integers has a different type.
CPPL_TEST(promoted_divisibility_comparisons_require_checked_boolean_evidence) {
    constexpr auto z = k::kMathInteger;
    const auto zero = lit(z, 0);
    const auto rem = [&](const k::Term& x) {
        return k::Term::primitive(k::PrimOp::Remainder, z, {x, var(0)});
    };
    const auto flag = [&](const k::Term& x) {
        return d::converted(kI32, k::Term::primitive(k::PrimOp::Equal, z, {rem(x), zero}));
    };
    const auto sum = k::Term::primitive(k::PrimOp::AddWrap, z, {var(2), var(1)});
    const auto result = k::Proposition::equality(k::Type{kI32}, flag(sum), flag(var(1)));
    const auto claim = [&](const k::Term& r) {
        return k::Proposition::for_all(k::Type{z},
                                       over_two(z,
                                                {le(z, zero, var(2)), le(z, zero, var(1)), le(z, lit(z, 1), var(0)),
                                                 k::Proposition::equality(k::Type{z}, rem(var(2)), r)},
                                                result));
    };
    const k::Context context;
    const auto goal = claim(zero);
    auto evidence = cppl::automation::propose(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
    const auto wrong = claim(lit(z, 1));
    CPPL_CHECK(!k::check(context, wrong, evidence->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(refused(wrong));
}

CPPL_TEST(square_of_either_sign_is_not_negative) {
    const k::Proposition goal = k::Proposition::for_all(
        k::Type{kI32},
        k::Proposition::implication(le(kI32, lit(kI32, -1000), var(0)),
                                    k::Proposition::implication(le(kI32, var(0), lit(kI32, 1000)),
                                                                le(kI32, lit(kI32, 0), mul(kI32, var(0), var(0))))));
    CPPL_CHECK(proven(goal));
}

CPPL_TEST(square_is_not_shown_positive) {
    const k::Proposition goal = k::Proposition::for_all(
        k::Type{kI32},
        k::Proposition::implication(le(kI32, lit(kI32, -1000), var(0)),
                                    k::Proposition::implication(le(kI32, var(0), lit(kI32, 1000)),
                                                                le(kI32, lit(kI32, 1), mul(kI32, var(0), var(0))))));
    CPPL_CHECK(refused(goal));
}

// SPEC: ARITH-006
CPPL_TEST(signed_product_of_bounded_values_fits) {
    const auto fits = k::Proposition::equality(
        k::Type{k::kBoolean}, k::Term::primitive(k::PrimOp::MulFits, kI32, {var(1), var(0)}), lit(k::kBoolean, 1));
    CPPL_CHECK(proven(over_two(kI32, both_within(kI32, -100, 100), fits)));
    CPPL_CHECK(refused(over_two(kI32, both_within(kI32, -100000, 100000), fits)));
}

CPPL_TEST(monotone_lemma_is_accepted_by_the_kernel) {
    const k::Context context;
    cppl::automation::Refuter refuter(context);
    d::Lemmas lemmas(refuter);
    const d::Lemma* lemma = lemmas.monotone(d::Monotone{kI32, -100, 100, 200});
    CPPL_CHECK(lemma != nullptr);
    CPPL_CHECK(k::check(context, lemma->statement, lemma->proof, k::CoreLimits{}).has_value());
}

// Every product of a count up to 2 and a value up to 100 must be a value of an
// 8-bit signed type; 2 * 100 is not, so no lemma is offered.
CPPL_TEST(lemma_whose_products_could_wrap_is_not_built) {
    const k::Context context;
    cppl::automation::Refuter refuter(context);
    d::Lemmas lemmas(refuter);
    CPPL_CHECK(lemmas.monotone(d::Monotone{kI8, 0, 100, 2}) == nullptr);
    CPPL_CHECK(lemmas.monotone(d::Monotone{kI8, 0, 60, 2}) != nullptr);
    CPPL_CHECK(lemmas.rectangle(d::Rectangle{kI8, 0, 12, 0, 12}) == nullptr);
}

CPPL_TEST(lemma_statement_with_another_lemmas_proof_is_refused) {
    const k::Context context;
    cppl::automation::Refuter refuter(context);
    d::Lemmas lemmas(refuter);
    const d::Lemma* narrow = lemmas.rectangle(d::Rectangle{kU32, 0, 9, 0, 9});
    const d::Lemma* wide = lemmas.rectangle(d::Rectangle{kU32, 0, 10, 0, 10});
    // A failed check ends the test, so neither is dereferenced when null.
    CPPL_CHECK(narrow != nullptr);
    CPPL_CHECK(wide != nullptr);
    CPPL_CHECK(k::check(context, narrow->statement, narrow->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(!k::check(context, narrow->statement, wide->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(!k::check(context, wide->statement, narrow->proof, k::CoreLimits{}).has_value());
}

// `x + y <= 7` needs both sides of `x <= 3 && y <= 4`: the proof of the
// conjunction stands in the step once, and the kernel accepts the step.
CPPL_TEST(a_step_that_uses_two_sides_holds_their_proof_once) {
    const k::Context context;
    cppl::automation::Refuter refuter(context);
    const std::vector<k::Type> binders{k::Type{kU32}, k::Type{kU32}};
    const k::Proposition both =
        k::Proposition::conjunction(le(kU32, var(1), lit(kU32, 3)), le(kU32, var(0), lit(kU32, 4)));
    k::ProofTerm proof = k::ProofTerm::hypothesis(k::HypothesisIndex{0});
    for (int doubled = 0; doubled < 8; ++doubled) {
        proof = k::ProofTerm::conjunction_elimination(k::Proposition::conjunction(both, both),
                                                      k::ProofTerm::conjunction_introduction(proof, proof), false);
    }
    const std::size_t size = cppl::automation::evidence_size(proof, cppl::automation::kMaxStepEvidence);
    std::vector<d::Known> facts;
    d::split(both, proof, facts);
    const k::Term sum = k::Term::primitive(k::PrimOp::AddWrap, kU32, {var(1), var(0)});
    const auto step = d::linear(refuter, binders, facts, le(kU32, sum, lit(kU32, 7)));
    CPPL_CHECK(step.has_value());
    const std::size_t whole = cppl::automation::evidence_size(*step, cppl::automation::kMaxStepEvidence);
    CPPL_CHECK(whole > size);
    CPPL_CHECK(whole < size + (size / 2));
    const k::Proposition goal = over_two(kU32, {both}, le(kU32, sum, lit(kU32, 7)));
    const k::ProofTerm closed = k::ProofTerm::forall_introduction(
        k::Type{kU32},
        k::ProofTerm::forall_introduction(k::Type{kU32}, k::ProofTerm::implication_introduction(both, *step)));
    CPPL_CHECK(k::check(context, goal, closed, k::CoreLimits{}).has_value());
    CPPL_CHECK(!d::linear(refuter, binders, facts, le(kU32, sum, lit(kU32, 6))).has_value());
}
