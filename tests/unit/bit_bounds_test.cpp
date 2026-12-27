// The bitwise bounds search proposes; the kernel decides (bit_bounds.hpp).
// `a & b`, `a | b` and `a ^ b` of two unknowns, as the lowering states them
// (compiler/obligations/src/bits.cpp), are related to their operands by facts
// the kernel proves, at every width and either signedness: `a & b` is at most
// each operand, `a | b` at least each and at most their sum, `a ^ b` at most
// `a | b`, and the last two below a power of two both operands are below, where
// an operand may itself be such an operator. A bound one past what holds gets
// no evidence the kernel accepts (SPEC.md ARITH-005, ARITH-006; KERNEL.md 12).

#include "bit_bounds_detail.hpp"
#include "bits.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"
#include "nonlinear_detail.hpp"

#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

namespace {

namespace k = cppl::kernel;
namespace bits = cppl::obligations::detail;

k::Term var(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

k::Term apply(k::PrimOp op, const k::IntType& type, k::Term lhs, k::Term rhs) {
    return k::Term::primitive(op, type, {std::move(lhs), std::move(rhs)});
}

// `lhs R rhs` at `type`, stated as the comparison holding.
k::Proposition holds(k::PrimOp relation, const k::IntType& type, k::Term lhs, k::Term rhs) {
    return k::predicate(apply(relation, type, std::move(lhs), std::move(rhs)), true);
}

// forall a b : T. goal, with a as #1 and b as #0.
k::Proposition over_two(const k::IntType& type, k::Proposition goal) {
    return k::Proposition::for_all(k::Type{type}, k::Proposition::for_all(k::Type{type}, std::move(goal)));
}

// forall a b c : T. goal, with a as #2, b as #1 and c as #0.
k::Proposition over_three(const k::IntType& type, k::Proposition goal) {
    return k::Proposition::for_all(k::Type{type}, over_two(type, std::move(goal)));
}

k::Term operation(bits::BitOperation operation, const k::IntType& type) {
    return bits::bitwise(operation, type, var(1), var(0));
}

// The operator of three operands, as `a op b op c` is read.
k::Term of_three(bits::BitOperation operation, const k::IntType& type) {
    return bits::bitwise(operation, type, bits::bitwise(operation, type, var(2), var(1)), var(0));
}

bool proven(const k::Proposition& goal) {
    static const k::Context context;
    const auto evidence = cppl::automation::propose(context, goal);
    return evidence.has_value() && k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value();
}

k::Proposition at_most(const k::IntType& type, k::Term lhs, k::Term rhs) {
    return holds(k::PrimOp::LessEqual, type, std::move(lhs), std::move(rhs));
}

k::Term literal(const k::IntType& type, std::int64_t value) {
    return k::Term::literal(type, value);
}

k::Proposition given(k::Proposition premise, k::Proposition conclusion) {
    return k::Proposition::implication(std::move(premise), std::move(conclusion));
}

constexpr k::IntType kU8{8, k::Signedness::Unsigned};
constexpr k::IntType kU32{32, k::Signedness::Unsigned};
constexpr k::IntType kU64{64, k::Signedness::Unsigned};
constexpr k::IntType kI32{32, k::Signedness::Signed};

} // namespace

// SPEC: ARITH-005. The count used to specialize a second selection must
// follow from the leaf. Reusing the evidence at a different sum fails.
CPPL_TEST(complementary_shift_counts_need_the_exact_sum) {
    const k::Context context;
    const auto shifted = [](const k::Term& value, const k::Term& count) {
        return bits::shifted(true, true, kU64, value, kU64, count);
    };
    const auto result = shifted(shifted(var(2), var(1)), var(0));
    const auto sum = apply(k::PrimOp::AddWrap, kU64, var(1), var(0));
    const auto last = literal(kU64, 63);
    const auto goal = [&](int total) {
        const auto conclusion = k::Proposition::equality(k::Type{kU64}, result, shifted(var(2), last));
        const auto exact = k::Proposition::equality(k::Type{kU64}, sum, literal(kU64, total));
        return over_three(
            kU64, given(at_most(kU64, var(1), last), given(at_most(kU64, var(0), last), given(exact, conclusion))));
    };
    const auto evidence = cppl::automation::propose(context, goal(63));
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(k::check(context, goal(63), evidence->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(!k::check(context, goal(62), evidence->proof, k::CoreLimits{}).has_value());
    CPPL_CHECK(!proven(goal(62)));
}

CPPL_TEST(conjunction_is_at_most_each_operand) {
    for (const k::IntType& type : {kU8, kU32, kU64}) {
        const k::Term both = operation(bits::BitOperation::And, type);
        CPPL_CHECK(proven(over_two(type, at_most(type, both, var(1)))));
        CPPL_CHECK(proven(over_two(type, at_most(type, both, var(0)))));
    }
}

CPPL_TEST(shared_bit_bounds_still_require_the_second_comparison) {
    const auto both = operation(bits::BitOperation::And, kU32);
    const auto left = at_most(kU32, both, var(1));
    const auto goal = over_two(kU32, k::Proposition::conjunction(left, at_most(kU32, both, var(0))));
    const k::Context context;
    const auto evidence = cppl::automation::propose(context, goal);
    CPPL_CHECK(evidence.has_value());
    if (evidence) {
        CPPL_CHECK(k::check(context, goal, evidence->proof, k::CoreLimits{}).has_value());
        const auto* first = std::get_if<k::ForallIntroduction>(&evidence->proof.node);
        const auto* second = first == nullptr ? nullptr : std::get_if<k::ForallIntroduction>(&first->body->node);
        CPPL_CHECK(second != nullptr);
        if (second != nullptr) {
            CPPL_CHECK(std::holds_alternative<k::ImplicationElimination>(second->body->node));
        }
    }
    const auto wrong = over_two(kU32, k::Proposition::conjunction(left, at_most(kU32, var(0), both)));
    CPPL_CHECK(!proven(wrong));
}

CPPL_TEST(shared_disjunction_bounds_need_the_last_comparison_and_its_premise) {
    const auto either = of_three(bits::BitOperation::Or, kU8);
    const auto limit = literal(kU8, 15);
    const auto goal = [&](int last, int bound) {
        const auto lower = [&](std::uint32_t index) {
            return holds(k::PrimOp::GreaterEqual, kU8, either, var(index));
        };
        const auto claims = k::Proposition::conjunction(
            k::Proposition::conjunction(lower(2), lower(1)),
            k::Proposition::conjunction(lower(0), at_most(kU8, either, literal(kU8, bound))));
        return over_three(
            kU8, given(at_most(kU8, var(2), limit),
                       given(at_most(kU8, var(1), limit), given(at_most(kU8, var(0), literal(kU8, last)), claims))));
    };
    const k::Context context;
    const auto evidence = cppl::automation::propose(context, goal(15, 15));
    CPPL_CHECK(evidence.has_value());
    if (evidence) {
        CPPL_CHECK(k::check(context, goal(15, 15), evidence->proof, k::CoreLimits{}).has_value());
        CPPL_CHECK(!k::check(context, goal(16, 15), evidence->proof, k::CoreLimits{}).has_value());
        CPPL_CHECK(!k::check(context, goal(15, 14), evidence->proof, k::CoreLimits{}).has_value());
    }
    CPPL_CHECK(!proven(goal(16, 15)));
    CPPL_CHECK(!proven(goal(15, 14)));
}

CPPL_TEST(evicting_bit_lemmas_preserves_their_evidence) {
    using cppl::automation::detail::bit_bounds::bounds_lemma;
    auto first = bounds_lemma(kU8, 8);
    CPPL_CHECK(first != nullptr);
    if (!first) {
        return;
    }
    const cppl::automation::detail::Lemma expected = *first;
    std::weak_ptr lifetime(first);
    first.reset();
    CPPL_CHECK(!lifetime.expired());
    for (std::uint16_t set = 1; set <= 7; ++set) {
        CPPL_CHECK(bounds_lemma(kU8, set) != nullptr);
    }
    CPPL_CHECK(lifetime.expired());
    const auto rebuilt = bounds_lemma(kU8, 8);
    CPPL_CHECK(rebuilt != nullptr);
    if (rebuilt) {
        CPPL_CHECK(rebuilt->statement == expected.statement);
        CPPL_CHECK(rebuilt->proof == expected.proof);
    }
}

CPPL_TEST(disjunction_is_at_least_each_operand_and_exclusion_at_most_it) {
    for (const k::IntType& type : {kU8, kU32}) {
        const k::Term either = operation(bits::BitOperation::Or, type);
        const k::Term exclusive = operation(bits::BitOperation::Xor, type);
        CPPL_CHECK(proven(over_two(type, at_most(type, var(1), either))));
        CPPL_CHECK(proven(over_two(type, at_most(type, var(0), either))));
        CPPL_CHECK(proven(over_two(type, at_most(type, exclusive, either))));
        CPPL_CHECK(proven(over_two(type, at_most(type, operation(bits::BitOperation::And, type), either))));
    }
}

// `a | b <= a + b` holds where `a + b` does not wrap, and only there.
CPPL_TEST(disjunction_is_at_most_the_sum_where_the_sum_fits) {
    const k::Term either = operation(bits::BitOperation::Or, kU32);
    const k::Term sum = apply(k::PrimOp::AddWrap, kU32, var(1), var(0));
    const k::Term bound = literal(kU32, 1000);
    CPPL_CHECK(proven(over_two(
        kU32, given(at_most(kU32, var(1), bound), given(at_most(kU32, var(0), bound), at_most(kU32, either, sum))))));
    CPPL_CHECK(!proven(over_two(kU32, at_most(kU32, either, sum))));
}

// Where both operands are below a power of two, so are `a | b` and `a ^ b`, and
// no less is: 2^n - 1 is `a | b` of itself and 0.
CPPL_TEST(disjunction_is_below_a_power_of_two_both_operands_are_below) {
    const std::pair<k::IntType, std::int64_t> cases[] = {{kU8, 15}, {kU32, 1}, {kU32, 255}, {kU64, 65535}};
    for (const auto& [type, greatest] : cases) {
        const k::Term either = operation(bits::BitOperation::Or, type);
        const k::Term exclusive = operation(bits::BitOperation::Xor, type);
        const k::Term bound = literal(type, greatest);
        const auto bounded = [&](k::Proposition goal) {
            return over_two(type,
                            given(at_most(type, var(1), bound), given(at_most(type, var(0), bound), std::move(goal))));
        };
        CPPL_CHECK(proven(bounded(at_most(type, either, bound))));
        CPPL_CHECK(proven(bounded(at_most(type, exclusive, bound))));
        CPPL_CHECK(!proven(bounded(at_most(type, exclusive, literal(type, greatest - 1)))));
        CPPL_CHECK(!proven(over_two(type, given(at_most(type, var(1), bound), at_most(type, exclusive, bound)))));
        CPPL_CHECK(!proven(bounded(at_most(type, either, literal(type, greatest - 1)))));
        CPPL_CHECK(!proven(over_two(type, given(at_most(type, var(1), bound), at_most(type, either, bound)))));
    }
}

CPPL_TEST(an_operand_that_is_itself_an_operator_is_bounded_as_an_unknown) {
    for (const k::IntType& type : {kU8, kU32}) {
        const k::Term both = of_three(bits::BitOperation::And, type);
        const k::Term either = of_three(bits::BitOperation::Or, type);
        for (const std::uint32_t operand : {0U, 1U, 2U}) {
            CPPL_CHECK(proven(over_three(type, at_most(type, both, var(operand)))));
            CPPL_CHECK(proven(over_three(type, at_most(type, var(operand), either))));
        }
    }
    const k::Term both = of_three(bits::BitOperation::And, kU8);
    const k::Term either = of_three(bits::BitOperation::Or, kU8);
    CPPL_CHECK(!proven(over_three(kU8, at_most(kU8, apply(k::PrimOp::AddWrap, kU8, both, literal(kU8, 1)), var(2)))));
    CPPL_CHECK(!proven(over_three(kU8, at_most(kU8, either, var(2)))));
}

// A signed operand's bits are its two's-complement representation, so the
// bounds hold of operands that are not negative.
CPPL_TEST(signed_operands_not_negative_are_bounded) {
    const k::Term both = operation(bits::BitOperation::And, kI32);
    const k::Term zero = literal(kI32, 0);
    CPPL_CHECK(proven(over_two(
        kI32, given(at_most(kI32, zero, var(1)), given(at_most(kI32, zero, var(0)), at_most(kI32, both, var(1)))))));
    CPPL_CHECK(!proven(over_two(kI32, at_most(kI32, both, var(1)))));
}

CPPL_TEST(a_bound_one_past_gets_no_evidence) {
    for (const k::IntType& type : {kU8, kU32}) {
        const k::Term both = operation(bits::BitOperation::And, type);
        const k::Term either = operation(bits::BitOperation::Or, type);
        const k::Term one = literal(type, 1);
        CPPL_CHECK(!proven(over_two(type, at_most(type, apply(k::PrimOp::AddWrap, type, both, one), var(1)))));
        CPPL_CHECK(!proven(over_two(type, at_most(type, either, var(1)))));
        CPPL_CHECK(!proven(over_two(type, at_most(type, operation(bits::BitOperation::Xor, type), both))));
    }
}
