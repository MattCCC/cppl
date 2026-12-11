// The bitwise bounds search proposes; the kernel decides (bit_bounds.hpp).
// `a & b`, `a | b` and `a ^ b` of two unknowns, as the lowering states them
// (compiler/obligations/src/bits.cpp), are related to their operands by facts
// the kernel proves, at every width and either signedness: `a & b` is at most
// each operand, `a | b` at least each and at most their sum, and `a ^ b` at
// most `a | b`. A bound one past what holds gets no evidence the kernel
// accepts (SPEC.md ARITH-005, ARITH-006; KERNEL.md 12).

#include "bits.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <cstdint>
#include <utility>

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

k::Term operation(bits::BitOperation operation, const k::IntType& type) {
    return bits::bitwise(operation, type, var(1), var(0));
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

CPPL_TEST(conjunction_is_at_most_each_operand) {
    for (const k::IntType& type : {kU8, kU32, kU64}) {
        const k::Term both = operation(bits::BitOperation::And, type);
        CPPL_CHECK(proven(over_two(type, at_most(type, both, var(1)))));
        CPPL_CHECK(proven(over_two(type, at_most(type, both, var(0)))));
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
