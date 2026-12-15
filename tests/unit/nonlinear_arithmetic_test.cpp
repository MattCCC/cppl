// The nonlinear automation proposes; the kernel decides (nonlinear.hpp). A
// product of bounded unknowns is bounded by lemmas the kernel checks, and each
// lemma, and each use of it, is a proof term the kernel accepts or refuses on
// its own. A false bound gets no evidence the kernel accepts, a lemma whose
// constants would let a product wrap is never built, and a lemma's statement
// with another's proof is refused (SPEC.md ARITH-003, ARITH-006; KERNEL.md 12).

#include "cppl/automation/evidence.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"
#include "nonlinear_detail.hpp"
#include "refuter.hpp"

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

CPPL_TEST(product_of_bounded_unsigned_values_is_bounded) {
    CPPL_CHECK(proven(over_two(kU32, both_within(kU32, 0, 99), le(kU32, mul(kU32, var(1), var(0)), lit(kU32, 9801)))));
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
