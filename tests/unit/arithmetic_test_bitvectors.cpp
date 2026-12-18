#include "arithmetic.hpp"
#include "arithmetic_test_support.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/automation/search_cache.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"
#include "refuter.hpp"

#include <optional>
#include <string>

using namespace arithmetic_test_detail;

namespace {

k::Proposition square_residue(const k::IntType& word, const k::Term& x, int excluded) {
    const auto remainder = binary(k::PrimOp::Remainder, word, mul(word, x, x), lit(word, 4));
    return closed(word, 1, {}, holds(k::PrimOp::NotEqual, word, remainder, lit(word, excluded)));
}

std::optional<k::ProofTerm> decide(const k::Context& context, const k::Proposition& goal) {
    cppl::automation::Refuter refuter(context);
    return cppl::automation::bitvector_evidence(refuter, goal);
}

} // namespace

// SPEC: EQ-009, EQ-010, ARITH-003. The signed and unsigned interpretations
// share the low bits but the remainder operation keeps its signedness.
CPPL_TEST(bitvector_certificates_cover_both_signs_and_reject_a_changed_conclusion) {
    const k::Context context;
    for (const auto& word : {kU8, kI8}) {
        const auto goal = square_residue(word, var(0), 2);
        const auto counterexample = square_residue(word, var(0), 1);
        const auto evidence = decide(context, goal);
        CPPL_CHECK(evidence.has_value());
        CPPL_CHECK(accepted(context, goal, *evidence));
        CPPL_CHECK(!accepted(context, counterexample, *evidence));
        CPPL_CHECK(!decide(context, counterexample));
    }
}

// SPEC: ARITH-005. A slice of a wide input has a small domain even
// though the multiplication and remainder still compute at the full width.
CPPL_TEST(bitvector_solver_is_reached_for_a_wide_word_and_its_evidence_replays) {
    const k::Context context;
    const auto low = binary(k::PrimOp::Remainder, kU64, var(0), lit(kU64, 64));
    const auto high = binary(k::PrimOp::Quotient, kU64, var(0), lit(kU64, 1LL << 58));
    for (const auto& slice : {low, high}) {
        const auto goal = square_residue(kU64, slice, 2);
        const auto candidate = proposal(context, goal);
        CPPL_CHECK(candidate.has_value());
        CPPL_CHECK(candidate->strategy == "bitvector-decision");
        CPPL_CHECK(cppl::automation::recallable(candidate->strategy));
        CPPL_CHECK(accepted(context, goal, candidate->proof));
        CPPL_CHECK(!accepted(context, square_residue(kU64, slice, 0), candidate->proof));
    }
}

CPPL_TEST(bitvector_solver_checks_every_assignment_including_the_last) {
    const k::Context context;
    const auto byte = k::Term::primitive(k::PrimOp::Convert, kU8, {var(0)});
    const auto except_last = closed(kU32, 1, {}, holds(k::PrimOp::Less, kU8, byte, lit(kU8, 255)));
    CPPL_CHECK(!decide(context, except_last));
    const auto square = mul(kU8, byte, byte);
    const auto low = binary(k::PrimOp::Remainder, kU8, square, lit(kU8, 4));
    const auto valid = closed(kU32, 1, {}, holds(k::PrimOp::Less, kU8, low, lit(kU8, 2)));
    const auto evidence = decide(context, valid);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(accepted(context, valid, *evidence));
    CPPL_CHECK(!accepted(context, except_last, *evidence));
}

CPPL_TEST(bitvector_limits_never_truncate_words_or_admit_infinite_domains) {
    const k::Context context;
    CPPL_CHECK(!decide(context, square_residue(kU16, var(0), 2)));
    CPPL_CHECK(!decide(context, square_residue(k::kMathInteger, var(0), 2)));
    const auto wide = binary(k::PrimOp::Remainder, kU32, var(0), lit(kU32, 512));
    CPPL_CHECK(!decide(context, square_residue(kU32, wide, 2)));
    const auto signed_mod = binary(k::PrimOp::Remainder, kI32, var(0), lit(kI32, 16));
    CPPL_CHECK(!decide(context, square_residue(kI32, signed_mod, 2)));
    cppl::automation::Refuter stopped(context);
    stopped.give_up();
    CPPL_CHECK(!cppl::automation::bitvector_evidence(stopped, square_residue(kU8, var(0), 2)));
}
