// SPEC: EQ-009 EQ-010 EQ-011 PROOF-002 PROOFFAIL-001 SOUND-001
#include "arithmetic.hpp"
#include "arithmetic_test_support.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/automation/search_cache.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"
#include "refuter.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace {

using namespace arithmetic_test_detail;
namespace automation = cppl::automation;
using P = k::Proposition;
using Op = k::PrimOp;

std::optional<k::ProofTerm> solve(const k::Context& context, const P& goal) {
    automation::Refuter refuter(context);
    return automation::smt_evidence(refuter, goal);
}

// If no adjacent comparison holds then transitivity forces the last
// guard. Changing <= to < leaves the all-equal assignment uncovered.
P chain(const k::IntType& word, Op last) {
    std::vector<P> clauses;
    for (std::uint32_t i = 6; i > 1; --i) {
        clauses.push_back(P::implication(holds(Op::Less, word, var(i), var(i - 1)), equal(word, var(0), lit(word, i))));
    }
    clauses.push_back(P::implication(holds(last, word, var(1), var(6)), equal(word, var(0), lit(word, 1))));
    return closed(word, 7, std::move(clauses), holds(Op::Greater, word, var(0), lit(word, 0)));
}

k::ProofTerm exchange_cases(const k::ProofTerm& proof) {
    if (const auto* intro = std::get_if<k::ForallIntroduction>(&proof.node))
        return k::ProofTerm::forall_introduction(intro->binder, exchange_cases(*intro->body));
    if (const auto* intro = std::get_if<k::ImplicationIntroduction>(&proof.node))
        return k::ProofTerm::implication_introduction(*intro->premise, exchange_cases(*intro->body));
    auto decision = std::get<k::ConditionalElimination>(proof.node);
    std::swap(decision.true_case, decision.false_case);
    return k::ProofTerm{std::move(decision)};
}

CPPL_TEST(smt_propagates_integer_order_and_replays_both_branches) {
    const k::Context context;
    for (const auto& word : {kU8, kI32, kU64, k::kMathInteger}) {
        const auto goal = chain(word, Op::LessEqual);
        const auto stronger = chain(word, Op::Less);
        auto proof = solve(context, goal);
        CPPL_CHECK(proof.has_value());
        CPPL_CHECK(accepted(context, goal, *proof));
        CPPL_CHECK(solve(context, goal) == proof);
        CPPL_CHECK(!accepted(context, stronger, *proof));
        CPPL_CHECK(!solve(context, stronger));

        CPPL_CHECK(!accepted(context, goal, exchange_cases(*proof)));
    }
}

CPPL_TEST(smt_strategy_is_reached_and_its_cached_candidate_is_rechecked) {
    const k::Context context;
    const auto goal = chain(kI32, Op::LessEqual);
    const auto answer = proposal(context, goal);
    CPPL_CHECK(answer && answer->acceptance);
    CPPL_CHECK(answer->strategy == "smt-integer");
    CPPL_CHECK(automation::recallable(answer->strategy));
    class Replay final : public automation::SearchCache {
      public:
        explicit Replay(const automation::Evidence& answer) : saved{answer.proof, answer.strategy} {}
        std::optional<automation::Evidence> recall(const k::Context&, const P&) override {
            return automation::Evidence{saved.proof, saved.strategy};
        }
        void recalled(const k::Context&, const P&, bool holds) override {
            verdict = holds;
        }
        void remember(const k::Context&, const P&, const automation::Evidence&) override {}
        automation::Evidence saved;
        std::optional<bool> verdict;
    } replay(*answer);
    const auto recalled = automation::propose(context, goal, &replay);
    CPPL_CHECK(replay.verdict == true && recalled && recalled->acceptance);
    replay.verdict.reset();
    const auto changed = automation::propose(context, chain(kI32, Op::Less), &replay);
    CPPL_CHECK(replay.verdict == false);
    if (changed)
        CPPL_CHECK(!changed->acceptance);
}

CPPL_TEST(smt_conjunction_and_disjunction_require_their_own_evidence) {
    const k::Context context;
    const auto x = var(1);
    const auto y = var(0);
    const auto small = holds(Op::Less, kU32, x, lit(kU32, 10));
    const auto high = holds(Op::GreaterEqual, kU32, x, lit(kU32, 20));
    const auto low = holds(Op::Less, kU32, x, lit(kU32, 20));
    const auto mid = holds(Op::GreaterEqual, kU32, x, lit(kU32, 10));
    const auto left = P::implication(P::disjunction(small, high), equal(kU32, y, lit(kU32, 1)));
    const auto right = P::implication(P::conjunction(mid, low), equal(kU32, y, lit(kU32, 2)));
    const auto conclusion = holds(Op::Less, kU32, y, lit(kU32, 3));
    const auto goal = closed(kU32, 2, {P::conjunction(left, right)}, conclusion);
    const auto proof = solve(context, goal);
    CPPL_CHECK(proof && accepted(context, goal, *proof));
    CPPL_CHECK(!solve(context, closed(kU32, 2, {left}, conclusion)));
    CPPL_CHECK(!solve(context, closed(kU32, 2, {right}, conclusion)));
    const auto either = P::disjunction(equal(kU32, y, lit(kU32, 1)), equal(kU32, y, lit(kU32, 2)));
    const auto cases = closed(kU32, 1, {either}, conclusion);
    const auto split = solve(context, cases);
    CPPL_CHECK(split && accepted(context, cases, *split));
    CPPL_CHECK(!solve(context, closed(kU32, 1, {either}, equal(kU32, y, lit(kU32, 1)))));
}

CPPL_TEST(smt_respects_wrap_and_never_uses_an_unknown_as_evidence) {
    const k::Context context;
    const auto x = var(0);
    const auto increases = holds(Op::Greater, kU8, add(kU8, x, lit(kU8, 1)), x);
    const auto zero = equal(kU8, x, lit(kU8, 0));
    const auto invalid = closed(kU8, 1, {P::implication(increases, zero)}, zero);
    CPPL_CHECK(!solve(context, invalid));
    const auto valid = closed(kU8, 1, {P::implication(increases, zero), holds(Op::Less, kU8, x, lit(kU8, 255))}, zero);
    const auto proof = solve(context, valid);
    CPPL_CHECK(proof && accepted(context, valid, *proof));
    CPPL_CHECK(!accepted(context, invalid, *proof));
    automation::Refuter exhausted(context);
    exhausted.give_up();
    CPPL_CHECK(!automation::smt_evidence(exhausted, valid));
    auto wide = zero;
    for (int i = 0; i < 9; ++i)
        wide = P::conjunction(wide, wide);
    CPPL_CHECK(!solve(context, closed(kU8, 1, {wide}, zero)));
    CPPL_CHECK(!solve(context, P::falsity()));
    CPPL_CHECK(!solve(context, closed(kU8, 1, {P::implication(zero, zero)}, zero)));
}

} // namespace
