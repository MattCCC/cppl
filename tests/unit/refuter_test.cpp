// One goal's search asks linear arithmetic the same questions many times over
// (refuter.hpp). An answer kept is the one first given, a certificate the
// kernel accepts; values at which the facts hold and the goal fails give none;
// and a goal is said to fail only where values make it false and every premise
// true, so a goal that holds, or whose premises do not evaluate, never is.

#include "cppl/automation/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"
#include "evidence_size.hpp"
#include "refuter.hpp"

#include <cstddef>
#include <cstdint>
#include <utility>
#include <vector>

namespace {

namespace k = cppl::kernel;

constexpr k::IntType kU32{32, k::Signedness::Unsigned};

k::Term var(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

k::Term lit(k::Wide value) {
    return k::Term::literal(kU32, value);
}

k::Proposition holds(k::PrimOp op, k::Term lhs, k::Term rhs) {
    return k::predicate(k::Term::primitive(op, kU32, {std::move(lhs), std::move(rhs)}), true);
}

const std::vector<k::Type> kTwo{k::Type{kU32}, k::Type{kU32}};

} // namespace

CPPL_TEST(an_answer_kept_is_a_certificate_the_kernel_accepts) {
    const k::Context context;
    cppl::automation::Refuter refuter(context);
    const std::vector<k::Proposition> facts{holds(k::PrimOp::Less, var(1), var(0)),
                                            holds(k::PrimOp::Less, var(0), lit(5))};
    const k::Proposition goal = holds(k::PrimOp::Less, var(1), lit(5));
    const auto system = k::arithmetic_system(context, facts, goal, k::CoreLimits{}, kTwo);
    CPPL_CHECK(system.has_value());
    for (int asked = 0; asked < 2; ++asked) {
        const auto certificate = refuter.refute(kTwo, facts, goal);
        CPPL_CHECK(certificate && k::refutes(*system, *certificate, k::CoreLimits{}).has_value());
    }
}

CPPL_TEST(an_answer_belongs_to_its_own_facts_and_goal) {
    const k::Context context;
    cppl::automation::Refuter refuter(context);
    const std::vector<k::Proposition> facts{holds(k::PrimOp::Less, var(1), lit(5))};
    CPPL_CHECK(refuter.refute(kTwo, facts, holds(k::PrimOp::Less, var(1), lit(6))).has_value());
    CPPL_CHECK(!refuter.refute(kTwo, facts, holds(k::PrimOp::Less, var(1), lit(4))).has_value());
    CPPL_CHECK(!refuter.refute(kTwo, facts, holds(k::PrimOp::Less, var(0), lit(6))).has_value());
    CPPL_CHECK(!refuter.refute(kTwo, {}, holds(k::PrimOp::Less, var(1), lit(6))).has_value());
}

// `x < 5` follows from the second fact alone, and `x < y` from the last two.
CPPL_TEST(a_step_names_the_facts_it_needs) {
    const k::Context context;
    cppl::automation::Refuter refuter(context);
    const std::vector<k::Proposition> facts{holds(k::PrimOp::Greater, var(0), lit(1)),
                                            holds(k::PrimOp::Less, var(1), lit(5)),
                                            holds(k::PrimOp::Greater, var(0), lit(8))};
    const auto needed = [&](const k::Proposition& goal) {
        const auto step = refuter.step(kTwo, facts, goal);
        CPPL_CHECK(step.has_value());
        std::vector<k::Proposition> used;
        for (const std::size_t index : step->facts) {
            used.push_back(facts[index]);
        }
        const auto system = k::arithmetic_system(context, used, goal, k::CoreLimits{}, kTwo);
        CPPL_CHECK(system && k::refutes(*system, step->certificate, k::CoreLimits{}).has_value());
        return step->facts;
    };
    for (int asked = 0; asked < 2; ++asked) {
        CPPL_CHECK(needed(holds(k::PrimOp::Less, var(1), lit(5))) == std::vector<std::size_t>{1});
        CPPL_CHECK((needed(holds(k::PrimOp::Less, var(1), var(0))) == std::vector<std::size_t>{1, 2}));
        CPPL_CHECK(!refuter.step(kTwo, facts, holds(k::PrimOp::Less, var(0), var(1))).has_value());
    }
}

// `x < 5` fails at values a question already answered leaves: 7 under `x > 6`.
CPPL_TEST(a_goal_fails_at_values_that_answered_a_question) {
    const k::Context context;
    cppl::automation::Refuter refuter(context);
    const std::vector<k::Proposition> facts{holds(k::PrimOp::Greater, var(1), lit(6))};
    const k::Proposition goal = holds(k::PrimOp::Less, var(1), lit(5));
    CPPL_CHECK(!refuter.fails(kTwo, facts, goal));
    CPPL_CHECK(!refuter.refute(kTwo, facts, goal).has_value());
    CPPL_CHECK(refuter.fails(kTwo, facts, goal));
    CPPL_CHECK(refuter.fails(kTwo, facts, k::Proposition::conjunction(facts.front(), goal)));
    CPPL_CHECK(!refuter.fails(kTwo, facts, k::Proposition::disjunction(facts.front(), goal)));
}

CPPL_TEST(a_goal_does_not_fail_where_a_premise_is_false_or_unknown) {
    const k::Context context;
    cppl::automation::Refuter refuter(context);
    const k::Proposition goal = holds(k::PrimOp::Less, var(0), lit(0));
    CPPL_CHECK(refuter.fails(kTwo, {}, goal));
    const std::vector<k::Proposition> none{holds(k::PrimOp::Less, var(0), lit(0))};
    CPPL_CHECK(!refuter.fails(kTwo, none, goal));
    const std::vector<k::Proposition> quantified{
        k::Proposition::for_all(k::Type{kU32}, holds(k::PrimOp::LessEqual, var(1), var(0)))};
    CPPL_CHECK(!refuter.fails(kTwo, quantified, goal));
}

// One signed bit holds -1 and 0, so no value tried falsifies `x == 0 || x < 0`.
CPPL_TEST(values_tried_are_values_of_their_type) {
    const k::Context context;
    cppl::automation::Refuter refuter(context);
    constexpr k::IntType bit{1, k::Signedness::Signed};
    const std::vector<k::Type> binders{k::Type{bit}};
    const k::Term zero = k::Term::literal(bit, 0);
    const k::Proposition is_zero = k::Proposition::equality(k::Type{bit}, var(0), zero);
    const k::Proposition negative = k::predicate(k::Term::primitive(k::PrimOp::Less, bit, {var(0), zero}), true);
    CPPL_CHECK(refuter.fails(binders, {}, is_zero));
    CPPL_CHECK(refuter.fails(binders, {}, negative));
    CPPL_CHECK(!refuter.fails(binders, {}, k::Proposition::disjunction(is_zero, negative)));
}

// A search may copy so many nodes of propositions in all, and then ends.
CPPL_TEST(a_search_past_its_bound_gives_up) {
    const k::Context context;
    cppl::automation::Refuter refuter(context);
    refuter.charge(cppl::automation::kMaxSearchedNodes);
    CPPL_CHECK(!refuter.given_up());
    refuter.charge(1);
    CPPL_CHECK(refuter.given_up());
}

// Each new question states its facts again, however long they are. A search
// may state so many nodes in all, and after that no question is answered.
CPPL_TEST(a_search_that_restates_too_much_gives_up) {
    const k::Context context;
    cppl::automation::Refuter refuter(context);
    k::Term sum = var(0);
    for (int doubled = 0; doubled < 10; ++doubled) {
        sum = k::Term::primitive(k::PrimOp::AddWrap, kU32, {sum, sum});
    }
    const std::vector<k::Proposition> facts{holds(k::PrimOp::Less, sum, lit(7)),
                                            holds(k::PrimOp::Less, var(1), lit(5))};
    const auto goal = [](std::size_t asked) {
        return holds(k::PrimOp::Less, var(1), lit(static_cast<k::Wide>(asked) + 6));
    };
    std::size_t question = cppl::automation::proposition_size(goal(0), cppl::automation::kMaxStatedNodes);
    for (const k::Proposition& fact : facts) {
        question += cppl::automation::proposition_size(fact, cppl::automation::kMaxStatedNodes);
    }
    CPPL_CHECK(question > 2048);
    const std::size_t answered = cppl::automation::kMaxStatedNodes / question;
    for (std::size_t asked = 0; asked < answered; ++asked) {
        CPPL_CHECK(refuter.refute(kTwo, facts, goal(asked)).has_value());
        // The same question again is recalled, not stated.
        CPPL_CHECK(refuter.refute(kTwo, facts, goal(asked)).has_value());
    }
    CPPL_CHECK(!refuter.given_up());
    CPPL_CHECK(!refuter.refute(kTwo, facts, goal(answered)).has_value());
    CPPL_CHECK(refuter.given_up());
    CPPL_CHECK(!refuter.refute(kTwo, facts, goal(0)).has_value());
    CPPL_CHECK(!refuter.step(kTwo, facts, goal(answered + 1)).has_value());
}

// A caller may allow so many systems to be searched (`Effort`, evidence.hpp).
// Each new question is one and a question asked again is none; asked for one
// more, the search ends.
CPPL_TEST(a_search_allowed_two_refutations_gives_up_at_the_third) {
    const k::Context context;
    cppl::automation::Refuter refuter(context, 2);
    const std::vector<k::Proposition> facts{holds(k::PrimOp::Less, var(1), lit(5))};
    const auto goal = [](k::Wide bound) {
        return holds(k::PrimOp::Less, var(1), lit(bound));
    };
    for (int asked = 0; asked < 2; ++asked) {
        CPPL_CHECK(refuter.refute(kTwo, facts, goal(6)).has_value());
        CPPL_CHECK(refuter.refute(kTwo, facts, goal(7)).has_value());
    }
    CPPL_CHECK(!refuter.given_up());
    CPPL_CHECK(!refuter.refute(kTwo, facts, goal(8)).has_value());
    CPPL_CHECK(refuter.given_up());
    CPPL_CHECK(!refuter.refute(kTwo, facts, goal(6)).has_value());
}

// The effort a caller allows is that of the search for the goal it proposes
// for: `x < y -> y < 5 -> x < 5` is proven with the compiler's, and with none
// what comes back is a candidate the kernel refused.
CPPL_TEST(a_proposal_searches_no_more_than_its_caller_allows) {
    const k::Context context;
    k::Proposition goal = k::Proposition::implication(
        holds(k::PrimOp::Less, var(1), var(0)),
        k::Proposition::implication(holds(k::PrimOp::Less, var(0), lit(5)), holds(k::PrimOp::Less, var(1), lit(5))));
    goal = k::Proposition::for_all(k::Type{kU32}, k::Proposition::for_all(k::Type{kU32}, std::move(goal)));
    const auto proven = cppl::automation::propose(context, goal);
    CPPL_CHECK(proven && proven->acceptance.has_value());
    const auto refused = cppl::automation::propose(context, goal, nullptr, {.refutations = 0});
    CPPL_CHECK(refused.has_value());
    CPPL_CHECK(!refused->acceptance.has_value());
}
