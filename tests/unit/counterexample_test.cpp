// The counterexample search is a diagnostic aid. A goal that holds at every
// value never gets one, a goal that fails at the edge of its type gets that
// edge, and anything the search cannot evaluate gets nothing. Whatever it
// reports, the verdict is the kernel's (SPEC.md CEX-001, CEX-002).

#include "candidates.hpp"
#include "counterexample.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/testing/test.hpp"
#include "model.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace {

namespace a = cppl::automation;
namespace k = cppl::kernel;

constexpr k::IntType kI32{32, k::Signedness::Signed};
constexpr k::IntType kU32{32, k::Signedness::Unsigned};
constexpr k::IntType kU8{8, k::Signedness::Unsigned};
constexpr k::IntType kI64{64, k::Signedness::Signed};
constexpr k::IntType kZ = k::kMathInteger;

k::Term var(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

k::Term lit(k::IntType type, k::Wide value) {
    return k::Term::literal(type, value);
}

k::Term prim(k::PrimOp op, k::IntType type, std::vector<k::Term> arguments) {
    return k::Term::primitive(op, type, std::move(arguments));
}

// `op(left, right) == 1`, as a lowered condition states it.
k::Proposition holds(k::PrimOp op, k::IntType type, k::Term left, k::Term right) {
    return k::Proposition::equality(k::Type{k::kBoolean}, prim(op, type, {std::move(left), std::move(right)}),
                                    lit(k::kBoolean, 1));
}

k::Proposition over(k::IntType type, k::Proposition body) {
    return k::Proposition::for_all(k::Type{type}, std::move(body));
}

k::Proposition some(k::IntType type, k::Proposition body) {
    return k::Proposition::exists(k::Type{type}, std::move(body));
}

k::Proposition equal(k::IntType type, k::Term left, k::Term right) {
    return k::Proposition::equality(k::Type{type}, std::move(left), std::move(right));
}

// No value of an i32 is refuted or shown by the few instances tried of it.
k::Proposition undecided() {
    return over(kI32, holds(k::PrimOp::NotEqual, kI32, prim(k::PrimOp::MulWrap, kI32, {var(0), lit(kI32, 3)}),
                            lit(kI32, 123456789)));
}

std::optional<a::Counterexample> search(const k::Proposition& goal, const std::vector<std::string>& names = {},
                                        const a::CounterexampleLimits& limits = {}) {
    static const k::Context empty;
    return a::find_counterexample(empty, goal, names, limits);
}

} // namespace

// SPEC: CEX-001, CEX-002, ARITH-006, ARITH-007. The narrow guided
// search must find actual failing inputs away from enumerated literals.
CPPL_TEST(product_and_quotient_candidates_require_a_definite_refutation) {
    a::CounterexampleLimits limits;
    limits.max_enumerated_binders = 0;
    limits.max_solutions = 0;
    const auto lookup = [&](k::IntType type, const k::Term& expression, k::Wide target, bool reversed = false) {
        const auto premise =
            reversed ? equal(type, lit(type, target), expression) : equal(type, expression, lit(type, target));
        const auto failed = k::Proposition::implication(premise, k::Proposition::falsity());
        return search(over(type, failed), {"x"}, limits);
    };
    for (const auto type : {kU32, kI32, kI64}) {
        for (const bool reverse : {false, true}) {
            const auto square = prim(k::PrimOp::MulWrap, type, {var(0), var(0)});
            const auto root = lookup(type, square, 1522756, reverse);
            CPPL_CHECK(root.has_value());
            CPPL_CHECK(root->assignments[0].value == 1234);
            // 2 mod 4 is never a square, including after wrapping.
            CPPL_CHECK(!lookup(type, square, 1522758, reverse));
            const auto factor = lit(type, 997);
            const auto product = reverse ? prim(k::PrimOp::MulWrap, type, {factor, var(0)})
                                         : prim(k::PrimOp::MulWrap, type, {var(0), factor});
            const auto linear = lookup(type, product, 1230863299, reverse);
            CPPL_CHECK(linear.has_value());
            CPPL_CHECK(linear->assignments[0].value == 1234567);
            const auto ratio = prim(k::PrimOp::Quotient, type, {lit(type, 1000000000), var(0)});
            const auto divisor = lookup(type, ratio, 8100, reverse);
            CPPL_CHECK(divisor.has_value());
            CPPL_CHECK(divisor->assignments[0].value == 123456);
        }
    }

    for (const k::Wide sign : {-1, 1}) {
        const auto quotient = prim(k::PrimOp::Quotient, kI32, {var(0), lit(kI32, sign * 119)});
        for (const int target : {-1039, 1039}) {
            const auto dividend = lookup(kI32, quotient, target);
            CPPL_CHECK(dividend.has_value());
            CPPL_CHECK(dividend->assignments[0].value == target * sign * 119);
        }
    }
    const k::IntType u64{64, k::Signedness::Unsigned};
    const auto maximum = k::maximum_value(u64);
    const auto by_max = prim(k::PrimOp::Quotient, u64, {var(0), lit(u64, maximum)});
    CPPL_CHECK(!lookup(u64, by_max, maximum));
    const auto by_zero = prim(k::PrimOp::Quotient, kI32, {var(0), lit(kI32, 0)});
    CPPL_CHECK(!lookup(kI32, by_zero, 1));
    limits.max_normalizations = 0;
    CPPL_CHECK(!lookup(kI32, prim(k::PrimOp::MulWrap, kI32, {var(0), var(0)}), 1522756));
}

// SPEC: CEX-001, ARITH-006. The largest fitting square and its next
// neighbour differ by one at every width, including 64 bits.
CPPL_TEST(the_first_nonrepresentable_product_is_an_overflow_witness) {
    a::CounterexampleLimits limits;
    limits.max_enumerated_binders = 0;
    limits.max_solutions = 0;
    limits.max_candidates = 3;
    for (const auto type : {kI32, kI64, kU32, k::IntType{64, k::Signedness::Unsigned}}) {
        const auto square = over(type, holds(k::PrimOp::MulFits, type, var(0), var(0)));
        const auto overflow = search(square, {"x"}, limits);
        CPPL_CHECK(overflow.has_value());
        const auto x = overflow->assignments[0].value;
        const auto maximum = k::maximum_value(type);
        CPPL_CHECK(x > 1);
        CPPL_CHECK(x <= (k::Wide{1} << 32));
        CPPL_CHECK(x * x > maximum);
        CPPL_CHECK((x - 1) * (x - 1) <= maximum);
        const auto scaled = over(type, holds(k::PrimOp::MulFits, type, var(0), lit(type, 997)));
        const auto first = search(scaled, {"x"}, limits);
        CPPL_CHECK(first.has_value());
        CPPL_CHECK(first->assignments[0].value == k::divide(maximum, 997) + 1);
    }
}

// SPEC: CEX-002
CPPL_TEST(a_goal_true_at_every_value_has_no_counterexample) {
    const std::vector<k::Proposition> true_goals = {
        over(kI32, k::Proposition::equality(k::Type{kI32}, var(0), var(0))),
        over(kU32,
             k::Proposition::equality(k::Type{kU32}, prim(k::PrimOp::AddWrap, kU32, {var(0), lit(kU32, 0)}), var(0))),
        over(kI32, over(kI32, k::Proposition::equality(k::Type{kI32}, prim(k::PrimOp::AddWrap, kI32, {var(1), var(0)}),
                                                       prim(k::PrimOp::AddWrap, kI32, {var(0), var(1)})))),
        over(kI64, over(kI64, k::Proposition::equality(k::Type{kI64}, prim(k::PrimOp::MulWrap, kI64, {var(1), var(0)}),
                                                       prim(k::PrimOp::MulWrap, kI64, {var(0), var(1)})))),
        // Guarded: x < INT_MAX -> x + 1 fits.
        over(kI32, k::Proposition::implication(holds(k::PrimOp::Less, kI32, var(0), lit(kI32, 2147483647)),
                                               holds(k::PrimOp::AddFits, kI32, var(0), lit(kI32, 1)))),
        // y != 0 -> y != 0, whatever x is.
        over(kI32, over(kI32, k::Proposition::implication(holds(k::PrimOp::NotEqual, kI32, var(0), lit(kI32, 0)),
                                                          holds(k::PrimOp::NotEqual, kI32, var(0), lit(kI32, 0))))),
        over(kU8, k::Proposition::disjunction(holds(k::PrimOp::Less, kU8, var(0), lit(kU8, 128)),
                                              holds(k::PrimOp::GreaterEqual, kU8, var(0), lit(kU8, 128)))),
        over(kU32, k::Proposition::conjunction(holds(k::PrimOp::GreaterEqual, kU32, var(0), lit(kU32, 0)),
                                               holds(k::PrimOp::LessEqual, kU32, var(0), lit(kU32, 4294967295)))),
        // False -> anything.
        over(kI32, k::Proposition::implication(k::Proposition::falsity(),
                                               k::Proposition::equality(k::Type{kI32}, var(0), lit(kI32, 7)))),
    };
    for (const k::Proposition& goal : true_goals) {
        CPPL_CHECK(!search(goal).has_value());
    }
}

// Every counterexample reported for a goal over u8 is checked against a direct
// evaluation of the same goal at the values it names, and every goal that
// holds at all 256 values is checked to get none: what the search says is
// never wrong in either direction.
CPPL_TEST(over_a_small_type_every_report_is_a_real_counterexample_and_every_true_goal_gets_none) {
    const std::vector<k::PrimOp> comparisons = {k::PrimOp::Less,         k::PrimOp::LessEqual, k::PrimOp::Greater,
                                                k::PrimOp::GreaterEqual, k::PrimOp::Equal,     k::PrimOp::NotEqual};
    const auto compare = [](k::PrimOp op, int left, int right) {
        switch (op) {
            case k::PrimOp::Less:
                return left < right;
            case k::PrimOp::LessEqual:
                return left <= right;
            case k::PrimOp::Greater:
                return left > right;
            case k::PrimOp::GreaterEqual:
                return left >= right;
            case k::PrimOp::Equal:
                return left == right;
            default:
                return left != right;
        }
    };
    std::size_t refuted = 0;
    std::size_t held = 0;
    for (const k::PrimOp premise : comparisons) {
        for (const k::PrimOp conclusion : comparisons) {
            for (const int bound : {0, 1, 7, 100, 254, 255}) {
                for (const int other : {0, 3, 100, 101, 255}) {
                    // forall x: u8. op1(x, bound) -> op2(x, other)
                    const k::Proposition goal =
                        over(kU8, k::Proposition::implication(holds(premise, kU8, var(0), lit(kU8, bound)),
                                                              holds(conclusion, kU8, var(0), lit(kU8, other))));
                    bool everywhere = true;
                    for (int value = 0; value < 256; ++value) {
                        everywhere =
                            everywhere && (!compare(premise, value, bound) || compare(conclusion, value, other));
                    }
                    const std::optional<a::Counterexample> found = search(goal, {"x"});
                    if (found.has_value()) {
                        ++refuted;
                        CPPL_CHECK_EQ(found->assignments.size(), std::size_t{1});
                        const int value = static_cast<int>(found->assignments[0].value);
                        CPPL_CHECK(compare(premise, value, bound));
                        CPPL_CHECK(!compare(conclusion, value, other));
                    } else if (everywhere) {
                        ++held;
                    }
                    if (everywhere) {
                        CPPL_CHECK(!found.has_value());
                    }
                }
            }
        }
    }
    // Both directions were exercised, not one of them vacuously.
    CPPL_CHECK(refuted > 100);
    CPPL_CHECK(held > 100);
}

// SPEC: CEX-001
CPPL_TEST(a_goal_false_at_the_edge_of_its_type_is_refuted_there) {
    // x + 1 fits an int: false at INT_MAX.
    {
        const auto found = search(over(kI32, holds(k::PrimOp::AddFits, kI32, var(0), lit(kI32, 1))), {"x"});
        CPPL_CHECK(found.has_value());
        CPPL_CHECK(found->assignments[0].value == k::Wide{2147483647});
        CPPL_CHECK_EQ(a::describe(*found), std::string("the goal is false when x = 2147483647"));
    }
    // x - 1 fits an int: false at INT_MIN.
    {
        const auto found = search(over(kI32, holds(k::PrimOp::SubFits, kI32, var(0), lit(kI32, 1))), {"x"});
        CPPL_CHECK(found.has_value());
        CPPL_CHECK(found->assignments[0].value == k::Wide{-2147483647} - 1);
    }
    // x + 1 == x over u32: false at 0, the first value tried.
    {
        const auto found =
            search(over(kU32, k::Proposition::equality(
                                  k::Type{kU32}, prim(k::PrimOp::AddWrap, kU32, {var(0), lit(kU32, 1)}), var(0))));
        CPPL_CHECK(found.has_value());
        CPPL_CHECK(found->assignments[0].value == k::Wide{0});
    }
    // x <= 1000 -> x < 1000: false only at 1000, a literal of the goal.
    {
        const auto found =
            search(over(kI32, k::Proposition::implication(holds(k::PrimOp::LessEqual, kI32, var(0), lit(kI32, 1000)),
                                                          holds(k::PrimOp::Less, kI32, var(0), lit(kI32, 1000)))),
                   {"n"});
        CPPL_CHECK(found.has_value());
        CPPL_CHECK(found->assignments[0].value == k::Wide{1000});
        CPPL_CHECK_EQ(a::describe(*found), std::string("the goal is false when n = 1000"));
    }
    // y != 0, whatever x: false at y = 0, named outermost first.
    {
        const auto found =
            search(over(kI32, over(kI32, holds(k::PrimOp::NotEqual, kI32, var(0), lit(kI32, 0)))), {"x", "y"});
        CPPL_CHECK(found.has_value());
        CPPL_CHECK_EQ(a::describe(*found), std::string("the goal is false when x = 0, y = 0"));
    }
    // x * y fits an i64 for the extremes.
    {
        const auto found = search(over(kI64, over(kI64, holds(k::PrimOp::MulFits, kI64, var(1), var(0)))), {"a", "b"});
        CPPL_CHECK(found.has_value());
    }
}

CPPL_TEST(a_binder_the_obligation_does_not_name_is_reported_by_position) {
    const auto found = search(over(kI32, over(kI32, holds(k::PrimOp::Less, kI32, var(1), var(0)))), {"x"});
    CPPL_CHECK(found.has_value());
    CPPL_CHECK_EQ(a::describe(*found), std::string("the goal is false when x = 0, binder 2 = 0"));
}

CPPL_TEST(a_closed_false_goal_is_reported_without_values) {
    const auto found = search(k::Proposition::equality(k::Type{kI32}, lit(kI32, 1), lit(kI32, 2)));
    CPPL_CHECK(found.has_value());
    CPPL_CHECK(found->assignments.empty());
    CPPL_CHECK_EQ(a::describe(*found), std::string("the goal is false"));
    CPPL_CHECK(search(over(kI32, k::Proposition::falsity())).has_value());
}

// A part the search cannot evaluate makes the goal unknown, never false.
CPPL_TEST(what_the_search_cannot_evaluate_is_never_reported_false) {
    // Two values with no observation that differs are not called equal.
    {
        const k::Type opaque = k::Type::value("Opaque", {});
        CPPL_CHECK(
            !search(k::Proposition::for_all(
                        opaque, k::Proposition::for_all(opaque, k::Proposition::equality(opaque, var(1), var(0)))))
                 .has_value());
    }
    // An element past the extent is not read.
    {
        const k::Type four = k::Type::indexed(k::Type{kI32}, 4);
        const k::Term past = k::Term::element(four, var(0), lit(kU32, 4));
        CPPL_CHECK(!search(k::Proposition::for_all(four, equal(kI32, past, lit(kI32, 5)))).has_value());
    }
    // An ill-typed equality is not evaluated, though its sides would fold to
    // different literals.
    CPPL_CHECK(!search(over(kI32, k::Proposition::equality(k::Type{kI32}, lit(kU8, 1), lit(kU8, 2)))).has_value());
    // Operands of another type than the operation's: the normalizer would fold
    // them to 2:i32, which is not 3, but the goal is not well typed.
    CPPL_CHECK(!search(over(kI32, k::Proposition::equality(k::Type{kI32},
                                                           prim(k::PrimOp::AddWrap, kI32, {lit(kU8, 1), lit(kU8, 1)}),
                                                           lit(kI32, 3))))
                    .has_value());
    // A call to a definition the context does not hold does not normalize.
    CPPL_CHECK(
        !search(over(kI32, k::Proposition::equality(k::Type{kI32}, k::Term::call(k::DefId{7}, {var(0)}), var(0))))
             .has_value());
    // A disjunction with an unknown side and a false one is unknown.
    CPPL_CHECK(
        !search(over(kI32, k::Proposition::disjunction(undecided(), equal(kI32, var(0), lit(kI32, 99))))).has_value());
    // So is a conjunction with an unknown side and a true one, and a goal
    // supposing it.
    CPPL_CHECK(!search(over(kI32, k::Proposition::implication(
                                      k::Proposition::conjunction(undecided(), equal(kI32, var(0), var(0))),
                                      equal(kI32, var(0), lit(kI32, 99)))))
                    .has_value());
    // An unknown premise with a false conclusion is unknown.
    CPPL_CHECK(
        !search(over(kI32, k::Proposition::implication(undecided(), equal(kI32, var(0), lit(kI32, 99))))).has_value());
    // An existential none of the tried values shows is unknown, not false.
    CPPL_CHECK(!search(some(kI32, holds(k::PrimOp::Equal, kI32, prim(k::PrimOp::MulWrap, kI32, {var(0), lit(kI32, 3)}),
                                        lit(kI32, 123456789))))
                    .has_value());
}

// CEX-001. A search may split premises before it asks the evaluator.
// Check the evaluator directly, including the case where a binder is
// still unassigned and only the other side of a conjunction is known.
CPPL_TEST(an_unobserved_conjunct_is_not_true) {
    const k::Context context;
    const k::Type type{kI32};
    const std::vector<const k::Type*> binders{&type};
    const a::Literals literals;
    const a::CounterexampleLimits limits;
    a::Model model(context, binders, literals, limits);
    const auto unseen = equal(kI32, var(0), lit(kI32, 1));
    const auto yes = equal(kI32, lit(kI32, 1), lit(kI32, 1));
    const auto no = equal(kI32, lit(kI32, 0), lit(kI32, 1));
    CPPL_CHECK(model.evaluate(k::Proposition::conjunction(unseen, yes), 1) == a::Truth::Unknown);
    CPPL_CHECK(model.evaluate(k::Proposition::conjunction(unseen, no), 1) == a::Truth::False);
    CPPL_CHECK(model.assign(model.variable(0), 1));
    CPPL_CHECK(model.evaluate(k::Proposition::conjunction(unseen, yes), 1) == a::Truth::True);
}

// More split points than the evaluator can cover. A sampled witness
// can settle one direction, but exhaustion is unavailable in the other.
CPPL_TEST(truncated_quantifier_samples_never_count_as_exhaustion) {
    const k::Context context;
    const std::vector<const k::Type*> binders;
    a::Literals literals;
    for (int i = 0; i < 80; ++i) {
        literals.integers.push_back(k::Literal{kI32, i});
    }
    const a::CounterexampleLimits limits;
    a::Model model(context, binders, literals, limits);
    const auto yes = equal(kI32, lit(kI32, 1), lit(kI32, 1));
    const auto no = equal(kI32, lit(kI32, 0), lit(kI32, 1));
    CPPL_CHECK(model.evaluate(over(kI32, yes), 0) == a::Truth::Unknown);
    CPPL_CHECK(model.evaluate(some(kI32, no), 0) == a::Truth::Unknown);
    CPPL_CHECK(model.evaluate(over(kI32, no), 0) == a::Truth::False);
    CPPL_CHECK(model.evaluate(some(kI32, yes), 0) == a::Truth::True);
}

// A quantifier beneath a premise or inside the conclusion is evaluated at each
// value its own premises leave, where those are few.
CPPL_TEST(a_nested_quantifier_is_evaluated_over_the_values_it_ranges_over) {
    const auto below = [](k::IntType type, k::Term left, k::Term right) {
        return holds(k::PrimOp::Less, type, std::move(left), std::move(right));
    };
    // forall x. x == x -> forall y. y == 5
    {
        const auto found =
            search(over(kI32, k::Proposition::implication(equal(kI32, var(0), var(0)),
                                                          over(kI32, equal(kI32, var(0), lit(kI32, 5))))),
                   {"x", "y"});
        CPPL_CHECK(found.has_value());
        CPPL_CHECK_EQ(a::describe(*found), std::string("the goal is false when x = 0, y = 0"));
    }
    // forall n. (forall i. i < n -> i < 3) -> n == 9: the premise holds where
    // n is at most 3, which decides it at each value of i below n.
    {
        const auto small =
            over(kU32, k::Proposition::implication(below(kU32, var(0), var(1)), below(kU32, var(0), lit(kU32, 3))));
        const auto found =
            search(over(kU32, k::Proposition::implication(small, equal(kU32, var(0), lit(kU32, 9)))), {"n"});
        CPPL_CHECK(found.has_value());
        CPPL_CHECK_EQ(a::describe(*found), std::string("the goal is false when n = 0"));
    }
    // forall n. n > 3 -> exists i. i < n && i == 9: no i below 4 is 9.
    {
        const auto nine =
            some(kU32, k::Proposition::conjunction(below(kU32, var(0), var(1)), equal(kU32, var(0), lit(kU32, 9))));
        const auto found =
            search(over(kU32, k::Proposition::implication(holds(k::PrimOp::Greater, kU32, var(0), lit(kU32, 3)), nine)),
                   {"n"});
        CPPL_CHECK(found.has_value());
        CPPL_CHECK(found->assignments[0].value > 3);
        CPPL_CHECK(found->assignments[0].value <= 9);
    }
    // The same over a converted variable and the greatest value of its type.
    {
        const auto wide = prim(k::PrimOp::Convert, kI64, {var(0)});
        const auto goal =
            some(kU8, k::Proposition::conjunction(holds(k::PrimOp::GreaterEqual, kI64, wide, lit(kI64, 250)),
                                                  holds(k::PrimOp::Less, kU8, var(0), lit(kU8, 9))));
        CPPL_CHECK(search(goal).has_value());
    }
}

// A mathematical collection is read at keys. What a quantifier over every key
// states of one is decided where it holds no key but those it was given.
CPPL_TEST(a_goal_over_collections_is_refuted_by_the_keys_they_hold) {
    const k::Type members = k::Type::value("cppl:math:lookup", {k::Type{kI32}, k::Type{k::kBoolean}});
    const k::Type set = k::Type::value("cppl:math:set:int", {members});
    const auto contains = [&](std::uint32_t collection, k::Term key, k::Wide answer) {
        return equal(k::kBoolean, k::Term::element(members, k::Term::project(set, 0, var(collection)), std::move(key)),
                     lit(k::kBoolean, answer));
    };
    // forall s. (forall k. contains(s, k) -> k >= 1) -> !contains(s, key)
    const auto positive =
        over(kI32, k::Proposition::implication(contains(1, var(0), 1),
                                               holds(k::PrimOp::GreaterEqual, kI32, var(0), lit(kI32, 1))));
    const auto excludes = [&](k::Wide key) {
        return k::Proposition::for_all(set, k::Proposition::implication(positive, contains(0, lit(kI32, key), 0)));
    };
    const auto found = search(excludes(3), {"s"});
    CPPL_CHECK(found.has_value());
    CPPL_CHECK_EQ(a::describe(*found), std::string("the goal is false when contains(s, 3) = 1, where no set or map "
                                                   "holds another key"));
    CPPL_CHECK(!search(excludes(0), {"s"}).has_value());

    const k::Type table = k::Type::value("cppl:math:lookup", {k::Type{kI32}, k::Type{kI32}});
    const k::Term observed = k::Term::element(table, var(0), lit(kI32, 0));
    CPPL_CHECK(search(k::Proposition::for_all(table, equal(kI32, observed, lit(kI32, 5)))).has_value());
    CPPL_CHECK(!search(k::Proposition::for_all(table, equal(kI32, observed, observed))).has_value());
}

// What a quantifier over an object states is decided by the parts it reads, each
// over its whole range.
CPPL_TEST(a_nested_quantifier_over_an_object_is_decided_through_its_parts) {
    const k::Type point = k::Type::value("Point", {k::Type{kI32}, k::Type{kI32}});
    const auto at = [&](std::uint32_t part, std::uint32_t variable) {
        return k::Term::project(point, part, var(variable));
    };
    const auto below = [](k::Term left, k::Term right) {
        return holds(k::PrimOp::Less, kI32, std::move(left), std::move(right));
    };
    // forall n. (forall p. p.0 < 10 -> p.0 < n) -> claimed < n
    const auto bounded = [&](k::Wide claimed) {
        return over(kI32, k::Proposition::implication(
                              k::Proposition::for_all(point, k::Proposition::implication(below(at(0, 0), lit(kI32, 10)),
                                                                                         below(at(0, 0), var(1)))),
                              below(lit(kI32, claimed), var(0))));
    };
    const auto found = search(bounded(20), {"n"});
    CPPL_CHECK(found.has_value());
    CPPL_CHECK(found->assignments[0].value >= 10);
    CPPL_CHECK(found->assignments[0].value <= 20);
    CPPL_CHECK(!search(bounded(9), {"n"}).has_value());
    // forall n. (exists p. p.0 == n && p.1 == 7) -> n == 3
    {
        const auto shown = k::Proposition::exists(
            point, k::Proposition::conjunction(equal(kI32, at(0, 0), var(1)), equal(kI32, at(1, 0), lit(kI32, 7))));
        CPPL_CHECK(search(over(kI32, k::Proposition::implication(shown, equal(kI32, var(0), lit(kI32, 3)))), {"n"})
                       .has_value());
    }
    // forall n. exists p. p.0 < n && n < p.0: no object is on both sides of n.
    CPPL_CHECK(search(over(kI32, k::Proposition::exists(point, k::Proposition::conjunction(below(at(0, 0), var(1)),
                                                                                           below(var(1), at(0, 0))))))
                   .has_value());
    // forall q. (forall p. p.0 == q.0 -> p.1 == q.1 -> p == q) -> false: an object
    // with the members of another need not be it, so the premise is not known.
    {
        const auto agreeing = k::Proposition::for_all(
            point,
            k::Proposition::implication(equal(kI32, at(0, 0), at(0, 1)),
                                        k::Proposition::implication(equal(kI32, at(1, 0), at(1, 1)),
                                                                    k::Proposition::equality(point, var(0), var(1)))));
        CPPL_CHECK(
            !search(k::Proposition::for_all(point, k::Proposition::implication(agreeing, k::Proposition::falsity())))
                 .has_value());
    }
}

// CEX-001. A quantified key may agree in every observed field with a
// known object. The known object's table entry then says nothing about
// the other key, even though the lookup of that exact object is settled.
CPPL_TEST(a_known_table_entry_does_not_settle_every_object_with_the_same_parts) {
    const k::Context context;
    const auto key = k::Type::value("Tag", {k::Type{k::kBoolean}});
    const auto table = k::Type::value("cppl:math:lookup", {key, k::Type{kI32}});
    const std::vector<const k::Type*> binders{&table, &key};
    const a::Literals literals;
    const a::CounterexampleLimits limits;
    a::Model model(context, binders, literals, limits);
    const auto tag_zero = equal(k::kBoolean, k::Term::project(key, 0, var(0)), lit(k::kBoolean, 0));
    const auto entry = [&](std::uint32_t binder) {
        return equal(kI32, k::Term::element(table, var(binder), var(0)), lit(kI32, 7));
    };
    CPPL_CHECK(model.settle(tag_zero, 2));
    CPPL_CHECK(model.settle(entry(1), 2));
    CPPL_CHECK(model.evaluate(entry(1), 2) == a::Truth::True);
    const auto all = k::Proposition::for_all(key, k::Proposition::implication(tag_zero, entry(2)));
    CPPL_CHECK(model.evaluate(all, 2) == a::Truth::Unknown);
}

// An object and a float are keys as integers are: one by its parts, the other by
// its bits.
CPPL_TEST(a_key_that_is_an_object_or_a_float_is_told_apart_by_what_it_holds) {
    const auto set_of = [](const std::string& name, const k::Type& key) {
        return k::Type::value("cppl:math:set:" + name,
                              {k::Type::value("cppl:math:lookup", {key, k::Type{k::kBoolean}})});
    };
    const auto contains = [](const k::Type& set, std::uint32_t collection, k::Term key, k::Wide answer) {
        const k::Type members = std::get<k::ValueType>(set.node).projections.front();
        return equal(k::kBoolean, k::Term::element(members, k::Term::project(set, 0, var(collection)), std::move(key)),
                     lit(k::kBoolean, answer));
    };
    const k::Type point = k::Type::value("Point", {k::Type{kI32}, k::Type{kI32}});
    const k::Type points = set_of("point", point);
    const auto row_at_least = [&](k::Wide least) {
        return holds(k::PrimOp::GreaterEqual, kI32, k::Term::project(point, 0, var(0)), lit(kI32, least));
    };
    // forall s. (forall k. contains(s, k) -> k.0 >= 1) -> forall p. contains(s, p) -> p.0 >= least
    const auto claimed = [&](k::Wide least) {
        return k::Proposition::for_all(
            points, k::Proposition::implication(
                        k::Proposition::for_all(
                            point, k::Proposition::implication(contains(points, 1, var(0), 1), row_at_least(1))),
                        k::Proposition::for_all(
                            point, k::Proposition::implication(contains(points, 1, var(0), 1), row_at_least(least)))));
    };
    const auto found = search(claimed(2), {"s", "p"});
    CPPL_CHECK(found.has_value());
    CPPL_CHECK(found->closed);
    CPPL_CHECK_EQ(found->assignments.size(), std::size_t{3});
    CPPL_CHECK(a::describe(*found).find("contains(s, {1, ") != std::string::npos);
    CPPL_CHECK(!search(claimed(1), {"s", "p"}).has_value());

    const k::Type f64 = k::Type::floating(k::FloatFormat::Binary64);
    const k::Type floats = set_of("double", f64);
    const k::Term one = k::Term::float_literal(k::FloatFormat::Binary64, 0x3ff0000000000000ULL);
    const k::Term two = k::Term::float_literal(k::FloatFormat::Binary64, 0x4000000000000000ULL);
    // forall s. (forall x. contains(s, x) -> x == 1.0) -> !contains(s, key)
    const auto excludes = [&](const k::Term& key) {
        const auto only_one =
            k::Proposition::for_all(f64, k::Proposition::implication(contains(floats, 1, var(0), 1),
                                                                     k::Proposition::equality(f64, var(0), one)));
        return k::Proposition::for_all(floats, k::Proposition::implication(only_one, contains(floats, 0, key, 0)));
    };
    CPPL_CHECK(search(excludes(one), {"s"}).has_value());
    CPPL_CHECK(!search(excludes(two), {"s"}).has_value());
}

// A premise over every value of a type is decided between the values it is
// tried at as well: forall n. (forall i. i < n -> i < 1000) -> n < 900.
CPPL_TEST(a_quantifier_over_a_wide_range_is_decided_by_regions) {
    const auto below = [](k::Term left, k::Term right) {
        return holds(k::PrimOp::Less, kU32, std::move(left), std::move(right));
    };
    const auto bounded = [&](k::Wide claimed) {
        return over(kU32,
                    k::Proposition::implication(
                        over(kU32, k::Proposition::implication(below(var(0), var(1)), below(var(0), lit(kU32, 1000)))),
                        below(var(0), lit(kU32, claimed))));
    };
    const auto found = search(bounded(900), {"n"});
    CPPL_CHECK(found.has_value());
    CPPL_CHECK(found->assignments[0].value >= 900);
    CPPL_CHECK(found->assignments[0].value <= 1000);
    CPPL_CHECK(!search(bounded(1001), {"n"}).has_value());
}

// Members, elements and equations: the search reads what the goal reads.
CPPL_TEST(a_goal_over_values_with_observations_is_refuted_through_them) {
    const k::Type point = k::Type::value("Point", {k::Type{kI32}, k::Type{kI32}});
    const auto x = [&](k::Term subject) {
        return k::Term::project(point, 0, std::move(subject));
    };
    const auto y = [&](k::Term subject) {
        return k::Term::project(point, 1, std::move(subject));
    };
    // forall p: Point. False is false whatever p is.
    {
        const auto found = search(k::Proposition::for_all(point, k::Proposition::falsity()), {"p"});
        CPPL_CHECK(found.has_value());
        CPPL_CHECK_EQ(a::describe(*found), std::string("the goal is false"));
    }
    // forall p. p.0 == 1000 -> p.1 != 7
    {
        const auto found =
            search(k::Proposition::for_all(
                       point, k::Proposition::implication(equal(kI32, x(var(0)), lit(kI32, 1000)),
                                                          holds(k::PrimOp::NotEqual, kI32, y(var(0)), lit(kI32, 7)))),
                   {"p"});
        CPPL_CHECK(found.has_value());
        CPPL_CHECK_EQ(a::describe(*found), std::string("the goal is false when p.0 = 1000, p.1 = 7"));
    }
    // forall p q. q == p -> p.0 == 41 -> q.0 == 42: an equality of values makes
    // every observation of one the same observation of the other.
    {
        const auto found =
            search(k::Proposition::for_all(
                       point, k::Proposition::for_all(
                                  point, k::Proposition::implication(
                                             k::Proposition::equality(point, var(0), var(1)),
                                             k::Proposition::implication(equal(kI32, x(var(1)), lit(kI32, 41)),
                                                                         equal(kI32, x(var(0)), lit(kI32, 42)))))),
                   {"p", "q"});
        CPPL_CHECK(found.has_value());
        CPPL_CHECK_EQ(a::describe(*found), std::string("the goal is false when p.0 = 41"));
    }
    // The same premise makes the matching claim hold.
    CPPL_CHECK(!search(k::Proposition::for_all(
                           point, k::Proposition::for_all(point, k::Proposition::implication(
                                                                     k::Proposition::equality(point, var(0), var(1)),
                                                                     equal(kI32, x(var(1)), x(var(0)))))))
                    .has_value());
    // Two values are refuted equal by one member that differs.
    CPPL_CHECK(search(k::Proposition::for_all(
                          point, k::Proposition::for_all(point, k::Proposition::equality(point, var(1), var(0)))))
                   .has_value());
    // forall a i. i < 4 -> i > 2 -> a[i] == 0
    {
        const k::Type four = k::Type::indexed(k::Type{kI32}, 4);
        const auto found =
            search(k::Proposition::for_all(
                       four, over(kU32, k::Proposition::implication(
                                            holds(k::PrimOp::Less, kU32, var(0), lit(kU32, 4)),
                                            k::Proposition::implication(
                                                holds(k::PrimOp::Greater, kU32, var(0), lit(kU32, 2)),
                                                equal(kI32, k::Term::element(four, var(1), var(0)), lit(kI32, 0)))))),
                   {"a", "i"});
        CPPL_CHECK(found.has_value());
        CPPL_CHECK_EQ(found->assignments.size(), std::size_t{2});
        CPPL_CHECK_EQ(found->assignments[0].name, std::string("a[3]"));
        CPPL_CHECK(found->assignments[0].value != 0);
        CPPL_CHECK(found->assignments[1].value == 3);
    }
}

// Premises that meet only away from every candidate value are met by solving
// them, and a variable the goal does not read is left out.
CPPL_TEST(premises_away_from_every_edge_are_solved) {
    // forall x y unused. x + y == 1000 -> x > 650 -> y < bound
    const auto claim = [](k::Wide bound) {
        const auto sum = equal(kZ, prim(k::PrimOp::AddWrap, kZ, {var(2), var(1)}), lit(kZ, 1000));
        const auto great = holds(k::PrimOp::Greater, kZ, var(2), lit(kZ, 650));
        const auto small = holds(k::PrimOp::Less, kZ, var(1), lit(kZ, bound));
        return over(kZ,
                    over(kZ, over(kI32, k::Proposition::implication(sum, k::Proposition::implication(great, small)))));
    };
    const auto found = search(claim(300), {"x", "y", "unused"});
    CPPL_CHECK(found.has_value());
    CPPL_CHECK_EQ(found->assignments.size(), std::size_t{2});
    const k::Wide x = found->assignments[0].value;
    const k::Wide y = found->assignments[1].value;
    CPPL_CHECK(x + y == 1000);
    CPPL_CHECK(x > 650);
    CPPL_CHECK(y >= 300);
    // y is at most 349 under the same premises, so nothing refutes that.
    CPPL_CHECK(!search(claim(350)).has_value());
}

// The search is bounded by counts, so it stops where its limits say and its
// answer never depends on how fast it ran.
CPPL_TEST(the_search_stops_at_its_limits) {
    // Refuted only at x = INT_MAX, the eighth candidate.
    const k::Proposition goal = over(kI32, holds(k::PrimOp::AddFits, kI32, var(0), lit(kI32, 1)));
    a::CounterexampleLimits few;
    few.max_assignments = 3;
    few.max_nodes = 1;
    CPPL_CHECK(!search(goal, {}, few).has_value());
    a::CounterexampleLimits starved;
    starved.max_normalizations = 2;
    CPPL_CHECK(!search(goal, {}, starved).has_value());
    a::CounterexampleLimits narrow;
    narrow.max_binders = 0;
    CPPL_CHECK(!search(goal, {}, narrow).has_value());

    // Twenty quantifiers: the combinations are trimmed to the budget and miss
    // the one value, which the search through what the goal reads meets.
    k::Proposition wide = holds(k::PrimOp::AddFits, kI32, var(0), lit(kI32, 1));
    for (int binder = 0; binder < 20; ++binder) {
        wide = over(kI32, std::move(wide));
    }
    a::CounterexampleLimits combinations;
    combinations.max_nodes = 0;
    CPPL_CHECK(!search(wide, {}, combinations).has_value());
    const auto found = search(wide);
    CPPL_CHECK(found.has_value());
    CPPL_CHECK_EQ(a::describe(*found), std::string("the goal is false when binder 20 = 2147483647"));
    // The same search twice gives the same answer.
    const auto again = search(wide);
    CPPL_CHECK(again.has_value());
    CPPL_CHECK_EQ(a::describe(*found), a::describe(*again));
}

CPPL_TEST(a_definition_is_unfolded_by_the_kernel_normalizer) {
    k::Context context;
    k::Definition increment;
    increment.id = k::DefId{1};
    increment.name = "increment";
    increment.parameters = {k::Type{kU32}};
    increment.result = k::Type{kU32};
    increment.body = prim(k::PrimOp::AddWrap, kU32, {var(0), lit(kU32, 1)});
    CPPL_CHECK(context.define(std::move(increment)).has_value());
    const k::Proposition goal =
        over(kU32, k::Proposition::equality(k::Type{kU32}, k::Term::call(k::DefId{1}, {var(0)}), var(0)));
    const auto found = a::find_counterexample(context, goal, {"x"});
    CPPL_CHECK(found.has_value());
    CPPL_CHECK_EQ(a::describe(*found), std::string("the goal is false when x = 0"));
    // increment(x) != x holds everywhere, and is never refuted.
    const k::Proposition holds_everywhere =
        over(kU32, holds(k::PrimOp::NotEqual, kU32, k::Term::call(k::DefId{1}, {var(0)}), var(0)));
    CPPL_CHECK(!a::find_counterexample(context, holds_everywhere, {"x"}).has_value());
}

// SPEC: CEX-001, FLOAT-001. NaN makes the C++ equality false. Logical
// equality is still reflexive at the same encoding.
CPPL_TEST(float_witnesses_use_the_canonical_encoding_and_the_requested_comparison) {
    for (const auto format : {k::FloatFormat::Binary32, k::FloatFormat::Binary64}) {
        const auto type = k::Type::floating(format);
        const auto cpp_equal = k::Term::float_primitive(k::FloatOp::FEq, type, {var(0), var(0)});
        const auto formula = k::Proposition::equality(k::Type{k::kBoolean}, cpp_equal, lit(k::kBoolean, 1));
        const auto found = search(k::Proposition::for_all(type, formula), {"input"});
        CPPL_CHECK(found.has_value());
        CPPL_CHECK_EQ(found->assignments.size(), std::size_t{1});
        CPPL_CHECK(found->assignments.front().type == type);
        const auto bits = format == k::FloatFormat::Binary32 ? 0x7fc00000ULL : 0x7ff8000000000000ULL;
        CPPL_CHECK(found->assignments.front().value == k::Wide{bits});
        CPPL_CHECK(!search(k::Proposition::for_all(type, k::Proposition::equality(type, var(0), var(0)))));
    }
}

CPPL_TEST(mathematical_integer_candidates_do_not_overflow_at_the_representation_limit) {
    for (const auto endpoint : {-k::kUnboundedMagnitude, k::kUnboundedMagnitude}) {
        const auto z = k::kMathInteger;
        const auto found = search(over(z, holds(k::PrimOp::NotEqual, z, var(0), lit(z, endpoint))));
        CPPL_CHECK(found.has_value());
        CPPL_CHECK(found->assignments.front().value == endpoint);
    }
}

// Through verification: an unproven obligation's diagnostic carries the
// counterexample, its verdict stays UNRESOLVED, and a proven one gets none.
// SPEC: CEX-001, CEX-002
CPPL_TEST(a_counterexample_is_a_note_and_never_a_verdict) {
    cppl::obligations::Program program;
    cppl::obligations::Obligation refuted;
    refuted.subject = "overflows";
    refuted.binder_names = {"x"};
    refuted.goal = over(kI32, holds(k::PrimOp::AddFits, kI32, var(0), lit(kI32, 1)));
    program.obligations.push_back(refuted);
    cppl::obligations::Obligation proven;
    proven.subject = "reflexive";
    proven.binder_names = {"x"};
    proven.goal = over(kI32, k::Proposition::equality(k::Type{kI32}, var(0), var(0)));
    program.obligations.push_back(proven);

    cppl::diagnostics::Engine engine;
    const auto results = a::verify(program, engine);
    CPPL_CHECK_EQ(results.size(), std::size_t{2});
    CPPL_CHECK(results[0].verdict.status() == cppl::obligations::Status::Unresolved);
    CPPL_CHECK_EQ(results[0].counterexample, std::string("the goal is false when x = 2147483647"));
    CPPL_CHECK(results[1].verdict.is_proven());
    CPPL_CHECK(results[1].counterexample.empty());

    CPPL_CHECK_EQ(engine.diagnostics().size(), std::size_t{1});
    const auto& detail = engine.diagnostics().front().proof;
    CPPL_CHECK(detail.has_value());
    CPPL_CHECK_EQ(detail->status, std::string("UNRESOLVED"));
    const auto check_witness = [](const std::optional<cppl::diagnostics::CounterexampleSearch>& search) {
        CPPL_CHECK(search.has_value());
        if (!search)
            return;
        CPPL_CHECK(!search->closed_collections);
        CPPL_CHECK(search->assignments.has_value());
        if (!search->assignments)
            return;
        CPPL_CHECK_EQ(search->assignments->size(), std::size_t{1});
        if (!search->assignments->empty())
            CPPL_CHECK_EQ(search->assignments->front().value, std::string("2147483647"));
    };
    check_witness(detail->search);
    check_witness(results[0].search);
    CPPL_CHECK(!results[1].search);
    CPPL_CHECK_EQ(detail->binders.size(), std::size_t{1});
    CPPL_CHECK_EQ(detail->binders.front().name, std::string("x"));
    CPPL_CHECK(!detail->to_prove.empty());
    bool noted = false;
    for (const cppl::diagnostics::Note& note : engine.diagnostics().front().notes) {
        noted = noted || note.message == "counterexample: the goal is false when x = 2147483647";
    }
    CPPL_CHECK(noted);
}
