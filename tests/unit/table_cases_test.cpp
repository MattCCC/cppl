// Premises taken apart into the sides arithmetic and a table's analysis read
// (compiler/automation/src/boolean_cases.hpp, RFC 0033): a conjunction is taken
// apart where it is first offered and not again, so a side supposed on its own
// costs one entry rather than its every part. And which goals begin a table's
// analysis, and what it supposes before taking cases
// (compiler/automation/src/tables.hpp, SPEC.md VERIFIED-008), over a search
// that proves nothing, so only what the analysis begins and supposes is read.

#include "boolean_cases.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"
#include "scope.hpp"
#include "tables.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

namespace {

namespace k = cppl::kernel;
namespace a = cppl::automation;

constexpr k::IntType kI32{32, k::Signedness::Signed};

k::Proposition equal(k::Wide left, k::Wide right) {
    return k::Proposition::equality(k::Type{kI32}, k::Term::literal(kI32, left), k::Term::literal(kI32, right));
}

k::ProofTerm hypothesis(std::uint32_t index) {
    return k::ProofTerm::hypothesis(k::HypothesisIndex{index});
}

std::size_t count(const a::Scope& available, const k::Proposition& proposition) {
    std::size_t found = 0;
    for (const auto& entry : available) {
        found += entry.proposition == proposition ? 1U : 0U;
    }
    return found;
}

CPPL_TEST(a_conjunction_is_taken_apart_down_to_its_sides) {
    const k::Proposition inner = k::Proposition::conjunction(equal(1, 1), equal(2, 2));
    const k::Proposition outer = k::Proposition::conjunction(inner, equal(3, 3));
    a::Scope available;
    a::offer_sides(a::InScope{outer, 0}, available);
    CPPL_CHECK(available.size() == 5U);
    CPPL_CHECK(available[0].proposition == outer);
    CPPL_CHECK(available[1].proposition == inner);
    CPPL_CHECK(a::evidence_of(available, 1) == k::ProofTerm::conjunction_elimination(outer, hypothesis(0), false));
    CPPL_CHECK(available[4].proposition == equal(3, 3));
    CPPL_CHECK(a::evidence_of(available, 4) == k::ProofTerm::conjunction_elimination(outer, hypothesis(0), true));
}

CPPL_TEST(derived_sides_keep_their_own_premise_alive) {
    const auto premise = equal(1, 1);
    const auto sides = k::Proposition::conjunction(equal(2, 2), equal(3, 3));
    const auto rule = k::Proposition::implication(premise, sides);
    const auto scope =
        a::scope_of(std::make_shared<const std::vector<k::Proposition>>(std::vector<k::Proposition>{rule, premise}));
    CPPL_CHECK(scope.size() == 5U);
    const auto proof = k::ProofTerm::implication_elimination(rule, hypothesis(1), hypothesis(0));
    CPPL_CHECK(a::proof_in_scope(scope, equal(2, 2)) == k::ProofTerm::conjunction_elimination(sides, proof, false));
    CPPL_CHECK(a::proof_in_scope(scope, equal(3, 3)) == k::ProofTerm::conjunction_elimination(sides, proof, true));

    const auto copy = a::scope_of(
        std::make_shared<const std::vector<k::Proposition>>(std::vector<k::Proposition>{rule, premise, equal(3, 3)}));
    CPPL_CHECK(a::proof_in_scope(copy, equal(3, 3)) == hypothesis(0));
    const auto kept = a::InScope{rule, 1}.conclusion(0, 1).side(2, true);
    CPPL_CHECK(kept.proposition == equal(3, 3));
}

CPPL_TEST(a_conjunction_offered_again_is_not_taken_apart_again) {
    const k::Proposition inner = k::Proposition::conjunction(equal(1, 1), equal(2, 2));
    const k::Proposition outer = k::Proposition::conjunction(inner, equal(3, 3));
    a::Scope available;
    a::offer_sides(a::InScope{outer, 2}, available);
    // The side `inner` supposed on its own, and one of its sides too.
    a::offer_sides(a::InScope{inner, 1}, available);
    a::offer_sides(a::InScope{equal(1, 1), 0}, available);
    CPPL_CHECK(available.size() == 7U);
    CPPL_CHECK(count(available, inner) == 2U);
    CPPL_CHECK(count(available, equal(1, 1)) == 2U);
    CPPL_CHECK(count(available, equal(2, 2)) == 1U);
    CPPL_CHECK(available[5].proposition == inner && a::evidence_of(available, 5) == hypothesis(1));
    CPPL_CHECK(available[6].proposition == equal(1, 1) && a::evidence_of(available, 6) == hypothesis(0));
}

// The premises in scope and every proposition supposed, in order.
struct Scope {
    std::vector<k::Proposition> premises;
    std::vector<k::Proposition> supposed;
};

a::BooleanSearch proving_nothing(Scope& scope) {
    return a::BooleanSearch{[&scope] { return scope.premises; },
                            [&scope](k::Proposition premise, const std::function<std::optional<k::ProofTerm>()>& body)
                                -> std::optional<k::ProofTerm> {
                                scope.supposed.push_back(premise);
                                scope.premises.push_back(std::move(premise));
                                auto result = body();
                                scope.premises.pop_back();
                                return result;
                            },
                            [](const k::Proposition&) -> std::optional<k::ProofTerm> { return std::nullopt; },
                            [](const k::Proposition&) -> std::optional<k::ProofTerm> { return std::nullopt; }};
}

k::Term variable(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

k::Proposition equates(std::uint32_t index, k::Wide value) {
    return k::Proposition::equality(k::Type{kI32}, variable(index), k::Term::literal(kI32, value));
}

// `#0 == value -> #1 == value`: a case on the subject `#0`, stating `#1`.
k::Proposition a_case(k::Wide value) {
    return k::Proposition::implication(equates(0, value), equates(1, value));
}

k::Proposition bounds_the_subject() {
    return k::predicate(k::Term::primitive(k::PrimOp::LessEqual, kI32, {variable(0), k::Term::literal(kI32, 1)}), true);
}

// How many analyses `goal` begins over the table `#0 == 0 -> #1 == 0`,
// `#0 == 1 -> #1 == 1`.
std::size_t analyses_begun(const k::Proposition& goal) {
    Scope scope{{a_case(0), a_case(1)}, {}};
    a::BooleanBudget budget;
    CPPL_CHECK(!a::table_case_split(goal, proving_nothing(scope), budget));
    return budget.tables;
}

CPPL_TEST(a_goal_mentioning_what_a_case_states_begins_an_analysis) {
    CPPL_CHECK(analyses_begun(equates(1, 1)) == 1U);
}

CPPL_TEST(a_goal_bounding_the_subject_begins_an_analysis) {
    CPPL_CHECK(analyses_begun(bounds_the_subject()) == 1U);
}

CPPL_TEST(a_goal_mentioning_neither_the_subject_nor_what_a_case_states_begins_none) {
    CPPL_CHECK(analyses_begun(equates(2, 5)) == 0U);
}

CPPL_TEST(a_goal_equating_the_subject_with_a_literal_begins_none) {
    // The shape of a case's premise, as an implication's use attempts it.
    CPPL_CHECK(analyses_begun(equates(0, 7)) == 0U);
}

k::Proposition compares(k::PrimOp op, k::Wide value, bool holds = true) {
    return k::predicate(k::Term::primitive(op, kI32, {variable(0), k::Term::literal(kI32, value)}), holds);
}

// What an analysis of `cases` begun for `#1 == 1` first supposes.
std::vector<k::Proposition> supposed_for(std::vector<k::Proposition> cases, std::size_t begun = 1) {
    Scope scope{std::move(cases), {}};
    a::BooleanBudget budget;
    CPPL_CHECK(!a::table_case_split(equates(1, 1), proving_nothing(scope), budget));
    CPPL_CHECK(budget.tables == begun);
    return scope.supposed;
}

CPPL_TEST(a_table_of_ranges_is_cut_where_its_premises_change) {
    // `#0 < 10`, `10 <= #0 && #0 < 20` and `#0 >= 20` change at 9 and at 19.
    const k::Proposition middle =
        k::Proposition::conjunction(compares(k::PrimOp::GreaterEqual, 10), compares(k::PrimOp::Less, 20));
    const auto supposed =
        supposed_for({k::Proposition::implication(compares(k::PrimOp::Less, 10), equates(1, 1)),
                      k::Proposition::implication(middle, equates(1, 2)),
                      k::Proposition::implication(compares(k::PrimOp::GreaterEqual, 20), equates(1, 3))});
    CPPL_CHECK(!supposed.empty());
    CPPL_CHECK(supposed.front() == compares(k::PrimOp::LessEqual, 9));
}

CPPL_TEST(a_single_cut_or_a_cut_at_the_greatest_value_begins_no_analysis) {
    const auto all = [](k::PrimOp op, k::Wide value) {
        return k::Proposition::implication(compares(op, value), equates(1, 1));
    };
    CPPL_CHECK(supposed_for({all(k::PrimOp::Less, 10), all(k::PrimOp::GreaterEqual, 10)}, 0).empty());
    CPPL_CHECK(supposed_for({all(k::PrimOp::Less, 10), all(k::PrimOp::LessEqual, 2147483647)}, 0).empty());
    CPPL_CHECK(supposed_for({all(k::PrimOp::Less, 10), all(k::PrimOp::Less, -2147483647 - 1)}, 0).empty());
}

CPPL_TEST(a_goal_comparing_only_the_subject_of_ranges_begins_none) {
    Scope scope{{k::Proposition::implication(compares(k::PrimOp::Less, 10), equates(1, 1)),
                 k::Proposition::implication(compares(k::PrimOp::Less, 20), equates(1, 2))},
                {}};
    a::BooleanBudget budget;
    CPPL_CHECK(!a::table_case_split(bounds_the_subject(), proving_nothing(scope), budget));
    CPPL_CHECK(budget.tables == 0U);
}

CPPL_TEST(a_connected_premise_is_decided_part_by_part) {
    const k::Proposition premise = k::Proposition::conjunction(equates(2, 3), equates(3, 4));
    Scope scope{{k::Proposition::implication(premise, equates(1, 1))}, {}};
    a::BooleanBudget budget;
    CPPL_CHECK(!a::connected_case_split(equates(1, 1), proving_nothing(scope), budget));
    CPPL_CHECK(budget.connected == 1U);
    CPPL_CHECK(!budget.connecting);
    CPPL_CHECK(scope.supposed.size() == 2U);
    CPPL_CHECK(scope.supposed[0] == equates(2, 3));
    CPPL_CHECK(scope.supposed[1] == equates(3, 4));
    // A conclusion about something else decides nothing of this goal.
    CPPL_CHECK(!a::connected_case_split(equates(0, 1), proving_nothing(scope), budget));
    CPPL_CHECK(budget.connected == 1U);
}

CPPL_TEST(each_conjunction_in_scope_is_supposed_side_by_side_before_cases) {
    const k::Proposition both = k::Proposition::conjunction(equates(2, 3), equates(3, 4));
    Scope scope{{both, a_case(0), a_case(1)}, {}};
    a::BooleanBudget budget;
    CPPL_CHECK(!a::table_case_split(bounds_the_subject(), proving_nothing(scope), budget));
    CPPL_CHECK(scope.supposed.size() >= 2U);
    CPPL_CHECK(scope.supposed[0] == equates(2, 3));
    CPPL_CHECK(scope.supposed[1] == equates(3, 4));
}

CPPL_TEST(cases_concluded_from_a_premise_in_scope_are_supposed_before_cases) {
    const k::Proposition cases = k::Proposition::conjunction(a_case(0), a_case(1));
    const k::Proposition guarded = k::Proposition::implication(equates(2, 1), cases);
    Scope scope{{equates(2, 1), guarded}, {}};
    a::BooleanBudget budget;
    CPPL_CHECK(!a::table_case_split(bounds_the_subject(), proving_nothing(scope), budget));
    CPPL_CHECK(budget.tables == 1U);
    CPPL_CHECK(scope.supposed.size() >= 3U);
    CPPL_CHECK(scope.supposed[0] == cases);
    CPPL_CHECK(scope.supposed[1] == a_case(0));
    CPPL_CHECK(scope.supposed[2] == a_case(1));
}

CPPL_TEST(cases_under_a_premise_not_in_scope_begin_no_analysis) {
    const k::Proposition cases = k::Proposition::conjunction(a_case(0), a_case(1));
    Scope scope{{k::Proposition::implication(equates(2, 1), cases)}, {}};
    a::BooleanBudget budget;
    CPPL_CHECK(!a::table_case_split(bounds_the_subject(), proving_nothing(scope), budget));
    CPPL_CHECK(budget.tables == 0U);
    CPPL_CHECK(std::ranges::none_of(scope.supposed, [&](const k::Proposition& one) { return one == cases; }));
}

} // namespace
