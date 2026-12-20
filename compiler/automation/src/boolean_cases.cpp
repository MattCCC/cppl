#include "boolean_cases.hpp"

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "float_lemmas.hpp"
#include "membership.hpp"
#include "scope.hpp"
#include "tables.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <set>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;

// Case analyses one proof search may open on comparisons. Each one doubles the
// work below it, and they are attempted only where nothing else closed a goal,
// so a failing search spends a bounded amount on them.
constexpr std::size_t kMaxBooleanSplits = 8;
// Of those, how many may be open around one goal at once.
constexpr std::size_t kMaxOpenBooleanSplits = 3;
// Premises and goals one proof search may restate with a comparison's value in
// its place.
constexpr std::size_t kMaxRestatedPremises = 16;

Scope in_scope(const BooleanSearch& search) {
    const std::vector<k::Proposition> premises = search.premises();
    Scope available;
    for (std::size_t index = 0; index < premises.size(); ++index) {
        offer_sides(InScope{premises[index], static_cast<std::uint32_t>(premises.size() - 1 - index)}, available);
    }
    return available;
}

// A comparison, or a representability test, which is a boolean the same way
// (`__builtin_add_overflow` returns one, SPEC.md ARITH-015).
bool is_compared(const k::Term& term) {
    const auto* primitive = std::get_if<k::Prim>(&term.node);
    return primitive != nullptr && (k::is_comparison(primitive->op) || k::is_representability(primitive->op)) &&
           primitive->arguments.size() == 2;
}

// The comparisons `term` computes as values, leftmost first. The condition of
// a selection is not one: a case analysis on the selection takes it apart.
void comparisons_in(const k::Term& term, std::vector<k::Term>& found) {
    if (is_compared(term)) {
        if (std::ranges::find(found, term) == found.end()) {
            found.push_back(term);
        }
        return;
    }
    if (const auto* call = std::get_if<k::Call>(&term.node)) {
        for (const k::Term& argument : call->arguments) {
            comparisons_in(argument, found);
        }
    } else if (const auto* primitive = std::get_if<k::Prim>(&term.node)) {
        for (std::size_t index = 0; index < primitive->arguments.size(); ++index) {
            if (primitive->op != k::PrimOp::Select || index != 0) {
                comparisons_in(primitive->arguments[index], found);
            }
        }
    }
}

// The comparison whose truth, `c == true` or `c == false`, possibly negated,
// an equality states: arithmetic already reads it as the comparison holding or
// failing.
const k::Prim* stated_truth(const k::Eq& equality) {
    if (!(equality.type == k::Type{k::kBoolean})) {
        return nullptr;
    }
    const bool literal_right = std::holds_alternative<k::Literal>(equality.rhs.node);
    if (!literal_right && !std::holds_alternative<k::Literal>(equality.lhs.node)) {
        return nullptr;
    }
    const k::Term* side = literal_right ? &equality.lhs : &equality.rhs;
    while (const auto* primitive = std::get_if<k::Prim>(&side->node)) {
        if (primitive->op != k::PrimOp::Not || primitive->arguments.size() != 1) {
            break;
        }
        side = &primitive->arguments[0];
    }
    return is_compared(*side) ? &std::get<k::Prim>(side->node) : nullptr;
}

// The comparison or membership an equality states to hold.
const k::Term* stated_holding(const k::Eq& equality) {
    const auto* literal = std::get_if<k::Literal>(&equality.rhs.node);
    const auto* primitive = std::get_if<k::Prim>(&equality.lhs.node);
    if (!(equality.type == k::Type{k::kBoolean}) || literal == nullptr || literal->value != 1) {
        return nullptr;
    }
    const bool comparison = primitive && primitive->arguments.size() == 2 && k::is_comparison(primitive->op);
    return comparison || is_boolean_lookup(equality.lhs) ? &equality.lhs : nullptr;
}

// A negative guard can also select a computed result, as in
// x != limit || x + 1 == 0. Split on the underlying comparison, so the
// equal branch has exactly the premise arithmetic needs. Both branches
// still owe the whole goal. This doesn't enumerate arbitrary disjuncts.
const k::Term* result_guard(const k::Or& either) {
    const auto* guard = std::get_if<k::Eq>(&either.left->node);
    const auto* result = std::get_if<k::Eq>(&either.right->node);
    if (!guard || !result || guard->type != k::Type{k::kBoolean} || !result->type.is_integer() ||
        (!std::holds_alternative<k::Prim>(result->lhs.node) && !std::holds_alternative<k::Prim>(result->rhs.node)))
        return nullptr;
    const auto* literal = std::get_if<k::Literal>(&guard->rhs.node);
    const auto* test = std::get_if<k::Prim>(&guard->lhs.node);
    if (!literal || literal->value != 0 || !test || test->op != k::PrimOp::Equal || test->arguments.size() != 2 ||
        !k::is_machine(test->type) || result->type != k::Type{test->type})
        return nullptr;
    return &guard->lhs;
}

// The comparisons the sides of a disjunction state to hold, under its
// conjunctions: which side holds may turn on one, as `(r > 0 && a > M - r) ||
// (r < 0 && a < m - r)` turns on `r > 0`. One a side states to fail, as
// `x != 0` states `x == 0` false, needs a computed result to guard.
// Thus `x == 0 || x != 0` is not built from a
// split the goal itself spells (`tests/e2e/disjunction.sh`).
void stated_in_sides(const k::Proposition& proposition, std::vector<k::Term>& found, unsigned depth) {
    if (depth > kMaxOpenBooleanSplits * 4) {
        return;
    }
    if (const auto* either = std::get_if<k::Or>(&proposition.node)) {
        if (const auto* guard = result_guard(*either); guard && !std::ranges::contains(found, *guard))
            found.push_back(*guard);
        stated_in_sides(*either->left, found, depth + 1);
        stated_in_sides(*either->right, found, depth + 1);
    } else if (const auto* both = std::get_if<k::And>(&proposition.node)) {
        stated_in_sides(*both->left, found, depth + 1);
        stated_in_sides(*both->right, found, depth + 1);
    } else if (const auto* equality = std::get_if<k::Eq>(&proposition.node)) {
        const k::Term* side = stated_holding(*equality);
        if (side != nullptr && std::ranges::find(found, *side) == found.end()) {
            found.push_back(*side);
        }
    }
}

// The comparisons an equality states something about as values: in its sides,
// or, where it states a comparison's truth, in what that comparison compares.
std::vector<k::Term> compared_values(const k::Proposition& proposition) {
    std::vector<k::Term> found;
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    if (equality == nullptr) {
        return found;
    }
    if (const k::Prim* truth = stated_truth(*equality)) {
        for (const k::Term& operand : truth->arguments) {
            comparisons_in(operand, found);
        }
        return found;
    }
    comparisons_in(equality->lhs, found);
    comparisons_in(equality->rhs, found);
    return found;
}

// The comparison an implication is premised on the outcome of: its premise is
// the comparison's truth exactly as a case analysis on it supposes.
std::optional<k::Term> premised_comparison(const k::Proposition& premise) {
    const auto* implication = std::get_if<k::Implies>(&premise.node);
    const auto* equality = implication != nullptr ? std::get_if<k::Eq>(&implication->premise->node) : nullptr;
    if (equality == nullptr || !equality->type.is_integer()) {
        return std::nullopt;
    }
    for (const k::Term* side : {&equality->lhs, &equality->rhs}) {
        if (is_compared(*side) || is_boolean_lookup(*side)) {
            for (const bool holds : {true, false}) {
                if (k::predicate(*side, holds) == *implication->premise) {
                    return *side;
                }
            }
        }
    }
    // An equality of integers is the truth of their comparison.
    if (!(equality->type == k::Type{k::kBoolean})) {
        return k::Term::primitive(k::PrimOp::Equal, equality->type.integer_type(), {equality->lhs, equality->rhs});
    }
    return std::nullopt;
}

// The outcome of `condition` a premise in scope states, as a case analysis on
// it would suppose it.
std::optional<bool> decided(const k::Term& condition, const Scope& available) {
    for (const bool holds : {true, false}) {
        const k::Proposition stated = k::predicate(condition, holds);
        if (std::ranges::any_of(available, [&](const auto& entry) { return entry.proposition == stated; })) {
            return holds;
        }
    }
    return std::nullopt;
}

// Evidence that `condition` has the value `holds`: a premise stating exactly
// that, or arithmetic over the premise that decides it otherwise.
std::optional<k::ProofTerm> valued(const k::Term& condition, bool holds, const Scope& available,
                                   const BooleanSearch& search) {
    const k::Proposition stated =
        k::Proposition::equality(k::Type{k::kBoolean}, condition, k::Term::literal(k::kBoolean, holds ? 1 : 0));
    const auto found = std::ranges::find(available, stated, &InScope::proposition);
    if (found != available.end()) {
        return evidence_of(available, static_cast<std::size_t>(found - available.begin()));
    }
    return search.arithmetic(stated);
}

// Evidence for the premise `motive` yields at `value`, from evidence for the
// one it yields at `condition` and for `condition == value`: the equality is
// turned around at the context `value == -`, then the premise is transported
// along it. Both steps are the kernel's equality elimination.
k::ProofTerm restated_evidence(const k::Proposition& motive, k::ProofTerm premise, const k::Term& condition,
                               const k::Term& value, k::ProofTerm equality) {
    const k::Type boolean{k::kBoolean};
    k::ProofTerm turned = k::ProofTerm::equality_elimination(
        boolean, condition, value,
        k::Proposition::equality(boolean, k::shift(value, 1), k::Term::variable(k::VarIndex{0})), std::move(equality),
        k::ProofTerm::reflexivity());
    return k::ProofTerm::equality_elimination(boolean, value, condition, motive, std::move(turned), std::move(premise));
}

// Evidence for `goal` from a premise restated with the value of a comparison a
// premise in scope decides. Empty where no premise is left to restate; a
// premise restated already is in scope and is not restated again.
std::optional<std::optional<k::ProofTerm>> by_restated_premise(const k::Proposition& goal, const BooleanSearch& search,
                                                               BooleanBudget& budget, const Scope& available) {
    for (std::size_t index = 0; index < available.size(); ++index) {
        const k::Proposition& premise = available[index].proposition;
        for (const k::Term& condition : compared_values(premise)) {
            const std::optional<bool> holds = decided(condition, available);
            const auto motive = holds ? obligations::rewrite_context(premise, condition) : std::nullopt;
            if (!motive) {
                continue;
            }
            const k::Term value = k::Term::literal(k::kBoolean, *holds ? 1 : 0);
            k::Proposition restated = k::instantiate(*motive, value);
            if (std::ranges::any_of(available, [&](const auto& entry) { return entry.proposition == restated; })) {
                continue;
            }
            if (++budget.restated > kMaxRestatedPremises) {
                return std::optional<k::ProofTerm>{};
            }
            std::optional<k::ProofTerm> equality = valued(condition, *holds, available, search);
            if (!equality) {
                continue;
            }
            auto body = search.supposing(restated, [&] { return search.prove(goal); });
            if (!body) {
                return std::optional<k::ProofTerm>{};
            }
            return std::optional{k::ProofTerm::implication_elimination(
                k::Proposition::implication(restated, goal), std::move(*body),
                restated_evidence(*motive, evidence_of(available, index), condition, value, std::move(*equality)))};
        }
    }
    return std::nullopt;
}

// Evidence for `goal` from the goal restated with the value of a comparison it
// computes as a value and a premise in scope decides, as `b + 7u` computes a
// `bool` b: the restated goal is proven, then transported back along
// `condition == value` by the kernel's equality elimination. Empty where the
// goal computes no comparison a premise decides.
std::optional<std::optional<k::ProofTerm>> by_restated_goal(const k::Proposition& goal, const BooleanSearch& search,
                                                            BooleanBudget& budget, const Scope& available) {
    for (const k::Term& condition : compared_values(goal)) {
        const std::optional<bool> holds = decided(condition, available);
        const auto motive = holds ? obligations::rewrite_context(goal, condition) : std::nullopt;
        if (!motive) {
            continue;
        }
        if (++budget.restated > kMaxRestatedPremises) {
            return std::optional<k::ProofTerm>{};
        }
        std::optional<k::ProofTerm> equality = valued(condition, *holds, available, search);
        if (!equality) {
            continue;
        }
        const k::Term outcome = k::Term::literal(k::kBoolean, *holds ? 1 : 0);
        std::optional<k::ProofTerm> restated = search.prove(k::instantiate(*motive, outcome));
        if (!restated) {
            return std::optional<k::ProofTerm>{};
        }
        return std::optional{k::ProofTerm::equality_elimination(k::Type{k::kBoolean}, condition, outcome, *motive,
                                                                std::move(*equality), std::move(*restated))};
    }
    return std::nullopt;
}

// Cases on a comparison, as `boolean_case_split` describes.
std::optional<k::ProofTerm> comparison_case_split(const k::Proposition& goal, const BooleanSearch& search,
                                                  BooleanBudget& budget) {
    const Scope available = in_scope(search);
    if (auto restated = by_restated_premise(goal, search, budget, available)) {
        return std::move(*restated);
    }
    if (auto restated = by_restated_goal(goal, search, budget, available)) {
        return std::move(*restated);
    }
    std::vector<k::Term> conditions = compared_values(goal);
    if (std::holds_alternative<k::Or>(goal.node)) {
        stated_in_sides(goal, conditions, 0);
    }
    for (const auto& entry : available) {
        for (k::Term& condition : compared_values(entry.proposition)) {
            conditions.push_back(std::move(condition));
        }
        // A map composition can require rewriting the lookup key before
        // splitting on its presence. Leave that rewrite pass available.
        if (auto premised = premised_comparison(entry.proposition);
            premised && (search.split_membership_guards || !is_boolean_lookup(*premised))) {
            conditions.push_back(std::move(*premised));
        }
    }
    std::vector<k::Term> tried;
    for (const k::Term& condition : conditions) {
        if (budget.open >= kMaxOpenBooleanSplits || std::ranges::contains(tried, condition) ||
            decided(condition, available).has_value()) {
            continue;
        }
        if (++budget.splits > kMaxBooleanSplits) {
            return std::nullopt;
        }
        tried.push_back(condition);
        ++budget.open;
        auto when_true = search.supposing(k::predicate(condition, true), [&] { return search.prove(goal); });
        auto when_false = when_true
                              ? search.supposing(k::predicate(condition, false), [&] { return search.prove(goal); })
                              : std::nullopt;
        --budget.open;
        if (!when_true || !when_false) {
            continue;
        }
        return k::ProofTerm::conditional_elimination(k::Type{k::kBoolean}, condition, k::Term::literal(k::kBoolean, 1),
                                                     k::Term::literal(k::kBoolean, 0), k::shift(goal, 1),
                                                     std::move(*when_true), std::move(*when_false));
    }
    return std::nullopt;
}

} // namespace

void offer_sides(InScope entry, Scope& available) {
    const bool taken_apart = std::holds_alternative<k::And>(entry.proposition.node) &&
                             std::ranges::contains(available, entry.proposition, &InScope::proposition);
    const std::size_t index = available.size();
    available.push_back(std::move(entry));
    if (const auto* conjunction = std::get_if<k::And>(&available[index].proposition.node);
        conjunction != nullptr && !taken_apart) {
        k::Proposition left = *conjunction->left;
        k::Proposition right = *conjunction->right;
        offer_sides(InScope{std::move(left), 0, index, false}, available);
        offer_sides(InScope{std::move(right), 0, index, true}, available);
    }
}

bool occurs(const k::Term& inside, const k::Term& target) {
    if (inside == target) {
        return true;
    }
    if (const auto* call = std::get_if<k::Call>(&inside.node)) {
        return std::ranges::any_of(call->arguments, [&](const k::Term& argument) { return occurs(argument, target); });
    }
    if (const auto* primitive = std::get_if<k::Prim>(&inside.node)) {
        return std::ranges::any_of(primitive->arguments,
                                   [&](const k::Term& argument) { return occurs(argument, target); });
    }
    if (const auto* floating = std::get_if<k::FloatPrim>(&inside.node)) {
        return std::ranges::any_of(floating->arguments,
                                   [&](const k::Term& argument) { return occurs(argument, target); });
    }
    return false;
}

bool booleans_of(const k::Term& term, const std::function<bool(std::uint32_t)>& boolean, std::vector<k::Term>& found) {
    if (std::holds_alternative<k::Literal>(term.node)) {
        return true;
    }
    const std::size_t known = found.size();
    if (const auto* variable = std::get_if<k::Var>(&term.node)) {
        if (!boolean(variable->index.value)) {
            return false;
        }
    } else if (const auto* primitive = std::get_if<k::Prim>(&term.node)) {
        if (std::ranges::all_of(primitive->arguments,
                                [&](const k::Term& argument) { return booleans_of(argument, boolean, found); })) {
            return true;
        }
        found.erase(found.begin() + static_cast<std::ptrdiff_t>(known), found.end());
        if (!is_compared(term)) {
            return false;
        }
    } else if (!is_float_test(term) && !is_boolean_lookup(term)) {
        return false;
    }
    if (!std::ranges::contains(found, term)) {
        found.push_back(term);
    }
    return true;
}

void variables_of(const k::Term& term, std::set<std::uint32_t>& found, bool observations) {
    if (const auto* variable = std::get_if<k::Var>(&term.node)) {
        found.insert(variable->index.value);
        return;
    }
    // SPEC: EQ-007, CXXTYPE-006. The key of a lookup can be the
    // only occurrence of a variable whose value follows from bounds.
    // Keep the original variable order for the general arithmetic
    // and table passes. Looking under every read can displace an
    // enclosing equality from their bounded sets of candidates.
    if (!observations &&
        (std::holds_alternative<k::Element>(term.node) || std::holds_alternative<k::Projection>(term.node)))
        return;
    std::visit(
        [&found, observations](const auto& node) {
            if constexpr (requires { node.arguments; }) {
                for (const auto& argument : node.arguments)
                    variables_of(argument, found, observations);
            }
        },
        term.node);
}

std::optional<k::ProofTerm> without_cases(BooleanBudget& budget,
                                          const std::function<std::optional<k::ProofTerm>()>& attempt) {
    const std::size_t open = std::exchange(budget.open, kMaxOpenBooleanSplits);
    auto result = attempt();
    budget.open = open;
    return result;
}

std::optional<k::ProofTerm> boolean_case_split(const k::Proposition& goal, const BooleanSearch& search,
                                               BooleanBudget& budget) {
    if (auto split = comparison_case_split(goal, search, budget)) {
        return split;
    }
    if (auto tabled = table_case_split(goal, search, budget)) {
        return tabled;
    }
    return budget.open < kMaxOpenBooleanSplits ? connected_case_split(goal, search, budget) : std::nullopt;
}

} // namespace cppl::automation
