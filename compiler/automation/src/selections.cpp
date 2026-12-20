#include "selections.hpp"

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "evidence_size.hpp"
#include "membership.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;

// SPEC: EQ-007, CXXTYPE-006. A selected index or key is an operand
// of the observation. Look through it when splitting a goal.
// The terms remain owned by the proposition throughout the walk.
std::span<const k::Term> operands(const k::Term& term) {
    if (const auto* primitive = std::get_if<k::Prim>(&term.node))
        return primitive->arguments;
    if (const auto* call = std::get_if<k::Call>(&term.node))
        return call->arguments;
    if (const auto* element = std::get_if<k::Element>(&term.node))
        return element->arguments;
    if (const auto* projected = std::get_if<k::Projection>(&term.node))
        return projected->arguments;
    return {};
}

bool applies_definition(const k::Term& term) {
    return std::holds_alternative<k::Call>(term.node) || std::ranges::any_of(operands(term), applies_definition);
}

const k::Prim* selection_of(const k::Term& term) {
    const auto* primitive = std::get_if<k::Prim>(&term.node);
    return primitive != nullptr && primitive->op == k::PrimOp::Select && primitive->arguments.size() == 3 ? primitive
                                                                                                          : nullptr;
}

// The `k` of a condition `k < m` with `m` a literal and `k` not one.
const k::Term* compared_count(const k::Term& condition) {
    const auto* less = std::get_if<k::Prim>(&condition.node);
    if (less == nullptr || less->op != k::PrimOp::Less || less->arguments.size() != 2 ||
        !std::holds_alternative<k::Literal>(less->arguments[1].node) ||
        std::holds_alternative<k::Literal>(less->arguments[0].node)) {
        return nullptr;
    }
    return &less->arguments[0];
}

// Whether `term` is a literal, or a selection on `count < m` whose branches
// are again literals or such selections on the same count.
bool among_counts(const k::Term& term, const k::Term& count) {
    if (std::holds_alternative<k::Literal>(term.node)) {
        return true;
    }
    const k::Prim* selection = selection_of(term);
    if (selection == nullptr) {
        return false;
    }
    const k::Term* compared = compared_count(selection->arguments[0]);
    return compared != nullptr && *compared == count && among_counts(selection->arguments[1], count) &&
           among_counts(selection->arguments[2], count);
}

// A selection among counts nesting at least one other, or a selection of two
// literals on a count whose selection is being taken cases on: a single one,
// such as `x < 5 ? 1 : 0`, is otherwise taken like any other.
bool counts_root(const k::Term& term, std::span<const k::Term> counting) {
    const k::Prim* selection = selection_of(term);
    const k::Term* compared = selection != nullptr ? compared_count(selection->arguments[0]) : nullptr;
    if (compared == nullptr || !among_counts(term, *compared)) {
        return false;
    }
    return selection_of(selection->arguments[1]) != nullptr || selection_of(selection->arguments[2]) != nullptr ||
           std::ranges::contains(counting, *compared);
}

// The leftmost, innermost selection in `term` outside every selection among
// counts, into `found`, and the leftmost selection among counts into `counts`.
// Without `counting`, the counts being taken cases on, a selection among
// counts is searched like any other.
void visit(const k::Term& term, std::optional<std::span<const k::Term>> counting, std::optional<k::Term>& found,
           std::optional<k::Term>& counts, bool split_keys) {
    if (found) {
        return;
    }
    // Keep a membership test intact until the pass that checks whether
    // its guard is decided. Splitting the key eagerly can exhaust the
    // search before specializing a quantified predicate at the boundary.
    if (is_boolean_lookup(term) || (!split_keys && std::holds_alternative<k::Element>(term.node))) {
        return;
    }
    if (counting && counts_root(term, *counting)) {
        if (!counts) {
            counts = term;
        }
        return;
    }
    for (const auto& argument : operands(term)) {
        visit(argument, counting, found, counts, split_keys);
    }
    if (!found && selection_of(term) != nullptr) {
        found = term;
    }
}

bool holds_selection(const k::Term& term) {
    if (selection_of(term) != nullptr) {
        return true;
    }
    return std::ranges::any_of(operands(term), holds_selection);
}

// The selections of `term` whose condition holds none, before those inside them.
void decidable(const k::Term& term, std::vector<k::Term>& found) {
    const k::Prim* selection = selection_of(term);
    if (selection != nullptr && !holds_selection(selection->arguments[0]) && !std::ranges::contains(found, term)) {
        found.push_back(term);
    }
    for (const auto& argument : operands(term)) {
        decidable(argument, found);
    }
}

std::optional<k::Term> outermost(const k::Term& term) {
    if (selection_of(term) != nullptr) {
        return term;
    }
    for (const k::Term& argument : operands(term)) {
        if (auto found = outermost(argument)) {
            return found;
        }
    }
    return std::nullopt;
}

void decidable_in(const k::Proposition& goal, std::vector<k::Term>& found) {
    if (const auto* equality = std::get_if<k::Eq>(&goal.node)) {
        decidable(equality->lhs, found);
        decidable(equality->rhs, found);
    } else if (const auto* disjunction = std::get_if<k::Or>(&goal.node)) {
        decidable_in(*disjunction->left, found);
        decidable_in(*disjunction->right, found);
    }
}

std::optional<Selection> selection_of_equality(const k::Eq& equality, std::span<const k::Term> counting,
                                               bool split_keys) {
    std::optional<k::Term> found;
    std::optional<k::Term> counts;
    visit(equality.lhs, counting, found, counts, split_keys);
    visit(equality.rhs, counting, found, counts, split_keys);
    if (found) {
        return Selection{std::move(*found), std::nullopt};
    }
    if (counts) {
        const k::Term count = *compared_count(std::get<k::Prim>(counts->node).arguments[0]);
        return Selection{std::move(*counts), count};
    }
    return std::nullopt;
}

} // namespace

std::optional<k::Proposition> normalized_definition(const k::Context& context, const k::Eq& equality) {
    if (!applies_definition(equality.lhs) && !applies_definition(equality.rhs))
        return std::nullopt;
    auto lhs = k::normalize(context, equality.lhs);
    auto rhs = k::normalize(context, equality.rhs);
    if (!lhs || !rhs)
        return std::nullopt;
    auto exposed = k::Proposition::equality(equality.type, std::move(*lhs), std::move(*rhs));
    constexpr std::size_t max_nodes = 16384;
    if (proposition_size(exposed, max_nodes) >= max_nodes)
        return std::nullopt;
    return exposed;
}

std::optional<k::Proposition> normalized_selection(const k::Context& context, const k::Eq& equality) {
    auto exposed = normalized_definition(context, equality);
    if (!exposed || !concludes_with_selection(*exposed))
        return std::nullopt;
    return exposed;
}

// SPEC: EQ-001, EQ-007. Expose one conditional definition at a
// time. A quantified arm needs its own context before it can be
// opened. Only conjunction and disjunction keep the same scope.
std::optional<k::Eq> alternative_selection(const k::Context& context, const k::Proposition& goal) {
    constexpr std::size_t max_leaves = 32;
    std::size_t remaining = max_leaves;
    const auto visit_arm = [&](const auto& self, const k::Proposition& current) -> std::optional<k::Eq> {
        if (remaining == 0)
            return std::nullopt;
        if (const auto* both = std::get_if<k::And>(&current.node)) {
            auto left = self(self, *both->left);
            return left ? left : self(self, *both->right);
        }
        if (const auto* either = std::get_if<k::Or>(&current.node)) {
            auto left = self(self, *either->left);
            return left ? left : self(self, *either->right);
        }
        --remaining;
        const auto* eq = std::get_if<k::Eq>(&current.node);
        if (!eq)
            return std::nullopt;
        auto normal = normalized_selection(context, *eq);
        if (!normal)
            return std::nullopt;
        auto& exposed = std::get<k::Eq>(normal->node);
        if (holds_selection(exposed.lhs) && eq->lhs != exposed.lhs)
            return k::Eq{eq->type, eq->lhs, std::move(exposed.lhs)};
        if (holds_selection(exposed.rhs) && eq->rhs != exposed.rhs)
            return k::Eq{eq->type, eq->rhs, std::move(exposed.rhs)};
        return std::nullopt;
    };
    return visit_arm(visit_arm, goal);
}

std::optional<k::Term> first_selection(const k::Eq& equality, bool split_keys) {
    std::optional<k::Term> found;
    std::optional<k::Term> counts;
    visit(equality.lhs, std::nullopt, found, counts, split_keys);
    visit(equality.rhs, std::nullopt, found, counts, split_keys);
    return found;
}

std::optional<Selection> selection_in(const k::Proposition& goal, std::span<const k::Term> counting, bool split_keys) {
    if (const auto* equality = std::get_if<k::Eq>(&goal.node)) {
        return selection_of_equality(*equality, counting, split_keys);
    }
    if (const auto* both = std::get_if<k::And>(&goal.node)) {
        auto found = selection_in(*both->left, counting, split_keys);
        return found ? found : selection_in(*both->right, counting, split_keys);
    }
    if (const auto* disjunction = std::get_if<k::Or>(&goal.node)) {
        auto found = selection_in(*disjunction->left, counting, split_keys);
        return found ? found : selection_in(*disjunction->right, counting, split_keys);
    }
    return std::nullopt;
}

std::optional<k::Term> outermost_selection(const k::Proposition& goal) {
    if (const auto* equality = std::get_if<k::Eq>(&goal.node)) {
        if (auto found = outermost(equality->lhs)) {
            return found;
        }
        return outermost(equality->rhs);
    }
    if (const auto* disjunction = std::get_if<k::Or>(&goal.node)) {
        if (auto found = outermost_selection(*disjunction->left)) {
            return found;
        }
        return outermost_selection(*disjunction->right);
    }
    return std::nullopt;
}

bool concludes_with_selection(const k::Proposition& goal) {
    if (const auto* equality = std::get_if<k::Eq>(&goal.node)) {
        return holds_selection(equality->lhs) || holds_selection(equality->rhs);
    }
    if (const auto* quantified = std::get_if<k::Forall>(&goal.node)) {
        return concludes_with_selection(*quantified->body);
    }
    if (const auto* implication = std::get_if<k::Implies>(&goal.node)) {
        return concludes_with_selection(*implication->conclusion);
    }
    if (const auto* conjunction = std::get_if<k::And>(&goal.node)) {
        return concludes_with_selection(*conjunction->left) || concludes_with_selection(*conjunction->right);
    }
    if (const auto* disjunction = std::get_if<k::Or>(&goal.node)) {
        return concludes_with_selection(*disjunction->left) || concludes_with_selection(*disjunction->right);
    }
    return false;
}

std::vector<k::Term> decidable_selections(const k::Proposition& goal) {
    std::vector<k::Term> found;
    decidable_in(goal, found);
    return found;
}

} // namespace cppl::automation
