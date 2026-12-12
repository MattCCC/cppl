#include "cppl/kernel/proposition.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"
#include "definedness.hpp"
#include "lowering.hpp"

#include <expected>
#include <optional>
#include <utility>
#include <variant>

// A specification's connectives and what each operand owes where the others
// select it (SPEC.md SPECEXPR-002, ARITH-010); the conditions each operation
// owes are definedness.cpp's.
namespace cppl::obligations::detail {

std::optional<kernel::Proposition> conjoined(std::optional<kernel::Proposition> left,
                                             std::optional<kernel::Proposition> right) {
    if (!left.has_value()) {
        return right;
    }
    if (!right.has_value()) {
        return left;
    }
    return kernel::Proposition::conjunction(std::move(*left), std::move(*right));
}

kernel::Proposition requiring(std::optional<kernel::Proposition> requirement, kernel::Proposition stated) {
    if (!requirement.has_value()) {
        return stated;
    }
    return kernel::Proposition::conjunction(std::move(*requirement), std::move(stated));
}

Specification combine(Combination combination, Specification left, Specification right) {
    // What is owed of the second operand where the first selects it.
    const auto selected = [&](auto form) -> std::optional<kernel::Proposition> {
        if (!right.required.has_value()) {
            return std::nullopt;
        }
        return form(left.stated, *right.required);
    };
    switch (combination) {
        case Combination::Conjunction: {
            auto required = conjoined(left.required, selected(kernel::Proposition::implication));
            return {kernel::Proposition::conjunction(std::move(left.stated), std::move(right.stated)),
                    std::move(required)};
        }
        case Combination::Disjunction: {
            auto required = conjoined(left.required, selected(kernel::Proposition::disjunction));
            return {requiring(std::move(left.required),
                              kernel::Proposition::disjunction(std::move(left.stated), std::move(right.stated))),
                    std::move(required)};
        }
        case Combination::Implication: {
            auto required = conjoined(left.required, selected(kernel::Proposition::implication));
            return {requiring(std::move(left.required),
                              kernel::Proposition::implication(std::move(left.stated), std::move(right.stated))),
                    std::move(required)};
        }
        case Combination::Equivalence:
            break;
    }
    auto required = conjoined(std::move(left.required), std::move(right.required));
    return {requiring(required,
                      kernel::Proposition::conjunction(kernel::Proposition::implication(left.stated, right.stated),
                                                       kernel::Proposition::implication(right.stated, left.stated))),
            std::move(required)};
}

std::expected<Specification, Failure> specification(const vir::Expr& condition, const TermLowerer& lower,
                                                    Guarded guarded) {
    // `A && B` and `A || B` in a specification state the conjunction and the
    // disjunction of what their operands state (SPEC.md 7.6, 7.8, EXPR-016),
    // and a loop invariant's implication, equivalence, conjunction or
    // disjunction of propositions the proposition its connective forms,
    // exactly as a contract clause's connective does (`lower_proposition`).
    // Which operand holds never hides that another is undefined where C++
    // would evaluate it (SPECEXPR-002, ARITH-010): `combine`.
    const vir::Expr* left = nullptr;
    const vir::Expr* right = nullptr;
    Combination combination = Combination::Conjunction;
    if (const auto* binary = std::get_if<vir::Binary>(&condition.node);
        binary != nullptr && (binary->op == vir::BinaryOp::And || binary->op == vir::BinaryOp::Or) &&
        binary->operands.size() == 2 && condition.type.is_boolean() && binary->operands[0].type.is_boolean() &&
        binary->operands[1].type.is_boolean()) {
        left = &binary->operands[0];
        right = &binary->operands[1];
        combination = binary->op == vir::BinaryOp::And ? Combination::Conjunction : Combination::Disjunction;
    } else if (const auto* implication = std::get_if<vir::Implication>(&condition.node);
               implication != nullptr && condition.type.is_proposition() && implication->operands.size() == 2) {
        left = &implication->operands[0];
        right = &implication->operands[1];
        combination = Combination::Implication;
    } else if (const auto* connective = std::get_if<vir::Connective>(&condition.node);
               connective != nullptr && condition.type.is_proposition() && connective->operands.size() == 2) {
        left = &connective->operands[0];
        right = &connective->operands[1];
        switch (connective->kind) {
            case vir::Connective::Kind::Conjunction:
                combination = Combination::Conjunction;
                break;
            case vir::Connective::Kind::Disjunction:
                combination = Combination::Disjunction;
                break;
            case vir::Connective::Kind::Equivalence:
                combination = Combination::Equivalence;
                break;
        }
    } else {
        auto term = lower(condition);
        if (!term) {
            return std::unexpected(term.error());
        }
        auto required = definedness_of(condition, lower, guarded);
        if (!required) {
            return std::unexpected(required.error());
        }
        return Specification{requiring(*required, kernel::predicate(*term, true)), std::move(*required)};
    }
    auto first = specification(*left, lower, guarded);
    if (!first) {
        return first;
    }
    auto second = specification(*right, lower, guarded);
    if (!second) {
        return second;
    }
    return combine(combination, std::move(*first), std::move(*second));
}

std::expected<kernel::Proposition, Failure> specified(const vir::Expr& condition, const TermLowerer& lower,
                                                      Guarded guarded) {
    auto lowered = specification(condition, lower, guarded);
    if (!lowered) {
        return std::unexpected(lowered.error());
    }
    return std::move(lowered->stated);
}

std::expected<kernel::Proposition, Failure> specified(const vir::Expr& expression, kernel::Proposition stated,
                                                      const TermLowerer& lower, Guarded guarded) {
    auto defined = definedness_of(expression, lower, guarded);
    if (!defined) {
        return std::unexpected(defined.error());
    }
    if (!defined->has_value()) {
        return stated;
    }
    return kernel::Proposition::conjunction(std::move(**defined), std::move(stated));
}

} // namespace cppl::obligations::detail
