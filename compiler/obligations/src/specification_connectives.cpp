#include "bits.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"
#include "definedness.hpp"
#include "lowering.hpp"

#include <algorithm>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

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

// The nodes of `proposition` and of every term it states, counted no further
// than `cap`, so that measuring an operand already past the bound costs no
// more than the bound. The walk keeps its own stack, since a proposition may
// nest deeper than the call stack should go.
std::uint64_t proposition_nodes(const kernel::Proposition& proposition, std::uint64_t cap) {
    static_assert(std::variant_size_v<decltype(kernel::Proposition::node)> == 7,
                  "a kernel proposition former was added or removed: decide here which of its parts it states");
    std::uint64_t counted = 0;
    std::vector<const kernel::Proposition*> pending{&proposition};
    while (!pending.empty() && counted < cap) {
        const kernel::Proposition* next = pending.back();
        pending.pop_back();
        ++counted;
        std::visit(
            [&](const auto& node) {
                using Node = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<Node, kernel::Eq>) {
                    counted += term_nodes(node.lhs, cap) + term_nodes(node.rhs, cap);
                } else if constexpr (std::is_same_v<Node, kernel::Forall> || std::is_same_v<Node, kernel::Exists>) {
                    pending.push_back(&*node.body);
                } else if constexpr (std::is_same_v<Node, kernel::Implies>) {
                    pending.push_back(&*node.premise);
                    pending.push_back(&*node.conclusion);
                } else if constexpr (std::is_same_v<Node, kernel::And> || std::is_same_v<Node, kernel::Or>) {
                    pending.push_back(&*node.left);
                    pending.push_back(&*node.right);
                } else {
                    static_assert(std::is_same_v<Node, kernel::Falsity>);
                }
            },
            next->node);
    }
    return std::min(counted, cap);
}

namespace {

std::string_view spelled(Combination combination) {
    switch (combination) {
        case Combination::Conjunction:
            return "&&";
        case Combination::Disjunction:
            return "||";
        case Combination::Implication:
            return "==>";
        case Combination::Equivalence:
            return "<==>";
    }
    return "?";
}

} // namespace

std::expected<Specification, Failure> combine(Combination combination, Specification left, Specification right,
                                              const source::SourceLocation& location) {
    // What each part of the joined specification restates of its operands,
    // measured before any of it is built. Each measure stops one past the
    // bound, so no sum below can overflow.
    constexpr std::uint64_t cap = kMaxSpecificationNodes + 1;
    const auto measured = [](const std::optional<kernel::Proposition>& part) -> std::uint64_t {
        return part.has_value() ? proposition_nodes(*part, cap) : 0;
    };
    const std::uint64_t left_required = measured(left.required);
    const std::uint64_t right_required = measured(right.required);
    const std::uint64_t left_truth = proposition_nodes(left.truth, cap);
    const std::uint64_t right_truth = proposition_nodes(right.truth, cap);
    const std::uint64_t truths = left_truth + right_truth + 1;
    std::uint64_t largest = 0;
    switch (combination) {
        case Combination::Conjunction:
            largest = std::max({proposition_nodes(left.stated, cap) + proposition_nodes(right.stated, cap),
                                left_required + left_truth + right_required, truths}) +
                      2;
            break;
        case Combination::Disjunction:
        case Combination::Implication:
            largest = left_required + left_truth + std::max(proposition_nodes(right.stated, cap), right_required) + 2;
            break;
        case Combination::Equivalence:
            largest = left_required + right_required + (2 * truths) + 2;
            break;
    }
    if (largest > kMaxSpecificationNodes) {
        return std::unexpected(Failure{
            "its '" + std::string(spelled(combination)) +
                "' is not stated: owing each operand's definedness where C++ evaluates it, the specification would "
                "state more than " +
                std::to_string(kMaxSpecificationNodes) +
                " nodes, and it is refused rather than built; state it as several smaller clauses",
            location,
            {}});
    }

    // What is owed of the second operand where the first selects it. The
    // first's requirement is owed beside it, and where that holds the first
    // states its truth.
    const auto selected = [&](auto form) -> std::optional<kernel::Proposition> {
        if (!right.required.has_value()) {
            return std::nullopt;
        }
        return form(left.truth, *right.required);
    };
    switch (combination) {
        case Combination::Conjunction: {
            auto required = conjoined(left.required, selected(kernel::Proposition::implication));
            auto stated = kernel::Proposition::conjunction(std::move(left.stated), std::move(right.stated));
            return Specification{std::move(stated), std::move(required),
                                 kernel::Proposition::conjunction(std::move(left.truth), std::move(right.truth))};
        }
        case Combination::Disjunction: {
            auto required = conjoined(left.required, selected(kernel::Proposition::disjunction));
            auto stated = requiring(std::move(left.required),
                                    kernel::Proposition::disjunction(left.truth, std::move(right.stated)));
            return Specification{std::move(stated), std::move(required),
                                 kernel::Proposition::disjunction(std::move(left.truth), std::move(right.truth))};
        }
        case Combination::Implication: {
            auto required = conjoined(left.required, selected(kernel::Proposition::implication));
            auto stated = requiring(std::move(left.required),
                                    kernel::Proposition::implication(left.truth, std::move(right.stated)));
            return Specification{std::move(stated), std::move(required),
                                 kernel::Proposition::implication(std::move(left.truth), std::move(right.truth))};
        }
        case Combination::Equivalence:
            break;
    }
    auto required = conjoined(std::move(left.required), std::move(right.required));
    auto truth = kernel::Proposition::conjunction(kernel::Proposition::implication(left.truth, right.truth),
                                                  kernel::Proposition::implication(right.truth, left.truth));
    auto stated = requiring(required, truth);
    return Specification{std::move(stated), std::move(required), std::move(truth)};
}

std::expected<Specification, Failure> specification(const vir::Expr& condition, const TermLowerer& lower,
                                                    Guarded guarded, const Program* program, IndexContext indices) {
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
        auto required = definedness_of(condition, lower, guarded, program, indices);
        if (!required) {
            return std::unexpected(required.error());
        }
        kernel::Proposition truth = kernel::predicate(*term, true);
        return Specification{requiring(*required, truth), std::move(*required), std::move(truth)};
    }
    auto first = specification(*left, lower, guarded, program, indices);
    if (!first) {
        return first;
    }
    auto second = specification(*right, lower, guarded, program, indices);
    if (!second) {
        return second;
    }
    return combine(combination, std::move(*first), std::move(*second), condition.provenance.range.begin);
}

std::expected<kernel::Proposition, Failure> specified(const vir::Expr& condition, const TermLowerer& lower,
                                                      Guarded guarded, const Program* program) {
    auto lowered = specification(condition, lower, guarded, program);
    if (!lowered) {
        return std::unexpected(lowered.error());
    }
    return std::move(lowered->stated);
}

std::expected<kernel::Proposition, Failure> specified(const vir::Expr& expression, kernel::Proposition stated,
                                                      const TermLowerer& lower, Guarded guarded,
                                                      const Program* program) {
    auto defined = definedness_of(expression, lower, guarded, program);
    if (!defined) {
        return std::unexpected(defined.error());
    }
    if (!defined->has_value()) {
        return stated;
    }
    return kernel::Proposition::conjunction(std::move(**defined), std::move(stated));
}

} // namespace cppl::obligations::detail
