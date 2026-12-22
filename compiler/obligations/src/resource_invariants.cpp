#include "resource_invariants.hpp"

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {
namespace {

// How far from a loop's head the producer looks for the branch on its
// condition: the reads and requirements that evaluate it.
constexpr std::size_t kConditionReach = 16;

const kernel::IntType* machine_integer(const resource::Function& function, resource::LogicalVar variable) {
    if (variable.value >= function.logical.size() || !function.logical[variable.value].is_integer()) {
        return nullptr;
    }
    const kernel::IntType& type = function.logical[variable.value].integer_type();
    return kernel::is_machine(type) && type.width > 1 ? &type : nullptr;
}

std::optional<resource::LogicalVar> contents_variable(const resource::Function& function, resource::Version version) {
    for (const resource::Contents& entry : function.contents) {
        if (entry.version == version) {
            return entry.value;
        }
    }
    return std::nullopt;
}

kernel::Term variable_term(resource::LogicalVar variable) {
    return kernel::Term::variable(kernel::VarIndex{variable.value});
}

std::optional<resource::LogicalVar> as_variable(const kernel::Term& term) {
    const auto* variable = std::get_if<kernel::Var>(&term.node);
    if (variable == nullptr) {
        return std::nullopt;
    }
    return resource::LogicalVar{variable->index.value};
}

// `left op right` at `type`, spelled as the lowering spells a comparison.
kernel::Proposition compared(kernel::PrimOp op, const kernel::IntType& type, kernel::Term left, kernel::Term right) {
    return kernel::Proposition::equality(kernel::Type{kernel::kBoolean},
                                         kernel::Term::primitive(op, type, {std::move(left), std::move(right)}),
                                         kernel::Term::literal(kernel::kBoolean, 1));
}

kernel::Proposition at_most(const kernel::IntType& type, kernel::Term left, kernel::Term right) {
    return compared(kernel::PrimOp::LessEqual, type, std::move(left), std::move(right));
}

// A comparison `a op b` at a machine type, as a branch or a fact states it:
// `(a op b) == 1`, or its negation.
struct Comparison {
    kernel::PrimOp op = kernel::PrimOp::Less;
    kernel::IntType type;
    kernel::Term left;
    kernel::Term right;
};

std::optional<Comparison> comparison(const kernel::Proposition& fact) {
    const auto* equal = std::get_if<kernel::Eq>(&fact.node);
    bool negated = false;
    if (const auto* implies = std::get_if<kernel::Implies>(&fact.node);
        implies != nullptr && std::holds_alternative<kernel::Falsity>((*implies->conclusion).node)) {
        equal = std::get_if<kernel::Eq>(&(*implies->premise).node);
        negated = true;
    }
    if (equal == nullptr || !(equal->type == kernel::Type{kernel::kBoolean}) ||
        !(equal->rhs == kernel::Term::literal(kernel::kBoolean, 1))) {
        return std::nullopt;
    }
    const auto* primitive = std::get_if<kernel::Prim>(&equal->lhs.node);
    if (primitive == nullptr || primitive->arguments.size() != 2) {
        return std::nullopt;
    }
    kernel::PrimOp op = primitive->op;
    if (negated) {
        switch (op) {
            case kernel::PrimOp::Less:
                op = kernel::PrimOp::GreaterEqual;
                break;
            case kernel::PrimOp::LessEqual:
                op = kernel::PrimOp::Greater;
                break;
            case kernel::PrimOp::Greater:
                op = kernel::PrimOp::LessEqual;
                break;
            case kernel::PrimOp::GreaterEqual:
                op = kernel::PrimOp::Less;
                break;
            case kernel::PrimOp::Equal:
                op = kernel::PrimOp::NotEqual;
                break;
            case kernel::PrimOp::NotEqual:
                op = kernel::PrimOp::Equal;
                break;
            default:
                return std::nullopt;
        }
    }
    return Comparison{op, primitive->type, primitive->arguments[0], primitive->arguments[1]};
}

class Candidates {
  public:
    Candidates(const resource::Function& function, std::span<const resource::LogicalVar> variables)
        : function_(function),
          variables_(variables.begin(), variables.end()) {}

    // The bound its loop's condition tests, made non-strict: the branch the
    // reads after the head reach, over the variables the reads yield.
    void condition(std::uint32_t node) {
        std::vector<std::pair<resource::LogicalVar, resource::LogicalVar>> read;
        for (std::size_t step = 0; step < kConditionReach && node < function_.nodes.size(); ++step) {
            const resource::Node& at = function_.nodes[node];
            if (const auto* branch = std::get_if<resource::Branch>(&at.operation)) {
                const auto tested = comparison(branch->condition);
                if (tested) {
                    tested_bound(*tested, read);
                }
                return;
            }
            if (const auto* reads = std::get_if<resource::Read>(&at.operation)) {
                if (const auto named = contents_variable(function_, reads->version); named && head(*named)) {
                    read.emplace_back(reads->target, *named);
                }
            } else if (!std::holds_alternative<resource::Require>(at.operation) &&
                       !std::holds_alternative<resource::Offset>(at.operation)) {
                return;
            }
            if (at.edges.size() != 1) {
                return;
            }
            node = at.edges.front().target;
        }
    }

    // The bounds and equalities a route's context gives each variable, made
    // one-sided, and their order where it compares two of them.
    void bounds(const std::vector<kernel::Proposition>& context) {
        for (const resource::LogicalVar variable : variables_) {
            const kernel::IntType* type = machine_integer(function_, variable);
            if (type == nullptr) {
                continue;
            }
            const std::vector<resource::LogicalVar> same = equal_to(variable, context);
            const auto side = [&](const kernel::Term& term) -> std::optional<kernel::Term> {
                const auto named = as_variable(term);
                if (named && std::ranges::find(same, *named) != same.end()) {
                    return variable_term(variable);
                }
                return std::nullopt;
            };
            for (const kernel::Proposition& fact : context) {
                if (const auto* equal = std::get_if<kernel::Eq>(&fact.node);
                    equal != nullptr && equal->type == kernel::Type{*type}) {
                    if (side(equal->lhs) && std::holds_alternative<kernel::Literal>(equal->rhs.node)) {
                        both(*type, variable_term(variable), equal->rhs);
                    } else if (side(equal->rhs) && std::holds_alternative<kernel::Literal>(equal->lhs.node)) {
                        both(*type, variable_term(variable), equal->lhs);
                    }
                    continue;
                }
                const auto compared = comparison(fact);
                if (!compared || !(compared->type == *type)) {
                    continue;
                }
                const auto other = [&](const kernel::Term& term) -> std::optional<kernel::Term> {
                    if (std::holds_alternative<kernel::Literal>(term.node)) {
                        return term;
                    }
                    const auto named = as_variable(term);
                    return named && head(*named) && *named != variable ? std::optional{term} : std::nullopt;
                };
                if (side(compared->left)) {
                    if (const auto bound = other(compared->right)) {
                        order(*type, compared->op, variable_term(variable), *bound);
                    }
                } else if (side(compared->right)) {
                    if (const auto bound = other(compared->left)) {
                        order(*type, compared->op, *bound, variable_term(variable));
                    }
                }
            }
        }
    }

    // The sum of two variables a route gives literal values, over the
    // mathematical integers: `i + j == c` of two counters stepped in turn.
    void sums(const std::vector<kernel::Proposition>& context) {
        std::vector<std::pair<resource::LogicalVar, kernel::Wide>> valued;
        for (const resource::LogicalVar variable : variables_) {
            if (machine_integer(function_, variable) == nullptr) {
                continue;
            }
            if (const auto value = literal_of(variable, context)) {
                valued.emplace_back(variable, *value);
            }
        }
        const auto exact = [](resource::LogicalVar variable) {
            return kernel::Term::primitive(kernel::PrimOp::Convert, kernel::kMathInteger, {variable_term(variable)});
        };
        for (std::size_t first = 0; first < valued.size(); ++first) {
            for (std::size_t second = first + 1; second < valued.size(); ++second) {
                add(kernel::Proposition::equality(
                    kernel::Type{kernel::kMathInteger},
                    kernel::Term::primitive(kernel::PrimOp::AddWrap, kernel::kMathInteger,
                                            {exact(valued[first].first), exact(valued[second].first)}),
                    kernel::Term::literal(kernel::kMathInteger, valued[first].second + valued[second].second)));
            }
        }
    }

    // Two variables of one type equal, and in either order.
    void relations() {
        for (std::size_t first = 0; first < variables_.size(); ++first) {
            const kernel::IntType* type = machine_integer(function_, variables_[first]);
            for (std::size_t second = first + 1; type != nullptr && second < variables_.size(); ++second) {
                const kernel::IntType* other = machine_integer(function_, variables_[second]);
                if (other == nullptr || !(*other == *type)) {
                    continue;
                }
                const kernel::Term left = variable_term(variables_[first]);
                const kernel::Term right = variable_term(variables_[second]);
                add(kernel::Proposition::equality(kernel::Type{*type}, left, right));
                add(at_most(*type, left, right));
                add(at_most(*type, right, left));
            }
        }
    }

    std::vector<kernel::Proposition> take() && {
        return std::move(proposed_);
    }

  private:
    const resource::Function& function_;
    std::vector<resource::LogicalVar> variables_;
    std::vector<kernel::Proposition> proposed_;

    bool head(resource::LogicalVar variable) const {
        return std::ranges::find(variables_, variable) != variables_.end();
    }

    void add(kernel::Proposition candidate) {
        if (proposed_.size() < kMaxCandidates && std::ranges::find(proposed_, candidate) == proposed_.end()) {
            proposed_.push_back(std::move(candidate));
        }
    }

    // `left <= right`, unless the type's range alone gives it.
    void bounded(const kernel::IntType& type, const kernel::Term& left, const kernel::Term& right) {
        const auto* low = std::get_if<kernel::Literal>(&left.node);
        const auto* high = std::get_if<kernel::Literal>(&right.node);
        if ((low != nullptr && low->value <= kernel::minimum_value(type)) ||
            (high != nullptr && high->value >= kernel::maximum_value(type))) {
            return;
        }
        add(at_most(type, left, right));
    }

    void both(const kernel::IntType& type, const kernel::Term& variable, const kernel::Term& value) {
        bounded(type, value, variable);
        bounded(type, variable, value);
    }

    // What `left op right` gives as a one-sided bound, as strict as it is.
    void order(const kernel::IntType& type, kernel::PrimOp op, const kernel::Term& left, const kernel::Term& right) {
        switch (op) {
            case kernel::PrimOp::Less:
                add(compared(kernel::PrimOp::Less, type, left, right));
                break;
            case kernel::PrimOp::LessEqual:
                bounded(type, left, right);
                break;
            case kernel::PrimOp::Greater:
                add(compared(kernel::PrimOp::Less, type, right, left));
                break;
            case kernel::PrimOp::GreaterEqual:
                bounded(type, right, left);
                break;
            case kernel::PrimOp::Equal:
                both(type, left, right);
                break;
            default:
                break;
        }
    }

    // The literal `context` states `variable`, or a variable equal to it, is.
    std::optional<kernel::Wide> literal_of(resource::LogicalVar variable,
                                           const std::vector<kernel::Proposition>& context) const {
        const std::vector<resource::LogicalVar> same = equal_to(variable, context);
        const auto named = [&](const kernel::Term& term) {
            const auto other = as_variable(term);
            return other && std::ranges::find(same, *other) != same.end();
        };
        for (const kernel::Proposition& fact : context) {
            const auto* equal = std::get_if<kernel::Eq>(&fact.node);
            if (equal == nullptr) {
                continue;
            }
            if (const auto* literal = std::get_if<kernel::Literal>(&equal->rhs.node); literal && named(equal->lhs)) {
                return literal->value;
            }
            if (const auto* literal = std::get_if<kernel::Literal>(&equal->lhs.node); literal && named(equal->rhs)) {
                return literal->value;
            }
        }
        return std::nullopt;
    }

    // The variables `context` states equal to `variable`, it among them,
    // through equalities of two variables.
    std::vector<resource::LogicalVar> equal_to(resource::LogicalVar variable,
                                               const std::vector<kernel::Proposition>& context) const {
        std::vector<resource::LogicalVar> same{variable};
        for (bool grew = true; grew;) {
            grew = false;
            for (const kernel::Proposition& fact : context) {
                const auto* equal = std::get_if<kernel::Eq>(&fact.node);
                if (equal == nullptr) {
                    continue;
                }
                const auto left = as_variable(equal->lhs);
                const auto right = as_variable(equal->rhs);
                if (!left || !right) {
                    continue;
                }
                const bool has_left = std::ranges::find(same, *left) != same.end();
                const bool has_right = std::ranges::find(same, *right) != same.end();
                if (has_left != has_right) {
                    same.push_back(has_left ? *right : *left);
                    grew = true;
                }
            }
        }
        return same;
    }

    // The loop's condition over the variables its reads yield, non-strict:
    // `i < n` gives `i <= n`, `i > n` gives `n <= i`, and `i != n` both.
    void tested_bound(const Comparison& tested,
                      const std::vector<std::pair<resource::LogicalVar, resource::LogicalVar>>& read) {
        const auto side = [&](const kernel::Term& term) -> std::optional<kernel::Term> {
            if (std::holds_alternative<kernel::Literal>(term.node)) {
                return term;
            }
            const auto named = as_variable(term);
            for (const auto& [target, variable] : read) {
                if (named && *named == target) {
                    return variable_term(variable);
                }
            }
            return std::nullopt;
        };
        const auto left = side(tested.left);
        const auto right = side(tested.right);
        if (!left || !right || !kernel::is_machine(tested.type)) {
            return;
        }
        switch (tested.op) {
            case kernel::PrimOp::Less:
                bounded(tested.type, *left, *right);
                break;
            case kernel::PrimOp::Greater:
                bounded(tested.type, *right, *left);
                break;
            case kernel::PrimOp::NotEqual:
                bounded(tested.type, *left, *right);
                bounded(tested.type, *right, *left);
                break;
            default:
                break;
        }
    }
};

} // namespace

std::vector<resource::LogicalVar> meet_variables(const resource::Function& function,
                                                 std::span<const PlannedChunk> planned) {
    const auto established = [&](resource::Version version) {
        return std::ranges::any_of(function.nodes, [&](const resource::Node& node) {
            return std::visit(
                [&](const auto& operation) {
                    using Op = std::decay_t<decltype(operation)>;
                    if constexpr (std::is_same_v<Op, resource::Write> || std::is_same_v<Op, resource::Begin> ||
                                  std::is_same_v<Op, resource::End>) {
                        return operation.version == version;
                    } else {
                        return false;
                    }
                },
                node.operation);
        });
    };
    std::vector<resource::LogicalVar> variables;
    for (const PlannedChunk& chunk : planned) {
        if (chunk.leaves.has_value()) {
            continue;
        }
        const auto named = contents_variable(function, chunk.version);
        if (named && machine_integer(function, *named) != nullptr &&
            std::ranges::find(variables, *named) == variables.end() && !established(chunk.version)) {
            variables.push_back(*named);
        }
    }
    return variables;
}

std::vector<kernel::Proposition> invariant_candidates(
    const resource::Function& function, std::uint32_t node, std::span<const resource::LogicalVar> variables,
    std::span<const std::vector<kernel::Proposition>* const> arrivals) {
    if (variables.empty()) {
        return {};
    }
    Candidates candidates(function, variables);
    candidates.condition(node);
    for (const std::vector<kernel::Proposition>* context : arrivals) {
        candidates.bounds(*context);
        candidates.sums(*context);
    }
    candidates.relations();
    std::vector<kernel::Proposition> proposed = std::move(candidates).take();
    std::erase_if(proposed, [&](const kernel::Proposition& candidate) {
        return std::ranges::all_of(arrivals, [&](const std::vector<kernel::Proposition>* context) {
            return std::ranges::find(*context, candidate) != context->end();
        });
    });
    return proposed;
}

} // namespace cppl::obligations::detail

namespace cppl::obligations {

std::optional<Unkept> needed_fact(const resource::Function& function, const ProducedCertificate& produced,
                                  const Entailment& entails) {
    if (produced.unkept.empty()) {
        return std::nullopt;
    }
    for (const kernel::Proposition& goal : produced.obligations) {
        if (entails(goal)) {
            continue;
        }
        // The closure binds every variable and assumes the context's members
        // in order (`resource::closure`); with what was owed an implication
        // too, every premise is assumed, and the fact one more.
        const kernel::Proposition* at = &goal;
        for (std::size_t binder = 0; binder < function.logical.size(); ++binder) {
            const auto* forall = std::get_if<kernel::Forall>(&at->node);
            if (forall == nullptr) {
                return std::nullopt;
            }
            at = &*forall->body;
        }
        std::vector<kernel::Proposition> premises;
        while (const auto* implies = std::get_if<kernel::Implies>(&at->node)) {
            premises.push_back(*implies->premise);
            at = &*implies->conclusion;
        }
        // The latest given up first: the candidates a later attempt proposed
        // rather than the facts the entry alone brought.
        for (auto unkept = produced.unkept.rbegin(); unkept != produced.unkept.rend(); ++unkept) {
            std::vector<kernel::Proposition> assumed = premises;
            assumed.push_back(unkept->fact);
            if (entails(resource::closure(function, assumed, *at))) {
                return *unkept;
            }
        }
        return std::nullopt;
    }
    return std::nullopt;
}

} // namespace cppl::obligations
