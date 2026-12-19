// The memberships a goal and named evidence owe of the variables and arguments
// they range over (SPEC.md 8, PROOF-016, PROOFSRC-005).
//
// A parameter of `@N`, of a collection or of a refinement supposes its type's
// membership in front of the declaration's own premise. Membership of a
// collection quantifies over its keys and has no spelling a statement could
// name it by, so it is made to stand here instead. Nothing is supposed that the
// goal does not already suppose, and the kernel checks every introduction.

#include "contracts_conditions.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "generate_detail.hpp"
#include "math_collections.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <functional>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations {

namespace {

constexpr unsigned kMaxWalkDepth = 256;

void range_over(const vir::Type& type, std::vector<vir::Type>& types) {
    if (!detail::math_collections::requires_membership(type)) {
        return;
    }
    const auto same = [&type](const vir::Type& known) {
        return detail::math_collections::same_verification_type(known, type);
    };
    if (std::ranges::none_of(types, same)) {
        types.push_back(type);
    }
}

void range_over(const std::vector<vir::Parameter>& parameters, std::vector<vir::Type>& types) {
    for (const vir::Parameter& parameter : parameters) {
        range_over(parameter.type, types);
    }
}

void range_over(const vir::Expr& expression, std::vector<vir::Type>& types, unsigned depth = 0) {
    if (depth > kMaxWalkDepth) {
        return;
    }
    const auto each = [&](const std::vector<vir::Expr>& children) {
        for (const vir::Expr& child : children) {
            range_over(child, types, depth + 1);
        }
    };
    std::visit(
        [&](const auto& node) {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, vir::Universal> || std::is_same_v<Node, vir::Existential>) {
                for (const vir::Type& binder : node.binders) {
                    range_over(binder, types);
                }
                each(node.body);
            } else if constexpr (requires { node.arguments; }) {
                each(node.arguments);
            } else if constexpr (requires { node.operands; }) {
                each(node.operands);
            }
        },
        expression.node);
}

void range_over(const std::vector<vir::ProofStep>& steps, std::vector<vir::Type>& types) {
    for (const vir::ProofStep& step : steps) {
        std::visit(
            [&](const auto& node) {
                using Node = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<Node, vir::AssumeStep>) {
                    range_over(node.proposition, types);
                } else if constexpr (std::is_same_v<Node, vir::LetStep>) {
                    range_over(node.proposition, types);
                    range_over(node.body, types);
                } else if constexpr (std::is_same_v<Node, vir::ProductStep>) {
                    range_over(node.steps, types);
                } else if constexpr (std::is_same_v<Node, vir::InductionStep>) {
                    range_over(node.zero, types);
                    range_over(node.successor, types);
                } else if constexpr (std::is_same_v<Node, vir::CasesStep>) {
                    for (const vir::CaseArm& arm : node.arms) {
                        range_over(arm.steps, types);
                    }
                }
            },
            step.node);
    }
}

} // namespace

namespace detail::generation {

std::vector<vir::Type> ranged_types(const vir::Module& module) {
    std::vector<vir::Type> types;
    for (const vir::Law& law : module.laws) {
        range_over(law.parameters, types);
        range_over(law.proposition, types);
        if (law.premise.has_value()) {
            range_over(*law.premise, types);
        }
    }
    for (const vir::Proof& proof : module.proofs) {
        range_over(proof.parameters, types);
        range_over(proof.proposition, types);
        range_over(proof.steps, types);
    }
    return types;
}

const vir::Type* membership_stated(const Body& body, const kernel::Proposition& premise,
                                   const std::vector<Candidate>& candidates) {
    if (body.ranged == nullptr) {
        return nullptr;
    }
    // Candidates start with the binders in declaration order. For an
    // instantiation they also include the arguments in application order.
    // Recognize only the exact instantiated premise. Its proof is still
    // required separately at the use site.
    const auto match = [&](const vir::Type& type, const kernel::Term& subject, std::size_t first) {
        const contracts::IndexLowerer lower = [&](const vir::Expr& term) -> std::expected<kernel::Term, Failure> {
            const auto* ref = std::get_if<vir::ParameterRef>(&term.node);
            if (!ref || first > candidates.size() || ref->parameter >= candidates.size() - first ||
                lower_type(term.type) != candidates[first + ref->parameter].type)
                return std::unexpected(Failure{"missing collection index argument (SPEC.md DEP-006)", {}, {}});
            return candidates[first + ref->parameter].term;
        };
        std::optional<kernel::Proposition> domains;
        const auto member = contracts::membership(body.program, type, subject, &lower, &domains);
        return member && *member && **member == premise;
    };
    for (const vir::Type& type : *body.ranged) {
        const std::optional<kernel::Type> domain = lower_type(type);
        if (!domain.has_value()) {
            continue;
        }
        for (const Candidate& candidate : candidates) {
            if (!(candidate.type == *domain)) {
                continue;
            }
            if (match(type, candidate.term, 0) || (!body.binders.empty() && candidates.size() > body.binders.size() &&
                                                   match(type, candidate.term, body.binders.size()))) {
                return &type;
            }
        }
    }
    return nullptr;
}

const vir::Type* unspelled_membership(const Body& body, const kernel::Proposition& premise,
                                      const std::vector<Candidate>& candidates) {
    const vir::Type* type = membership_stated(body, premise, candidates);
    return type != nullptr && math_collections::has_observational_equality(*type) ? type : nullptr;
}

namespace {

std::vector<Candidate> variables_of(const std::vector<kernel::Type>& scope) {
    std::vector<Candidate> variables;
    variables.reserve(scope.size());
    for (std::size_t position = 0; position < scope.size(); ++position) {
        variables.push_back(
            Candidate{scope[position], kernel::Term::variable(kernel::parameter_reference(scope.size(), position))});
    }
    return variables;
}

} // namespace

std::vector<Candidate> candidates_of(const Body& body, const std::vector<vir::Expr>& arguments) {
    std::vector<Candidate> candidates = variables_of(body.binders);
    for (const vir::Expr& argument : arguments) {
        TermLowering lowering(body.definitions, body.depth);
        const std::optional<kernel::Type> type = lower_type(argument.type);
        auto term = lowering.specifying(body.program.guarded).lower(argument);
        if (type.has_value() && term.has_value()) {
            candidates.push_back(Candidate{*type, std::move(*term)});
        }
    }
    return candidates;
}

Opened open_ranges(const Body& body, const kernel::Proposition& goal) {
    Opened opened;
    opened.inner = under_quantifiers(goal, opened.binders);
    opened.conclusion = opened.inner;
    if (!std::holds_alternative<kernel::Implies>(opened.conclusion->node)) {
        return opened;
    }
    std::vector<kernel::Type> scope = body.binders;
    scope.insert(scope.end(), opened.binders.begin(), opened.binders.end());
    const std::vector<Candidate> variables = variables_of(scope);
    while (const auto* implication = std::get_if<kernel::Implies>(&opened.conclusion->node)) {
        if (membership_stated(body, *implication->premise, variables) == nullptr) {
            break;
        }
        opened.memberships.push_back(*implication->premise);
        opened.conclusion = &*implication->conclusion;
    }
    return opened;
}

std::optional<kernel::ProofTerm> established_here(const Body& body, const kernel::Proposition& premise) {
    return scoped_evidence(body.context, premise, body.binders, standing_assumptions(body), body.automation);
}

std::optional<Instantiation> at_members(const Body& body, const std::vector<Candidate>& arguments, Instantiation state,
                                        const std::function<bool(const kernel::Proposition&)>& reached) {
    while (!reached(state.proposition)) {
        if (const auto* owed = std::get_if<kernel::And>(&state.proposition.node); body.partial && owed != nullptr) {
            kernel::Proposition stated = *owed->right;
            state.term =
                kernel::ProofTerm::conjunction_elimination(std::move(state.proposition), std::move(state.term), true);
            state.proposition = std::move(stated);
            continue;
        }
        const auto* implication = std::get_if<kernel::Implies>(&state.proposition.node);
        if (implication == nullptr || membership_stated(body, *implication->premise, arguments) == nullptr) {
            return std::nullopt;
        }
        std::optional<kernel::ProofTerm> member = established_here(body, *implication->premise);
        if (!member.has_value()) {
            return std::nullopt;
        }
        kernel::Proposition conclusion = *implication->conclusion;
        state.term = kernel::ProofTerm::implication_elimination(std::move(state.proposition), std::move(state.term),
                                                                std::move(*member));
        state.proposition = std::move(conclusion);
    }
    return state;
}

} // namespace detail::generation

} // namespace cppl::obligations
