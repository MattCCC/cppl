// What a path holds of the characterized functions its contract clauses
// apply and its calls run (SPEC.md SPECEXPR-006).

#include "characterized.hpp"
#include "contracts_conditions.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/obligations/contracts.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail::contracts {

kernel::Proposition Conditions::open(kernel::Proposition clause, const Applications& applications,
                                     const std::vector<kernel::Term>& values, Scope& scope) const {
    // A clause not stated as its applications say is left closed: what it
    // states is then supposed or owed as a whole, which is never more.
    const kernel::Proposition* at = &clause;
    for (const Application& applied : applications.applied) {
        const auto* quantified = std::get_if<kernel::Forall>(&at->node);
        if (quantified == nullptr || !(quantified->binder == applied.result)) {
            return clause;
        }
        at = &*quantified->body;
    }
    for (std::size_t premise = 0; premise < applications.premises; ++premise) {
        const auto* implication = std::get_if<kernel::Implies>(&at->node);
        if (implication == nullptr) {
            return clause;
        }
        at = &*implication->conclusion;
    }
    const std::size_t first = scope.binders.size();
    for (const Application& applied : applications.applied) {
        scope.names.emplace(scope.binders.size(), program_.contracts[applied.callee].name + "(...)");
        scope.binders.push_back(applied.result);
        scope.events.emplace_back(applied.result);
        clause = kernel::Proposition{*std::get<kernel::Forall>(clause.node).body};
    }
    for (std::size_t premise = 0; premise < applications.premises; ++premise) {
        const auto& implication = std::get<kernel::Implies>(clause.node);
        scope.events.emplace_back(*implication.premise);
        clause = kernel::Proposition{*implication.conclusion};
    }
    for (std::size_t index = 0; index < applications.applied.size(); ++index) {
        const Application& applied = applications.applied[index];
        std::vector<kernel::Term> arguments;
        arguments.reserve(applied.arguments.size());
        for (const kernel::Term& argument : applied.arguments) {
            arguments.push_back(specialize_term(argument, values, applications.applied.size()));
        }
        hold(applied.callee, std::move(arguments), first + index, scope);
        if (std::ranges::find(scope.relied_on, applied.callee) == scope.relied_on.end()) {
            scope.relied_on.push_back(applied.callee);
        }
    }
    return clause;
}

void Conditions::hold(std::size_t callee, std::vector<kernel::Term> arguments, std::size_t binder, Scope& scope) const {
    const ContractVerification& function = program_.contracts[callee];
    const std::size_t depth = scope.binders.size();
    const auto variable = [depth](std::size_t position) {
        return kernel::Term::variable(kernel::parameter_reference(depth, position));
    };
    for (const Scope::Held& held : scope.held) {
        if (held.callee != callee || held.arguments.size() != arguments.size()) {
            continue;
        }
        kernel::Proposition equal =
            kernel::Proposition::equality(function.result, variable(binder), variable(held.binder));
        std::optional<kernel::Proposition> same;
        for (std::size_t position = 0; position < arguments.size(); ++position) {
            const kernel::Term earlier =
                kernel::shift(held.arguments[position], static_cast<std::uint32_t>(depth - held.depth));
            if (earlier == arguments[position]) {
                continue;
            }
            kernel::Proposition argument =
                kernel::Proposition::equality(function.parameters[position], arguments[position], earlier);
            same = same.has_value() ? kernel::Proposition::conjunction(std::move(*same), std::move(argument))
                                    : std::move(argument);
        }
        scope.events.emplace_back(
            same.has_value() ? kernel::Proposition::implication(std::move(*same), std::move(equal)) : std::move(equal));
    }
    scope.held.push_back(Scope::Held{callee, std::move(arguments), binder, depth});
}

} // namespace cppl::obligations::detail::contracts
