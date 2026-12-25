// Contract-characterized application (SPEC.md SPECEXPR-006).
//
// A verified pure function whose body is not one return expression is not a
// definition the formal core unfolds. A contract clause may still apply one
// whose checked contract is all that is needed: it is pure, so an application
// denotes one value of its arguments, and it terminates normally, so that
// value exists and satisfies the function's postcondition wherever its
// preconditions hold. The clause is stated of every value that does, through a
// binder per application; nothing about the body is unfolded, and the formal
// core gains no symbol and no axiom.

#include "characterized.hpp"

#include "contracts_conditions.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/source/storage.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "generate_detail.hpp"
#include "lowering.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

namespace {

// Bounds the applications one clause states: each is a binder and a fact of
// the clause, and each pair of one function's applications a fact more.
constexpr std::size_t kMaxApplications = 64;

std::string written_at(const source::SourceLocation& location) {
    return location.file + ":" + std::to_string(location.line);
}

// Calls `visit` on each expression directly below `expression`, saying
// whether it is a quantifier's body.
template <typename Visit> void children(const vir::Expr& expression, const Visit& visit) {
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.arguments; }) {
                for (const vir::Expr& argument : node.arguments) {
                    visit(argument, false);
                }
            }
            if constexpr (requires { node.extent; }) {
                for (const vir::Expr& extent : node.extent) {
                    visit(extent, false);
                }
            }
            if constexpr (requires { node.operands; }) {
                for (const vir::Expr& operand : node.operands) {
                    visit(operand, false);
                }
            }
            if constexpr (requires { node.body; }) {
                for (const vir::Expr& body : node.body) {
                    visit(body, true);
                }
            }
        },
        expression.node);
}

// Index calls have no expression children in VIR. Visit their actuals
// first, both when scheduling dependencies and when binding the clause.
template <typename Visit> void index_calls(const vir::Expr& expression, const Visit& visit) {
    const auto term = [&](auto&& self, const source::BoundIndex& index, unsigned depth) -> void {
        if (depth >= 128)
            return; // the membership builder rejects excessive depth
        for (const auto& operand : index.operands)
            self(self, operand, depth + 1);
        if (index.operation == source::IndexOperation::GuardedCall)
            visit(index);
    };
    const auto type = [&](auto&& self, const vir::Type& binder, unsigned depth) -> void {
        if (depth > 32)
            return;
        for (const auto& refinement : binder.refinements)
            for (const auto& index : refinement.bindings)
                term(term, index, 0);
        if (const auto* value = std::get_if<vir::ValueType>(&binder.node))
            for (const auto& component : value->projections)
                self(self, component, depth + 1);
    };
    if (const auto* all = std::get_if<vir::Universal>(&expression.node))
        for (const auto& binder : all->binders)
            type(type, binder, 0);
    if (const auto* some = std::get_if<vir::Existential>(&expression.node))
        for (const auto& binder : some->binders)
            type(type, binder, 0);
}

// A clause value precedes the quantifiers. Its arguments can read only
// the original parameters and result, never a later quantifier binder.
bool fixed_arguments(const source::BoundIndex& term, std::size_t binders, unsigned depth = 0) {
    return depth < 128 && (term.operation != source::IndexOperation::Parameter || term.parameter < binders) &&
           std::ranges::all_of(
               term.operands, [&](const auto& arg) { return fixed_arguments(arg, binders, depth + 1); });
}

// Every application of a characterized function `expression` makes, each
// after those in its arguments, or the first that is refused.
void applications_in(const vir::Expr& expression, const Program& program, bool quantified,
                     std::vector<const vir::Expr*>& applied, std::optional<Failure>& refused,
                     IndexApplications& indices, std::size_t binders) {
    index_calls(expression, [&](const source::BoundIndex& term) {
        if (refused || !program.shaped.contains(term.callee))
            return;
        if (quantified || !fixed_arguments(term, binders) || !program.characterization(term.callee)) {
            refused = Failure{"a collection index needs an established contract at fixed clause arguments "
                              "outside a quantifier body (SPEC.md SPECEXPR-006, DEP-009)",
                              expression.provenance.range.begin,
                              {}};
            return;
        }
        if (indices.terms.size() <= kMaxApplications &&
            std::ranges::none_of(indices.terms, [&](const auto* earlier) { return *earlier == term; }))
            indices.terms.push_back(&term);
    });
    children(expression, [&](const vir::Expr& child, bool body) {
        if (!refused.has_value()) {
            applications_in(child, program, quantified || body, applied, refused, indices, binders);
        }
    });
    const auto* call = std::get_if<vir::Call>(&expression.node);
    if (refused.has_value() || call == nullptr) {
        return;
    }
    const source::SourceLocation& location = expression.provenance.range.begin;
    if (program.characterization(call->callee.usr) != nullptr) {
        if (quantified) {
            refused = Failure{"'" + call->callee_name +
                                  "' is applied inside a quantifier's body: an application of a function "
                                  "characterized by its contract is stated by one value of the whole clause, and "
                                  "there its arguments may name the quantifier's binders (SPEC.md SPECEXPR-006)",
                              location,
                              {}};
            return;
        }
        applied.push_back(&expression);
    } else if (program.shaped.contains(call->callee.usr)) {
        const auto why = program.uncharacterized.find(call->callee.usr);
        refused = Failure{"'" + call->callee_name +
                              "' is not characterized by its contract, so a specification may not apply it (SPEC.md "
                              "SPECEXPR-006): " +
                              (why != program.uncharacterized.end()
                                   ? why->second
                                   : std::string("its contract is not established before this clause is stated")),
                          location,
                          {}};
    }
}

// Whether `clause` has the binders and premises `applications` says it opens
// with.
bool opens_with(const kernel::Proposition& clause, const Applications& applications) {
    const kernel::Proposition* at = &clause;
    for (const Application& applied : applications.applied) {
        const auto* quantified = std::get_if<kernel::Forall>(&at->node);
        if (quantified == nullptr || !(quantified->binder == applied.result)) {
            return false;
        }
        at = &*quantified->body;
    }
    for (std::size_t premise = 0; premise < applications.premises; ++premise) {
        const auto* implication = std::get_if<kernel::Implies>(&at->node);
        if (implication == nullptr) {
            return false;
        }
        at = &*implication->conclusion;
    }
    return true;
}

kernel::Proposition conjoined_below(const kernel::Proposition& at, std::size_t binders, std::size_t premises,
                                    const kernel::Proposition& extra) {
    if (binders > 0) {
        const auto& quantified = std::get<kernel::Forall>(at.node);
        return kernel::Proposition::for_all(quantified.binder,
                                            conjoined_below(*quantified.body, binders - 1, premises, extra));
    }
    if (premises > 0) {
        const auto& implication = std::get<kernel::Implies>(at.node);
        return kernel::Proposition::implication(*implication.premise,
                                                conjoined_below(*implication.conclusion, 0, premises - 1, extra));
    }
    return kernel::Proposition::conjunction(at, extra);
}

// Why a candidate's own contract and body do not characterize it, apart from
// what it calls within its recursion group, which `within` collects.
std::optional<std::string> own_refusal(const Program& program, const ContractVerification& contract,
                                       const vir::Function& function, const DefinitionMap& definitions,
                                       const std::vector<std::string>& group, std::vector<std::string>& within) {
    for (const vir::Parameter& parameter : function.parameters) {
        if (source::may_write(parameter.passing)) {
            return "it may write its parameter '" + parameter.name + "', so an application would have an effect";
        }
    }
    if (function.contract.has_value() && !function.contract->capabilities.empty()) {
        return std::string("it states a memory capability, so its value depends on memory as well as on its "
                           "arguments");
    }
    if (function.dispatch.has_value() || function.constructed.has_value() || !function.returned_value.has_value()) {
        return std::string("it is not a function of its arguments alone with a body in this translation unit");
    }
    std::optional<std::string> refused;
    const auto walk = [&](const auto& self, const vir::Expr& expression) -> void {
        if (refused.has_value()) {
            return;
        }
        if (std::holds_alternative<vir::ExceptionalExit>(expression.node) ||
            std::holds_alternative<vir::ExceptionalEdge>(expression.node)) {
            refused = "it may end by an exception, or evaluate an operand before a call beside it, and only a normal "
                      "return gives an application a value";
            return;
        }
        if (std::holds_alternative<vir::UnsafeRegion>(expression.node)) {
            refused = "it passes through an unsafe block, whose effects are not checked and which need not return";
            return;
        }
        if (const auto* call = std::get_if<vir::Call>(&expression.node)) {
            const std::string& usr = call->callee.usr;
            if (call->library.has_value()) {
                refused = "it calls the library operation '" + call->callee_name +
                          "', which is not established pure or terminating";
            } else if (call->validation.has_value()) {
                refused = "it calls the validation '" + call->callee_name + "', which is not a definition";
            } else if (!call->dispatch.empty()) {
                refused = "its call to '" + call->callee_name + "' is dispatched on the object's dynamic type";
            } else if (std::ranges::find(group, usr) != group.end()) {
                if (std::ranges::find(within, usr) == within.end()) {
                    within.push_back(usr);
                }
            } else if (!definitions.contains(usr) && program.guarded_definition(usr) == nullptr &&
                       program.characterization(usr) == nullptr) {
                const auto why = program.uncharacterized.find(usr);
                refused = "it calls '" + call->callee_name + "', which is " +
                          (why != program.uncharacterized.end()
                               ? "not characterized by its contract: " + why->second
                               : std::string("neither a definition nor characterized by its contract"));
            }
            if (refused.has_value()) {
                return;
            }
        }
        children(expression, [&](const vir::Expr& child, bool) { self(self, child); });
    };
    walk(walk, *function.returned_value);
    if (refused.has_value()) {
        return refused;
    }
    if (!contract.unsafe_regions.empty()) {
        return "it passes through the unsafe block at " + written_at(contract.unsafe_regions.front()) +
               ", which need not return";
    }
    if (!contract.unmeasured_loops.empty()) {
        return "its loop at " + written_at(contract.unmeasured_loops.front()) +
               " states no measure, so its termination is not established (SPEC.md TERMINATION-006)";
    }
    if (!contract.returns) {
        return std::string("no path of it returns normally");
    }
    if (contract.entry_values || contract.imported.has_value()) {
        return std::string("its contract is not stated over its arguments alone in this translation unit");
    }
    // The result is the innermost binder of the postcondition: shifting only
    // the binders outside it changes nothing exactly when it is not mentioned.
    if (kernel::shift(contract.postcondition, 1, 0) == kernel::shift(contract.postcondition, 1, 1)) {
        return std::string("its postcondition does not mention 'result', so it states nothing of the value an "
                           "application would denote");
    }
    return std::nullopt;
}

} // namespace

std::expected<Clause, Failure> lower_clause(const vir::Expr& expression, const Program& program,
                                            const DefinitionMap& definitions, std::size_t binders) {
    std::vector<const vir::Expr*> sites;
    std::optional<Failure> refused;
    IndexApplications indices;
    applications_in(expression, program, false, sites, refused, indices, binders);
    if (refused.has_value()) {
        return std::unexpected(std::move(*refused));
    }
    if (sites.empty() && indices.terms.empty()) {
        auto stated = lower_predicate(expression, program, definitions, binders);
        if (!stated) {
            return std::unexpected(stated.error());
        }
        return Clause{std::move(*stated), {}};
    }
    const auto total = sites.size() + indices.terms.size();
    if (total > kMaxApplications) {
        return std::unexpected(Failure{"this clause makes " + std::to_string(total) +
                                           " applications of functions characterized by their contracts, more "
                                           "than the " +
                                           std::to_string(kMaxApplications) +
                                           " one clause may state (SPEC.md SPECEXPR-006)",
                                       expression.provenance.range.begin,
                                       {}});
    }
    const std::size_t scope = binders + total;
    CallBindings calls;
    for (std::size_t index = 0; index < sites.size(); ++index) {
        if (!calls.emplace(sites[index]->id.value, binders + index).second)
            return std::unexpected(Failure{"duplicate application identity in contract clause (SPEC.md SPECEXPR-006)",
                                           sites[index]->provenance.range.begin,
                                           {}});
    }
    // An application owes its function's preconditions where it is
    // evaluated, as an application of a guarded definition does (PURE-008).
    std::vector<GuardedDefinition> guarded = program.guarded;
    guarded.insert(guarded.end(), program.characterized_preconditions.begin(),
                   program.characterized_preconditions.end());
    indices.guards = &guarded;
    const auto ordinary = sites.size();
    std::vector<vir::Expr> indexed;
    indexed.reserve(indices.terms.size());
    std::size_t remaining = 4096;
    for (const auto* term : indices.terms) {
        auto application = contracts::index_expression(program, *term, remaining, &indices);
        if (!application || !std::holds_alternative<vir::Call>(application->node))
            return std::unexpected(Failure{
                "invalid or excessive characterized index (SPEC.md DEP-009)", expression.provenance.range.begin, {}});
        // Identical index applications share one value. The ordinary
        // congruence premises relate it to applications in the clause.
        indices.calls.try_emplace(application->id.value, binders + sites.size());
        indexed.push_back(std::move(*application));
        sites.push_back(&indexed.back());
    }
    const auto value_of = [&](std::size_t index) {
        return kernel::Term::variable(kernel::parameter_reference(scope, binders + index));
    };

    Applications applications;
    std::vector<kernel::Proposition> premises;
    for (std::size_t index = 0; index < sites.size(); ++index) {
        const auto& call = std::get<vir::Call>(sites[index]->node);
        const std::size_t position = program.characterization(call.callee.usr)->contract;
        const ContractVerification& callee = program.contracts[position];
        if (call.arguments.size() != callee.parameters.size()) {
            return std::unexpected(Failure{"an application of '" + call.callee_name +
                                               "' passes a different number of arguments from its parameters",
                                           sites[index]->provenance.range.begin,
                                           {}});
        }
        std::vector<kernel::Term> arguments;
        for (const vir::Expr& argument : call.arguments) {
            const auto& bindings = index < ordinary ? calls : indices.calls;
            auto lowered = lower_value(argument, definitions, scope, &bindings, nullptr, nullptr, &guarded);
            if (!lowered) {
                return std::unexpected(lowered.error());
            }
            arguments.push_back(std::move(*lowered));
        }
        // What the function's contract states of its value, where its
        // preconditions hold.
        std::vector<kernel::Type> state = callee.parameters;
        state.push_back(callee.result);
        std::vector<kernel::Term> values = arguments;
        values.push_back(value_of(index));
        kernel::Proposition states = contracts::specialize(callee.postcondition, state, values);
        for (const kernel::Proposition& precondition : std::views::reverse(callee.preconditions)) {
            states = kernel::Proposition::implication(contracts::specialize(precondition, callee.parameters, arguments),
                                                      std::move(states));
        }
        premises.push_back(std::move(states));
        applications.applied.push_back(Application{position, callee.result, std::move(arguments)});
    }
    // The function is pure, so its applications at equal arguments are one
    // value; at arguments written alike, that is a fact outright.
    for (std::size_t later = 1; later < applications.applied.size(); ++later) {
        for (std::size_t earlier = 0; earlier < later; ++earlier) {
            const Application& first = applications.applied[earlier];
            const Application& second = applications.applied[later];
            if (first.callee != second.callee) {
                continue;
            }
            const ContractVerification& callee = program.contracts[first.callee];
            kernel::Proposition equal =
                kernel::Proposition::equality(callee.result, value_of(earlier), value_of(later));
            std::optional<kernel::Proposition> same;
            for (std::size_t position = 0; position < first.arguments.size(); ++position) {
                if (first.arguments[position] == second.arguments[position]) {
                    continue;
                }
                kernel::Proposition argument = kernel::Proposition::equality(
                    callee.parameters[position], first.arguments[position], second.arguments[position]);
                same = same.has_value() ? kernel::Proposition::conjunction(std::move(*same), std::move(argument))
                                        : std::move(argument);
            }
            premises.push_back(same.has_value() ? kernel::Proposition::implication(std::move(*same), std::move(equal))
                                                : std::move(equal));
        }
    }

    auto stated = generation::lower_applying(expression, program, definitions, scope, calls, guarded, indices);
    if (!stated) {
        return std::unexpected(stated.error());
    }
    kernel::Proposition clause = std::move(*stated);
    for (kernel::Proposition& premise : std::views::reverse(premises)) {
        clause = kernel::Proposition::implication(std::move(premise), std::move(clause));
    }
    for (const Application& applied : std::views::reverse(applications.applied)) {
        clause = kernel::Proposition::for_all(applied.result, std::move(clause));
    }
    applications.premises = premises.size();
    return Clause{std::move(clause), std::move(applications)};
}

kernel::Proposition conjoined(const kernel::Proposition& clause, const Applications& applications,
                              kernel::Proposition extra) {
    if (applications.applied.empty() || !opens_with(clause, applications)) {
        return kernel::Proposition::conjunction(clause, std::move(extra));
    }
    const auto inner = static_cast<std::uint32_t>(applications.applied.size());
    return conjoined_below(clause, applications.applied.size(), applications.premises, kernel::shift(extra, inner));
}

kernel::Term specialize_term(kernel::Term term, const std::vector<kernel::Term>& values, std::size_t inner) {
    const std::size_t count = values.size();
    for (std::size_t index = 0; index < count; ++index) {
        term = kernel::instantiate(term, values[index], static_cast<std::uint32_t>(count - 1 - index + inner));
    }
    return term;
}

void collect_applied(const vir::Expr& clause, const Program& program, std::vector<std::string>& applied) {
    index_calls(clause, [&](const source::BoundIndex& term) {
        if (program.shaped.contains(term.callee) && std::ranges::find(applied, term.callee) == applied.end())
            applied.push_back(term.callee);
    });
    if (const auto* call = std::get_if<vir::Call>(&clause.node);
        call != nullptr && program.shaped.contains(call->callee.usr) &&
        std::ranges::find(applied, call->callee.usr) == applied.end()) {
        applied.push_back(call->callee.usr);
    }
    children(clause, [&](const vir::Expr& child, bool) { collect_applied(child, program, applied); });
}

void characterize(Program& program, const std::vector<std::size_t>& contracts,
                  const std::vector<const vir::Function*>& functions, const DefinitionMap& definitions) {
    std::vector<std::string> group;
    group.reserve(functions.size());
    for (const vir::Function* function : functions) {
        group.push_back(function->symbol.usr);
    }
    std::vector<bool> candidate(functions.size(), false);
    std::vector<std::optional<std::string>> refused(functions.size());
    std::vector<std::vector<std::string>> within(functions.size());
    for (std::size_t index = 0; index < functions.size(); ++index) {
        candidate[index] = program.shaped.contains(group[index]);
        if (candidate[index]) {
            refused[index] = own_refusal(program, program.contracts[contracts[index]], *functions[index], definitions,
                                         group, within[index]);
        }
    }
    // A call within the recursion group is to a function characterized only
    // if every member it reaches is: the greatest fixed point, as totality is
    // settled (TERMINATION-007).
    for (bool changed = true; changed;) {
        changed = false;
        for (std::size_t index = 0; index < functions.size(); ++index) {
            if (!candidate[index] || refused[index].has_value()) {
                continue;
            }
            for (const std::string& usr : within[index]) {
                const auto member = static_cast<std::size_t>(std::ranges::find(group, usr) - group.begin());
                if (!candidate[member] || refused[member].has_value()) {
                    refused[index] = "it calls '" + functions[member]->qualified_name +
                                     "', which is not characterized by its contract";
                    changed = true;
                    break;
                }
            }
        }
    }
    for (std::size_t index = 0; index < functions.size(); ++index) {
        if (!candidate[index]) {
            continue;
        }
        if (refused[index].has_value()) {
            program.uncharacterized.insert_or_assign(group[index], std::move(*refused[index]));
            continue;
        }
        const ContractVerification& contract = program.contracts[contracts[index]];
        program.characterized.push_back(Characterization{group[index], contracts[index]});
        if (contract.preconditions.empty()) {
            continue;
        }
        kernel::Proposition precondition = contract.preconditions.front();
        for (std::size_t position = 1; position < contract.preconditions.size(); ++position) {
            precondition = kernel::Proposition::conjunction(std::move(precondition), contract.preconditions[position]);
        }
        std::string statement;
        if (functions[index]->contract.has_value()) {
            for (const vir::Expr& written : functions[index]->contract->preconditions) {
                statement += (statement.empty() ? "" : " && ") + vir::describe(written);
            }
        }
        GuardedDefinition owed{group[index],
                               functions[index]->qualified_name,
                               kernel::DefId{},
                               contract.parameters,
                               std::move(precondition),
                               statement.empty() ? "its parameters' refinements" : statement};
        owed.characterized = true;
        program.characterized_preconditions.push_back(std::move(owed));
    }
}

} // namespace cppl::obligations::detail
