// Stating a function's contract: its obligations, the refinements its
// parameters and result carry, and the calls each path makes.

#include "characterized.hpp"
#include "contracts_conditions.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/storage.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "entry_values.hpp"
#include "lowering.hpp"
#include "walks.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <functional>
#include <iterator>
#include <map>
#include <optional>
#include <ranges>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

using contracts::close;
using contracts::Conditions;
using contracts::postcondition_at;
using contracts::specialize;

namespace contracts {

void report(diagnostics::Engine& engine, const vir::Function& function, const Failure& failure,
            const std::function<std::string(const Failure&)>& explain) {
    diagnostics::Diagnostic diagnostic;
    diagnostic.severity = diagnostics::Severity::Error;
    diagnostic.category = diagnostics::Category::UnsupportedSemantics;
    diagnostic.location = failure.location.is_valid() ? failure.location : function.range.begin;
    diagnostic.message =
        "verified function '" + function.qualified_name + "' cannot be stated to the formal core: " + failure.reason;
    const std::string note = explain(failure);
    if (!note.empty()) {
        diagnostic.notes.push_back({note, diagnostic.location});
    }
    engine.report(std::move(diagnostic));
}

kernel::Proposition quantify(const std::vector<kernel::Type>& parameters, kernel::Proposition goal) {
    for (const auto& parameter : std::views::reverse(parameters)) {
        goal = kernel::Proposition::for_all(parameter, std::move(goal));
    }
    return goal;
}

kernel::Proposition specialize(kernel::Proposition proposition, const std::vector<kernel::Type>& parameters,
                               const std::vector<kernel::Term>& arguments) {
    proposition = quantify(parameters, std::move(proposition));
    for (const auto& argument : arguments) {
        proposition = kernel::instantiate(*std::get<kernel::Forall>(proposition.node).body, argument);
    }
    return proposition;
}

} // namespace contracts

namespace {

// `stated`, one of `contract`'s postconditions, at the entry values `entry`,
// the post-state values `arguments` and the result `value`. The entry values
// are bound outermost, and only where the contract reads them.
kernel::Proposition at_state(const ContractVerification& contract, const kernel::Proposition& stated,
                             const std::vector<kernel::Term>& entry, std::vector<kernel::Term> arguments,
                             kernel::Term value) {
    std::vector<kernel::Type> binders;
    if (contract.entry_values) {
        binders = contract.parameters;
    }
    binders.insert(binders.end(), contract.parameters.begin(), contract.parameters.end());
    binders.push_back(contract.result);
    return specialize(stated, binders,
                      contracts::state_values(contract, entry, std::move(arguments), std::move(value)));
}

} // namespace

namespace contracts {

std::vector<kernel::Term> state_values(const ContractVerification& contract, const std::vector<kernel::Term>& entry,
                                       std::vector<kernel::Term> arguments, kernel::Term value) {
    std::vector<kernel::Term> values;
    if (contract.entry_values) {
        values = entry;
    }
    values.insert(values.end(), std::make_move_iterator(arguments.begin()), std::make_move_iterator(arguments.end()));
    values.push_back(std::move(value));
    return values;
}

kernel::Proposition postcondition_at(const ContractVerification& callee, const std::vector<kernel::Term>& entry,
                                     std::vector<kernel::Term> arguments, kernel::Term value) {
    return at_state(callee, callee.postcondition, entry, std::move(arguments), std::move(value));
}

// What a normal return of `function` is charged at its post-state `arguments`
// and result `value` (SPEC.md REFINE-062, CLASS-010).
kernel::Proposition owed_at_return(const ContractVerification& function, const std::vector<kernel::Term>& entry,
                                   std::vector<kernel::Term> arguments, kernel::Term value) {
    return at_state(function, function.owed_at_return, entry, std::move(arguments), std::move(value));
}

// Transform the continuation backwards, inside its original binder scope.
// Definedness, entry checks and loop cutpoints each use the prefix ending
// immediately before the action they justify (VERIFIED-009..VERIFIED-011).
kernel::Proposition weakest_precondition(const std::vector<kernel::Type>& parameters,
                                         const std::vector<PredicateStep>& path, kernel::Proposition goal) {
    for (const auto& step : std::views::reverse(path)) {
        if (const auto* assignment = std::get_if<Assignment>(&step))
            goal = kernel::instantiate(goal, assignment->value);
        else if (const auto* binder = std::get_if<kernel::Type>(&step))
            goal = kernel::Proposition::for_all(*binder, std::move(goal));
        else
            goal = kernel::Proposition::implication(std::get<kernel::Proposition>(step), std::move(goal));
    }
    return quantify(parameters, std::move(goal));
}

kernel::Proposition close(const ContractVerification& function, const ReturnPath& path, std::size_t prefix,
                          std::size_t conditions, bool abstract, kernel::Proposition goal,
                          std::optional<Assignment> result) {
    // The composition proof opens all call results before using the guards.
    // Lift every earlier fact into precisely that context.
    std::vector<PredicateStep> steps;
    steps.reserve(2 * prefix + function.preconditions.size() + conditions + 1);
    for (std::size_t index = 0; index < prefix; ++index)
        steps.emplace_back(path.calls[index].result);
    for (const auto& precondition : function.preconditions)
        steps.emplace_back(kernel::shift(precondition, static_cast<std::uint32_t>(prefix)));
    for (std::size_t index = 0; index < conditions; ++index) {
        const auto& condition = path.conditions[index];
        steps.emplace_back(abstract
                               ? kernel::shift(condition.abstract, static_cast<std::uint32_t>(prefix - condition.calls))
                               : condition.actual);
    }
    for (std::size_t index = 0; index < prefix; ++index)
        steps.emplace_back(
            kernel::shift(path.calls[index].postcondition, static_cast<std::uint32_t>(prefix - index - 1)));
    if (result)
        steps.emplace_back(std::move(*result));
    return weakest_precondition(function.parameters, steps, std::move(goal));
}

} // namespace contracts

namespace {

Obligation obligation_for(const Program& program, const ReturnPath& path, Origin origin, std::string subject,
                          source::SourceRange range, kernel::Proposition goal, const kernel::Proposition& reasoning) {
    Obligation obligation;
    obligation.origin = origin;
    obligation.subject = std::move(subject);
    obligation.range = std::move(range);
    obligation.goal = std::move(goal);
    obligation.id = identify_goal(program.context, obligation.subject, obligation.goal);
    if (!path.calls.empty()) {
        source::Hasher hasher;
        hasher.update_field("verified-call-composition-v1");
        hasher.update_field(obligation.id.digest.to_short_hex(64));
        hasher.update_field(identify_goal(program.context, obligation.subject, reasoning).digest.to_short_hex(64));
        for (const auto& call : path.calls) {
            const auto callee = std::ranges::find(program.contracts, call.callee, &ContractVerification::function);
            hasher.update_field(program.obligations[callee->obligation].id.digest.to_short_hex(64));
        }
        obligation.id = ObligationId{hasher.finish()};
    }
    return obligation;
}

std::expected<void, Failure> append_calls(const vir::Expr& expression, const vir::Function& function,
                                          const Contracts& contracts, const ContractVerification& plan,
                                          ReturnPath& path, CallBindings& bindings, const VersionBindings& versions,
                                          const DefinitionMap& pure_definitions, const DefinitionMap& definitions,
                                          const std::map<std::string, std::size_t>& established, const Program& program,
                                          std::vector<Obligation>& obligations) {
    std::vector<const vir::Expr*> sites;
    collect_calls(expression, contracts, sites);
    for (const auto* site : sites) {
        if (bindings.contains(site->id.value)) {
            continue;
        }
        const auto& call_expression = std::get<vir::Call>(site->node);
        const auto& callee = program.contracts[established.at(call_expression.callee.usr)];
        if (call_expression.arguments.size() != callee.parameters.size()) {
            return std::unexpected(
                Failure{"call argument count differs from the contract", site->provenance.range.begin, {}});
        }
        const std::size_t prefix = path.calls.size();
        CallVerification call;
        call.callee = callee.function;
        call.callee_name = call_expression.callee_name;
        call.result = callee.result;
        call.conditions = path.conditions.size();
        std::vector<kernel::Term> abstract_arguments;
        for (const auto& argument : call_expression.arguments) {
            auto actual = lower_value(argument, definitions, plan.parameters.size(), nullptr, &versions);
            auto abstract =
                lower_value(argument, pure_definitions, plan.parameters.size() + prefix, &bindings, &versions);
            if (!actual || !abstract) {
                return std::unexpected(!actual ? actual.error() : abstract.error());
            }
            call.arguments.push_back(std::move(*actual));
            abstract_arguments.push_back(std::move(*abstract));
        }
        call.value = kernel::Term::call(definitions.at(call_expression.callee.usr), call.arguments);
        for (std::size_t index = 0; index < callee.preconditions.size(); ++index) {
            const kernel::Proposition& precondition = callee.preconditions[index];
            CallPrecondition required;
            required.reasoning_goal = close(plan, path, prefix, call.conditions, true,
                                            specialize(precondition, callee.parameters, abstract_arguments));
            required.obligation = program.obligations.size() + obligations.size();
            obligations.push_back(obligation_for(program, path, Origin::CallPrecondition,
                                                 function.qualified_name + " -> " + call_expression.callee_name,
                                                 site->provenance.range,
                                                 close(plan, path, 0, call.conditions, false,
                                                       specialize(precondition, callee.parameters, call.arguments)),
                                                 required.reasoning_goal));
            obligations.back().explanation = precondition_written(callee, index);
            call.preconditions.push_back(std::move(required));
        }
        for (auto& argument : abstract_arguments)
            argument = kernel::shift(argument, 1);
        // A call this route states writes nothing it is passed. A callee whose
        // postcondition reads entry values may write one, so its call is
        // supposed only where the conditions walk makes it, with the values
        // the arguments held before it.
        if (callee.entry_values) {
            return std::unexpected(Failure{"a call whose contract states entry values is supposed where the path "
                                           "makes it",
                                           site->provenance.range.begin,
                                           {}});
        }
        call.postcondition =
            postcondition_at(callee, {}, std::move(abstract_arguments), kernel::Term::variable(kernel::VarIndex{0}));
        path.calls.push_back(std::move(call));
        bindings.emplace(site->id.value, plan.parameters.size() + prefix);
    }
    return {};
}

} // namespace

namespace contracts {

// The contract itself: its types, postcondition and precondition, lowered
// from the specification expressions alone.
//
// The leaves of `assembled`, a `vir::Aggregate` of parameter reads at type
// `domain`, by the projection path that reaches each, as terms with `scope`
// binders outside them and `count` parameters outermost. Each must stand for
// the member at its position, with that member's type.
std::expected<void, Failure> leaf_terms(const vir::Expr& assembled, const kernel::Type& domain, std::size_t count,
                                        std::size_t scope, std::vector<std::uint32_t>& path,
                                        std::map<std::vector<std::uint32_t>, kernel::Term>& leaves) {
    const source::SourceLocation& location = assembled.provenance.range.begin;
    const auto* aggregate = std::get_if<vir::Aggregate>(&assembled.node);
    const auto* value = std::get_if<kernel::ValueType>(&domain.node);
    if (aggregate == nullptr || value == nullptr || aggregate->operands.size() != value->projections.size()) {
        return std::unexpected(
            Failure{"a member of the implicit object is not stated member by member at its type", location, {}});
    }
    for (std::size_t index = 0; index < aggregate->operands.size(); ++index) {
        const vir::Expr& member = aggregate->operands[index];
        const std::optional<kernel::Type> type = core_type(member.type);
        if (!type.has_value() || !(*type == value->projections[index])) {
            return std::unexpected(
                Failure{"a member of the implicit object is stated with another type than the member it stands for",
                        location,
                        {}});
        }
        path.push_back(static_cast<std::uint32_t>(index));
        if (std::holds_alternative<vir::Aggregate>(member.node)) {
            if (auto nested = leaf_terms(member, *type, count, scope, path, leaves); !nested) {
                return nested;
            }
        } else {
            const auto* parameter = std::get_if<vir::ParameterRef>(&member.node);
            if (parameter == nullptr || parameter->parameter >= count || type->is_value()) {
                return std::unexpected(Failure{
                    "a member of the implicit object is not stated from the parameters its leaves are", location, {}});
            }
            leaves.emplace(path, kernel::Term::variable(kernel::parameter_reference(scope, parameter->parameter)));
        }
        path.pop_back();
    }
    return {};
}

// `term`, under `depth` binders inside the one that stands for an assembled
// member, with each projection path out of that binder replaced by the leaf it
// reaches; nothing where the member is read any other way.
std::optional<kernel::Term> through_leaves(const kernel::Term& term, std::uint32_t depth,
                                           const std::map<std::vector<std::uint32_t>, kernel::Term>& leaves) {
    if (const auto* variable = std::get_if<kernel::Var>(&term.node)) {
        return variable->index.value == depth ? std::nullopt : std::optional<kernel::Term>(term);
    }
    if (std::holds_alternative<kernel::Projection>(term.node)) {
        std::vector<std::uint32_t> path;
        const kernel::Term* reached = &term;
        while (const auto* projection = std::get_if<kernel::Projection>(&reached->node)) {
            if (projection->arguments.size() != 1) {
                return std::nullopt;
            }
            path.insert(path.begin(), projection->index);
            reached = &projection->arguments.front();
        }
        if (const auto* variable = std::get_if<kernel::Var>(&reached->node);
            variable != nullptr && variable->index.value == depth) {
            const auto leaf = leaves.find(path);
            if (leaf == leaves.end()) {
                return std::nullopt;
            }
            return kernel::shift(leaf->second, depth + 1);
        }
    }
    kernel::Term rewritten = term;
    bool stated = true;
    std::visit(
        [&](auto& node) {
            if constexpr (requires { node.arguments; }) {
                for (kernel::Term& argument : node.arguments) {
                    std::optional<kernel::Term> inner = through_leaves(argument, depth, leaves);
                    if (!inner.has_value()) {
                        stated = false;
                        return;
                    }
                    argument = std::move(*inner);
                }
            }
        },
        rewritten.node);
    return stated ? std::optional<kernel::Term>(std::move(rewritten)) : std::nullopt;
}

std::optional<kernel::Proposition> through_leaves(const kernel::Proposition& proposition, std::uint32_t depth,
                                                  const std::map<std::vector<std::uint32_t>, kernel::Term>& leaves) {
    return std::visit(
        [&](const auto& node) -> std::optional<kernel::Proposition> {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, kernel::Eq>) {
                auto lhs = through_leaves(node.lhs, depth, leaves);
                auto rhs = through_leaves(node.rhs, depth, leaves);
                if (!lhs || !rhs) {
                    return std::nullopt;
                }
                return kernel::Proposition::equality(node.type, std::move(*lhs), std::move(*rhs));
            } else if constexpr (std::is_same_v<Node, kernel::Forall> || std::is_same_v<Node, kernel::Exists>) {
                auto body = through_leaves(*node.body, depth + 1, leaves);
                if (!body) {
                    return std::nullopt;
                }
                return std::is_same_v<Node, kernel::Forall>
                           ? kernel::Proposition::for_all(node.binder, std::move(*body))
                           : kernel::Proposition::exists(node.binder, std::move(*body));
            } else if constexpr (std::is_same_v<Node, kernel::Implies>) {
                auto premise = through_leaves(*node.premise, depth, leaves);
                auto conclusion = through_leaves(*node.conclusion, depth, leaves);
                if (!premise || !conclusion) {
                    return std::nullopt;
                }
                return kernel::Proposition::implication(std::move(*premise), std::move(*conclusion));
            } else if constexpr (std::is_same_v<Node, kernel::And> || std::is_same_v<Node, kernel::Or>) {
                auto left = through_leaves(*node.left, depth, leaves);
                auto right = through_leaves(*node.right, depth, leaves);
                if (!left || !right) {
                    return std::nullopt;
                }
                return std::is_same_v<Node, kernel::And>
                           ? kernel::Proposition::conjunction(std::move(*left), std::move(*right))
                           : kernel::Proposition::disjunction(std::move(*left), std::move(*right));
            } else {
                return proposition;
            }
        },
        proposition.node);
}

// That `premise`, a member of the implicit object assembled from the leaves
// among `count` parameters, satisfies the refinement its type states of the
// whole, with `scope` binders outside it, the parameters outermost. The formal
// core has no struct constructor, so no term is the member: its membership is
// stated of a binder standing for it, then each projection path out of that
// binder is replaced by the leaf parameter it reaches, which is the member's
// value there (TRUST.md TCB-AGGREGATE-001, TCB-AGGREGATE-006). A refinement
// that reads the member other than through its members is refused.
std::expected<kernel::Proposition, Failure> object_membership(const Program& program, const vir::Expr& premise,
                                                              std::size_t count, std::size_t scope) {
    const source::SourceLocation& location = premise.provenance.range.begin;
    const std::optional<kernel::Type> type = core_type(premise.type);
    if (!type.has_value() || !type->is_value()) {
        return std::unexpected(
            Failure{"a member of the implicit object is not stated as a struct value", location, {}});
    }
    std::vector<std::uint32_t> path;
    std::map<std::vector<std::uint32_t>, kernel::Term> leaves;
    if (auto stated = leaf_terms(premise, *type, count, scope, path, leaves); !stated) {
        return std::unexpected(stated.error());
    }
    auto member = membership(program, premise.type, kernel::Term::variable(kernel::VarIndex{0}));
    if (!member) {
        return std::unexpected(member.error());
    }
    if (!member->has_value()) {
        return std::unexpected(
            Failure{"a member of the implicit object stated as refined states no refinement", location, {}});
    }
    std::optional<kernel::Proposition> stated = through_leaves(**member, 0, leaves);
    if (!stated.has_value()) {
        return std::unexpected(Failure{"the refinement '" +
                                           (premise.type.refinements.empty() ? std::string("of a member")
                                                                             : premise.type.refinements.front().name) +
                                           "' of a member of the implicit object reads the member other than "
                                           "through its members, which is not stated of the leaves it is held as",
                                       location,
                                       {}});
    }
    // The binder no longer occurs: instantiating it only closes the gap it
    // leaves among the variables outside it.
    return kernel::instantiate(*stated, kernel::Term::variable(kernel::VarIndex{0}));
}

std::expected<void, Failure> state_contract(const vir::Function& function, const DefinitionMap& pure_definitions,
                                            const Program& program, ContractVerification& plan) {
    plan.function = function.id;
    plan.name = function.qualified_name;
    plan.symbol = function.symbol.usr;
    plan.library_models = function.library_models;
    plan.floating = mentions_floating(function);
    if (!function.contract.has_value()) {
        return std::unexpected(Failure{"the function states no contract", function.range.begin, {}});
    }
    const auto result = core_type(function.result);
    if (!result.has_value()) {
        return std::unexpected(Failure{"the result type is not modeled", function.range.begin, {}});
    }
    plan.result = *result;
    for (const auto& parameter : function.parameters) {
        const auto type = core_type(parameter.type);
        if (!type.has_value()) {
            return std::unexpected(Failure{"a parameter type is not modeled", function.range.begin, {}});
        }
        plan.parameters.push_back(*type);
    }
    const auto& contract = *function.contract;
    // `old(e)` reads the parameters' entry values (SPEC.md 11.4). Where the
    // function receives storage by reference, the postcondition is stated over
    // the entry values too, also where it receives it `const`: a write through
    // a pointer, a view or unsafe code may reach it (VERIFIED-039). Where it
    // receives none, every entry value is the value the call leaves, and
    // `old(e)` is `e` (entry_values.cpp).
    const vir::Expr* ensured = &contract.postcondition;
    std::optional<vir::Expr> scoped;
    if (states_entry_values(contract.postcondition)) {
        plan.entry_values = std::ranges::any_of(function.parameters, [](const vir::Parameter& parameter) {
            return source::aliases_storage(parameter.passing);
        });
        auto rewritten = entry_scoped(contract.postcondition, plan.parameters.size(), plan.entry_values);
        if (!rewritten) {
            return std::unexpected(rewritten.error());
        }
        scoped = std::move(*rewritten);
        ensured = &*scoped;
    }
    const std::size_t scope = (plan.entry_values ? 2 * plan.parameters.size() : plan.parameters.size()) + 1;
    // A characterized application is stated by a binder of the clause, and
    // what is conjoined to it below stands inside those binders (SPEC.md
    // SPECEXPR-006).
    auto post = lower_clause(*ensured, program, pure_definitions, scope);
    if (!post) {
        return std::unexpected(post.error());
    }
    plan.postcondition = std::move(post->proposition);
    plan.postcondition_applications = std::move(post->applications);

    // A refined result is part of what the function guarantees, so it is stated
    // with the postcondition and proven on every path that returns (SPEC.md
    // 17.2). The value is the innermost variable here, as `result` is.
    const auto result_membership = membership(program, function.result, kernel::Term::variable(kernel::VarIndex{0}));
    if (!result_membership) {
        return std::unexpected(result_membership.error());
    }
    if (result_membership->has_value()) {
        plan.postcondition = conjoined(plan.postcondition, plan.postcondition_applications, **result_membership);
    }

    for (const auto& precondition : contract.preconditions) {
        auto pre = lower_clause(precondition, program, pure_definitions, plan.parameters.size());
        if (!pre) {
            return std::unexpected(pre.error());
        }
        plan.preconditions.push_back(std::move(pre->proposition));
        plan.precondition_applications.push_back(std::move(pre->applications));
        plan.precondition_locations.push_back(precondition.provenance.range.begin);
    }

    // A refined parameter is known to satisfy its predicate inside the body: the
    // caller proved it where the value entered the type, so here it is supposed
    // rather than proven again (SPEC.md 17.3). The author does not restate it.
    // The members a constructor constructs hold no value when it is entered:
    // nothing is supposed of them there, and a caller owes nothing of them
    // (SPEC.md CONTRACT-011, REFINEOBL-007).
    for (std::size_t index = function.constructed.value_or(0); index < function.parameters.size(); ++index) {
        const auto refined =
            membership(program, function.parameters[index].type,
                       kernel::Term::variable(kernel::parameter_reference(plan.parameters.size(), index)));
        if (!refined) {
            return std::unexpected(refined.error());
        }
        if (refined->has_value()) {
            plan.preconditions.push_back(**refined);
            plan.precondition_applications.emplace_back();
        }
    }
    // A member of the implicit object whose type states a refinement of the
    // whole is valid where the function is entered and where it returns, as a
    // refined leaf is: supposed by the body and owed by every caller at entry,
    // owed at every normal return and supposed by every caller after it. A
    // constructor's object holds no value at entry, so its members' validity
    // is owed at its return only (SPEC.md REFINE-055, REFINEOBL-007).
    for (const vir::Expr& premise : function.object_premises) {
        if (!function.constructed.has_value()) {
            auto entry = object_membership(program, premise, plan.parameters.size(), plan.parameters.size());
            if (!entry) {
                return std::unexpected(entry.error());
            }
            plan.preconditions.push_back(std::move(*entry));
            plan.precondition_applications.emplace_back();
        }
        auto left = object_membership(program, premise, plan.parameters.size(), plan.parameters.size() + 1);
        if (!left) {
            return std::unexpected(left.error());
        }
        plan.postcondition = conjoined(plan.postcondition, plan.postcondition_applications, std::move(*left));
    }
    plan.owed_at_return = plan.postcondition;
    for (std::size_t index = 0; index < function.parameters.size(); ++index) {
        if (!source::aliases_storage(function.parameters[index].passing))
            continue;
        auto required =
            membership(program, function.parameters[index].type,
                       kernel::Term::variable(kernel::parameter_reference(plan.parameters.size() + 1, index)));
        if (!required)
            return std::unexpected(required.error());
        if (*required)
            plan.postcondition = conjoined(plan.postcondition, plan.postcondition_applications, **required);
    }
    // A measure is a function of the parameters alone, defined for every
    // argument, and each component ranges over a well-founded domain (SPEC.md
    // TERMINATION-005, 22.5).
    for (const vir::Expr& measure : contract.measures) {
        if (auto domain = measure_domain(measure, "a function measure"); !domain) {
            return std::unexpected(domain.error());
        }
        if (auto lowered = lower_value(measure, pure_definitions, plan.parameters.size(), nullptr, nullptr, nullptr,
                                       &program.guarded);
            !lowered) {
            return std::unexpected(lowered.error());
        }
    }
    // What the contract states, identified the same way in every unit, so an
    // interface can record it and another unit's declaration be compared with
    // it (SPEC.md TUBOUND-004). Only a function with external linkage is one entity
    // across units; any other is a different function in each, however alike
    // its identity is spelled. A statement that cannot be identified is not an
    // error here: the contract is still verified, and simply cannot cross.
    if (function.external_linkage) {
        if (auto statement = state_statement(function, plan, program.context, pure_definitions, &program.guarded)) {
            plan.statement = statement->identity;
            plan.description = std::move(statement->description);
        }
        if (auto crossing = state_statement(function, plan, program.context, pure_definitions, &program.guarded,
                                            Measures::Requested)) {
            plan.interface_statement = crossing->identity;
        }
    }
    return {};
}

std::expected<ContractVerification, Failure> build(const vir::Function& function, const Contracts& contracts,
                                                   const DefinitionMap& pure_definitions, DefinitionMap& definitions,
                                                   const std::map<std::string, std::size_t>& established,
                                                   Program& program) {
    ContractVerification plan;
    if (auto stated = state_contract(function, pure_definitions, program, plan); !stated) {
        return std::unexpected(stated.error());
    }
    if (!function.contract.has_value()) {
        return std::unexpected(Failure{"the function states no contract", function.range.begin, {}});
    }
    if (!function.returned_value.has_value()) {
        return std::unexpected(Failure{"the function has no return tree", function.range.begin, {}});
    }
    const auto& contract = *function.contract;
    // A body this route states writes nothing, and has no post-state to read
    // an entry value against: a contract stating one is proven by the
    // conditions walk alone.
    if (plan.entry_values) {
        return std::unexpected(
            Failure{"a contract stating entry values is proven where the function returns its post-state",
                    function.range.begin,
                    {}});
    }
    auto returned = lower_value(*function.returned_value, definitions, plan.parameters.size());
    if (!returned) {
        return std::unexpected(returned.error());
    }
    plan.returned_value = std::move(*returned);

    if (!definitions.contains(function.symbol.usr)) {
        kernel::Definition definition;
        definition.id = kernel::DefId{static_cast<std::uint32_t>(program.context.definition_count())};
        definition.name = function.qualified_name;
        definition.parameters = plan.parameters;
        definition.result = plan.result;
        definition.body = plan.returned_value;
        const auto id = definition.id;
        if (auto admitted = program.context.define(std::move(definition)); !admitted) {
            return std::unexpected(Failure{admitted.error().detail, function.range.begin, {}});
        }
        definitions.emplace(function.symbol.usr, id);
    }
    std::vector<kernel::Term> own_arguments;
    own_arguments.reserve(plan.parameters.size());
    for (std::size_t index = 0; index < plan.parameters.size(); ++index) {
        own_arguments.push_back(kernel::Term::variable(kernel::parameter_reference(plan.parameters.size(), index)));
    }
    plan.named_value = kernel::Term::call(definitions.at(function.symbol.usr), own_arguments);
    plan.theorem = close(plan, {}, 0, 0, false, kernel::instantiate(plan.postcondition, plan.named_value));

    std::vector<Route> leaves;
    if (!routes(*function.returned_value, {}, leaves)) {
        return std::unexpected(
            Failure{"malformed return tree or more than 128 return paths", function.range.begin, {}});
    }
    std::vector<Obligation> obligations;
    for (const auto& leaf : leaves) {
        ReturnPath path;
        CallBindings bindings;
        VersionBindings versions;
        const auto refused = [](const Step& step) {
            return step.binding == nullptr && !step.positive;
        };
        auto refusals = std::ranges::count_if(leaf.steps, refused);
        for (const auto& step : leaf.steps) {
            auto calls = append_calls(*step.value, function, contracts, plan, path, bindings, versions,
                                      pure_definitions, definitions, established, program, obligations);
            if (!calls)
                return std::unexpected(calls.error());
            if (step.binding != nullptr) {
                // A value entering a refinement type must be shown to satisfy its
                // predicate, where it enters it and under what the path supposes
                // there (SPEC.md 17.2). Nothing is assumed from the declaration.
                if (step.binding->declared.is_refined()) {
                    auto actual = lower_value(*step.value, definitions, plan.parameters.size(), nullptr, &versions);
                    auto abstract = lower_value(*step.value, pure_definitions,
                                                plan.parameters.size() + path.calls.size(), &bindings, &versions);
                    if (!actual || !abstract) {
                        return std::unexpected(!actual ? actual.error() : abstract.error());
                    }
                    const auto required = membership(program, step.binding->declared, *actual);
                    const auto reasoning = membership(program, step.binding->declared, *abstract);
                    if (!required || !reasoning) {
                        return std::unexpected(!required ? required.error() : reasoning.error());
                    }
                    if (required->has_value() && reasoning->has_value()) {
                        obligations.push_back(obligation_for(
                            program, path, Origin::RefinementIntroduction,
                            function.qualified_name + " -> " + refinement_label(step.binding->declared),
                            step.value->provenance.range,
                            close(plan, path, 0, path.conditions.size(), false, **required),
                            close(plan, path, path.calls.size(), path.conditions.size(), true, **reasoning)));
                    }
                }
                if (!versions.emplace(step.binding->version, step.value).second) {
                    return std::unexpected(Failure{"malformed local version", step.value->provenance.range.begin, {}});
                }
                continue;
            }
            auto actual = lower_value(*step.value, definitions, plan.parameters.size(), nullptr, &versions);
            auto abstract = lower_value(*step.value, pure_definitions, plan.parameters.size() + path.calls.size(),
                                        &bindings, &versions);
            if (!actual || !abstract)
                return std::unexpected(!actual ? actual.error() : abstract.error());
            path.conditions.push_back(PathCondition{kernel::predicate(*actual, step.positive),
                                                    kernel::predicate(*abstract, step.positive), path.calls.size()});
            // The first path beneath a condition refuses neither it nor a later
            // one. It records the local the condition decides, open in what the
            // function returns once the local is bound.
            refusals -= refused(step) ? 1 : 0;
            if (step.decided != nullptr && step.positive && refusals == 0) {
                const OpaqueBindings open{{step.decided->version, plan.parameters.size()}};
                auto selection =
                    lower_value(*step.conditional, definitions, plan.parameters.size(), nullptr, &versions);
                auto rest = lower_value(step.decided->operands[1], definitions, plan.parameters.size() + 1, nullptr,
                                        &versions, &open);
                if (!selection || !rest)
                    return std::unexpected(!selection ? selection.error() : rest.error());
                path.conditions.back().local = DecidedLocal{std::move(*selection), std::move(*rest)};
            }
        }
        auto calls = append_calls(*leaf.returned, function, contracts, plan, path, bindings, versions, pure_definitions,
                                  definitions, established, program, obligations);
        if (!calls)
            return std::unexpected(calls.error());
        auto actual_return = lower_value(*leaf.returned, definitions, plan.parameters.size(), nullptr, &versions);
        auto abstract_return = lower_value(*leaf.returned, pure_definitions, plan.parameters.size() + path.calls.size(),
                                           &bindings, &versions);
        if (!actual_return || !abstract_return) {
            return std::unexpected(!actual_return ? actual_return.error() : abstract_return.error());
        }
        path.returned_value = std::move(*actual_return);
        const auto abstract_post = kernel::shift(plan.postcondition, static_cast<std::uint32_t>(path.calls.size()), 1);
        path.reasoning_goal = close(plan, path, path.calls.size(), path.conditions.size(), true, abstract_post,
                                    Assignment{*abstract_return});
        path.obligation = program.obligations.size() + obligations.size();
        obligations.push_back(obligation_for(
            program, path, leaves.size() == 1 ? Origin::FunctionContract : Origin::ReturnPath,
            function.qualified_name + (leaves.size() == 1 ? "" : " path " + std::to_string(plan.paths.size() + 1)),
            leaf.returned->provenance.range,
            close(plan, path, 0, path.conditions.size(), false, plan.postcondition, Assignment{path.returned_value}),
            path.reasoning_goal));
        plan.paths.push_back(std::move(path));
    }
    plan.obligation = plan.paths.front().obligation;
    if (leaves.size() > 1) {
        plan.obligation = program.obligations.size() + obligations.size();
        auto goal = close(plan, {}, 0, 0, false, kernel::instantiate(plan.postcondition, plan.returned_value));
        auto obligation =
            obligation_for(program, {}, Origin::FunctionContract, function.qualified_name, contract.range, goal, goal);
        source::Hasher hasher;
        hasher.update_field("verified-paths-v1");
        hasher.update_field(obligation.id.digest.to_short_hex(64));
        for (const auto& dependency : obligations)
            hasher.update_field(dependency.id.digest.to_short_hex(64));
        obligation.id = ObligationId{hasher.finish()};
        obligations.push_back(std::move(obligation));
    }
    // Every goal above is closed over the function's parameters, outermost
    // first, and nothing else ahead of them.
    for (auto& obligation : obligations) {
        for (const auto& parameter : function.parameters) {
            obligation.binder_names.push_back(parameter.name);
        }
        program.obligations.push_back(std::move(obligation));
    }
    return plan;
}

} // namespace contracts

namespace {

// The conditions of a contract already stated in `plan`, pushed into the
// program. Returns the contract's content identity, which a recursion group
// assigns only once every member is built, since until then its members' calls
// are identified by what their contracts state.
std::expected<source::Digest, Failure> fill_conditions(const vir::Function& function, ContractVerification& plan,
                                                       const Contracts& contracts,
                                                       const DefinitionMap& pure_definitions,
                                                       const std::map<std::string, std::size_t>& established,
                                                       Program& program) {
    Conditions generated(function, plan, contracts, pure_definitions, established, program, plan.recursion);
    if (auto run = generated.run(); !run) {
        return std::unexpected(run.error());
    }
    // A contract proven of nothing is not proven. `ensures` describes normal
    // return only (SPEC.md 33), so a body none of whose paths returns
    // normally owes it nowhere, and is refused unless what it evaluates owes
    // something of its own.
    if (generated.obligations.empty()) {
        return std::unexpected(Failure{generated.returning_paths == 0
                                           ? "no path of this body returns normally and nothing it evaluates owes an "
                                             "obligation, so its contract would be claimed with nothing proven of it"
                                           : "the body produced no obligation",
                                       function.range.begin,
                                       {}});
    }
    source::Hasher hasher;
    hasher.update_field("partial-contract-v1");
    hasher.update_field(function.qualified_name);
    for (const Obligation& obligation : generated.obligations) {
        hasher.update_field(obligation.id.digest.to_short_hex(64));
    }
    plan.conditions = std::move(generated.conditions);
    plan.unsafe_regions = std::move(generated.unsafe_regions);
    plan.memory_uses = std::move(generated.memory_uses);
    for (const auto& use : plan.memory_uses) {
        hasher.update_field("trusted-memory-use-v1");
        hasher.update_field(use.identity.to_hex());
        hasher.update_field(use.request);
        hasher.update_field(source::describe(use.location));
    }
    plan.unmeasured_loops = std::move(generated.unmeasured_loops);
    plan.validations = std::move(generated.validations);
    plan.returns = generated.returning_paths != 0;
    for (Obligation& obligation : generated.obligations) {
        program.obligations.push_back(std::move(obligation));
    }
    std::ranges::move(generated.claims, std::back_inserter(program.path_claims));
    return hasher.finish();
}

} // namespace

namespace contracts {

std::expected<ContractVerification, Failure> build_partial(const vir::Function& function, const Contracts& contracts,
                                                           const DefinitionMap& pure_definitions,
                                                           const std::map<std::string, std::size_t>& established,
                                                           Program& program) {
    ContractVerification plan;
    if (auto stated = state_contract(function, pure_definitions, program, plan); !stated) {
        return std::unexpected(stated.error());
    }
    plan.partial = true;
    auto identity = fill_conditions(function, plan, contracts, pure_definitions, established, program);
    if (!identity) {
        return std::unexpected(identity.error());
    }
    plan.identity = *identity;
    return plan;
}

} // namespace contracts

namespace {

// What a recursive contract states, identified before its body is: its
// preconditions, its postcondition and its measure. A call within the group
// rests on exactly that, the induction hypothesis, so it is what such a call's
// obligation is identified by.
source::Digest statement_identity(const vir::Function& function, const ContractVerification& plan) {
    source::Hasher hasher;
    hasher.update_field("recursive-contract-statement-v1");
    hasher.update_field(function.qualified_name);
    for (const kernel::Proposition& precondition : plan.preconditions) {
        hasher.update_field(kernel::describe(precondition));
    }
    hasher.update_field(kernel::describe(plan.postcondition));
    if (function.contract.has_value()) {
        for (const vir::Expr& measure : function.contract->measures) {
            hasher.update_field(vir::describe(measure));
        }
    }
    return hasher.finish();
}

} // namespace

namespace contracts {

// A recursion group: functions that call each other, verified together
// (SPEC.md TERMINATION-007). Every member's contract is stated and reserved
// first, so a call within the group finds the contract it supposes; then each
// body's conditions are generated, a call within the group owing a smaller
// measure. If any member cannot be stated or built, none is: a member's proof
// supposes the others', so what was generated for the group is withdrawn.
std::expected<void, std::pair<const vir::Function*, Failure>> build_group(
    const std::vector<const vir::Function*>& members, const Contracts& contracts, const DefinitionMap& pure_definitions,
    std::map<std::string, std::size_t>& established, Program& program) {
    const std::size_t first_contract = program.contracts.size();
    const std::size_t first_obligation = program.obligations.size();
    const std::size_t first_claim = program.path_claims.size();
    const auto withdraw = [&] {
        program.contracts.erase(program.contracts.begin() + static_cast<std::ptrdiff_t>(first_contract),
                                program.contracts.end());
        program.obligations.erase(program.obligations.begin() + static_cast<std::ptrdiff_t>(first_obligation),
                                  program.obligations.end());
        program.path_claims.erase(program.path_claims.begin() + static_cast<std::ptrdiff_t>(first_claim),
                                  program.path_claims.end());
        for (const vir::Function* member : members) {
            established.erase(member->symbol.usr);
        }
    };
    std::vector<std::size_t> group;
    for (const vir::Function* member : members) {
        ContractVerification plan;
        if (auto stated = state_contract(*member, pure_definitions, program, plan); !stated) {
            withdraw();
            return std::unexpected(std::pair{member, stated.error()});
        }
        plan.partial = true;
        plan.identity = statement_identity(*member, plan);
        group.push_back(program.contracts.size());
        established.emplace(member->symbol.usr, program.contracts.size());
        program.contracts.push_back(std::move(plan));
    }
    for (const std::size_t index : group) {
        program.contracts[index].recursion = group;
    }
    std::vector<source::Digest> identities;
    for (std::size_t position = 0; position < members.size(); ++position) {
        auto identity = fill_conditions(*members[position], program.contracts[group[position]], contracts,
                                        pure_definitions, established, program);
        if (!identity) {
            withdraw();
            return std::unexpected(std::pair{members[position], identity.error()});
        }
        identities.push_back(*identity);
    }
    for (std::size_t position = 0; position < members.size(); ++position) {
        program.contracts[group[position]].identity = identities[position];
    }
    // The recursive group must discharge substitution and ranking conditions
    // too. In particular a reserved recursion hypothesis is not evidence that
    // its override is substitutable. Commit the group only after all such
    // obligations have been generated, with the same rollback on failure.
    for (std::size_t position = 0; position < members.size(); ++position) {
        if (auto checked = check_overrides(*members[position], program.contracts[group[position]], contracts,
                                           pure_definitions, program);
            !checked) {
            withdraw();
            return std::unexpected(std::pair{members[position], checked.error()});
        }
    }
    return {};
}

} // namespace contracts

} // namespace cppl::obligations::detail
