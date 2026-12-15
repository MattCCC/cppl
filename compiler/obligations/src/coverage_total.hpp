#pragma once

// Reconstruct the goals of the total-term contract path. The path routing
// and expression lowering are shared semantics: this pass never calls build,
// append_calls or the obligation emitter, and never derives its expected goal
// from the generated goal. It checks the stored route metadata as well as the
// propositions that the verifier is actually asked to establish.
#include "contracts_conditions.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "lowering.hpp"
#include "walks.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

struct TotalCoverageError {
    source::SourceLocation location;
    std::string message;
};

namespace coverage_total {

class Auditor {
  public:
    Auditor(const vir::Module& module, const Program& program, const DefinitionMap& pure)
        : program_(program),
          pure_(pure),
          full_(pure) {
        for (const auto& function : module.functions) {
            if (function.contract)
                declarations_.emplace(function.symbol.usr, &function);
        }
        for (const auto& plan : program.contracts) {
            plans_.emplace(plan.symbol, &plan);
            if (plan.partial || plan.abstract || plan.imported)
                continue;
            const auto* call = std::get_if<kernel::Call>(&plan.named_value.node);
            if (call) {
                const auto [pos, inserted] = full_.emplace(plan.symbol, call->callee);
                if (!inserted && !(pos->second == call->callee))
                    fail({}, "verified definition conflicts with the pure definition for '" + plan.name + "'");
            } else {
                fail({}, "total-term contract has no named definition: " + plan.name);
            }
        }
    }

    std::vector<TotalCoverageError> run() {
        for (const auto& plan : program_.contracts) {
            const auto declaration = declarations_.find(plan.symbol);
            if (declaration == declarations_.end()) {
                fail({}, "generated contract has no corresponding declaration: " + plan.name);
                continue;
            }
            const auto& function = *declaration->second;
            ContractVerification stated;
            // Restate the contract even for imported and abstract functions;
            // the trusted interface cannot substitute its proposition here.
            if (auto result = contracts::state_contract(function, pure_, program_, stated); !result) {
                fail(function.range.begin, "cannot independently state contract: " + result.error().reason);
                continue;
            }
            if (stated.parameters != plan.parameters || !(stated.result == plan.result) ||
                stated.preconditions != plan.preconditions || !(stated.postcondition == plan.postcondition) ||
                !(stated.owed_at_return == plan.owed_at_return) || stated.entry_values != plan.entry_values) {
                fail(function.range.begin, "generated contract differs from declaration '" + plan.name + "'");
                continue;
            }
            if (!plan.partial && !plan.abstract && !plan.imported)
                audit_body(function, plan, stated);
        }
        return std::move(errors_);
    }

  private:
    const Program& program_;
    const DefinitionMap& pure_;
    DefinitionMap full_;
    Contracts declarations_;
    std::map<std::string, const ContractVerification*> plans_;
    std::set<std::size_t> consumed_;
    std::vector<TotalCoverageError> errors_;

    void fail(const source::SourceLocation& location, std::string reason) {
        errors_.push_back({location, std::move(reason)});
    }

    bool claim(std::size_t index, Origin origin, const source::SourceRange& range, const std::string& subject,
               const kernel::Proposition& goal) {
        if (index >= program_.obligations.size()) {
            fail(range.begin, "missing obligation for '" + subject + "'");
            return false;
        }
        const auto& actual = program_.obligations[index];
        if (actual.origin != origin || actual.trusted || actual.range != range || actual.subject != subject ||
            !(actual.goal == goal)) {
            fail(range.begin, "generated obligation differs from independently restated goal: " + subject);
            return false;
        }
        if (!consumed_.insert(index).second) {
            fail(range.begin, "the same generated obligation covers multiple total-term sites: " + subject);
            return false;
        }
        return true;
    }

    // Refinement crossings in a total-term route are emitted without a path
    // index. Consume an exact matching occurrence, not merely one with the
    // same name or location. Identical goals on distinct routes each need
    // their own occurrence in the program.
    void membership_claim(const source::SourceRange& range, const std::string& subject,
                          const kernel::Proposition& goal) {
        for (std::size_t i = 0; i < program_.obligations.size(); ++i) {
            const auto& actual = program_.obligations[i];
            if (!consumed_.contains(i) && actual.origin == Origin::RefinementIntroduction && actual.range == range &&
                actual.subject == subject && actual.goal == goal) {
                claim(i, Origin::RefinementIntroduction, range, subject, goal);
                return;
            }
        }
        fail(range.begin, "missing exact refinement crossing: " + subject);
    }

    struct RouteState {
        ReturnPath path;
        CallBindings calls;
        VersionBindings versions;
    };

    std::expected<kernel::Term, Failure> actual_value(const vir::Expr& value, const ContractVerification& stated,
                                                      const RouteState& state) const {
        return lower_value(value, full_, stated.parameters.size(), nullptr, &state.versions);
    }
    std::expected<kernel::Term, Failure> abstract_value(const vir::Expr& value, const ContractVerification& stated,
                                                        const RouteState& state) const {
        return lower_value(value, pure_, stated.parameters.size() + state.path.calls.size(), &state.calls,
                           &state.versions);
    }

    bool inspect_calls(const vir::Expr& expression, const vir::Function& function, const ContractVerification& stated,
                       const ReturnPath& recorded, RouteState& state) {
        std::vector<const vir::Expr*> sites;
        collect_calls(expression, declarations_, sites);
        for (const auto* site : sites) {
            if (state.calls.contains(site->id.value))
                continue;
            const auto& expression_call = std::get<vir::Call>(site->node);
            const auto found = plans_.find(expression_call.callee.usr);
            const auto definition = full_.find(expression_call.callee.usr);
            const auto prefix = state.path.calls.size();
            const auto& range = site->provenance.range;
            if (found == plans_.end() || definition == full_.end() || prefix >= recorded.calls.size()) {
                fail(range.begin, "missing resolved call in generated total-term route");
                return false;
            }
            const auto& callee = *found->second;
            const auto& original = recorded.calls[prefix];
            if (callee.entry_values || expression_call.arguments.size() != callee.parameters.size()) {
                fail(range.begin, "invalid callee in total-term route");
                return false;
            }
            CallVerification call;
            call.callee = callee.function;
            call.callee_name = expression_call.callee_name;
            call.result = callee.result;
            call.conditions = state.path.conditions.size();
            std::vector<kernel::Term> abstract_arguments;
            for (const auto& argument : expression_call.arguments) {
                auto actual = actual_value(argument, stated, state);
                auto abstract = abstract_value(argument, stated, state);
                if (!actual || !abstract) {
                    fail(range.begin, "cannot independently restate call arguments");
                    return false;
                }
                call.arguments.push_back(std::move(*actual));
                abstract_arguments.push_back(std::move(*abstract));
            }
            call.value = kernel::Term::call(definition->second, call.arguments);
            if (original.callee != call.callee || original.callee_name != call.callee_name ||
                !(original.result == call.result) || original.conditions != call.conditions ||
                original.arguments != call.arguments || !(original.value == call.value) ||
                original.preconditions.size() != callee.preconditions.size()) {
                fail(range.begin, "generated call metadata differs from its VIR occurrence");
                return false;
            }
            const std::string subject = function.qualified_name + " -> " + call.callee_name;
            for (std::size_t i = 0; i < callee.preconditions.size(); ++i) {
                const auto& recorded_pre = original.preconditions[i];
                const auto reasoning = contracts::close(
                    stated, state.path, prefix, call.conditions, true,
                    contracts::specialize(callee.preconditions[i], callee.parameters, abstract_arguments));
                const auto goal =
                    contracts::close(stated, state.path, 0, call.conditions, false,
                                     contracts::specialize(callee.preconditions[i], callee.parameters, call.arguments));
                if (!(reasoning == recorded_pre.reasoning_goal))
                    fail(range.begin, "call reasoning proposition differs: " + subject);
                claim(recorded_pre.obligation, Origin::CallPrecondition, range, subject, goal);
            }
            for (auto& argument : abstract_arguments)
                argument = kernel::shift(argument, 1);
            call.postcondition = contracts::postcondition_at(callee, {}, std::move(abstract_arguments),
                                                             kernel::Term::variable(kernel::VarIndex{0}));
            if (!(original.postcondition == call.postcondition))
                fail(range.begin, "generated call postcondition differs: " + subject);
            state.path.calls.push_back(std::move(call));
            state.calls.emplace(site->id.value, stated.parameters.size() + prefix);
        }
        return true;
    }

    void audit_route(const vir::Function& function, const ContractVerification& stated, const contracts::Route& route,
                     const ReturnPath& recorded, std::size_t position, std::size_t count) {
        RouteState state;
        for (const auto& step : route.steps) {
            if (!inspect_calls(*step.value, function, stated, recorded, state))
                return;
            const auto& range = step.value->provenance.range;
            if (step.binding) {
                if (step.binding->declared.is_refined()) {
                    auto actual = actual_value(*step.value, stated, state);
                    auto abstract = abstract_value(*step.value, stated, state);
                    if (!actual || !abstract) {
                        fail(range.begin, "cannot restate refinement crossing");
                        return;
                    }
                    const auto required = contracts::membership(program_, step.binding->declared, *actual);
                    const auto reasoning = contracts::membership(program_, step.binding->declared, *abstract);
                    if (!required || !reasoning) {
                        fail(range.begin, "cannot restate refinement membership");
                        return;
                    }
                    if (required->has_value() != reasoning->has_value()) {
                        fail(range.begin, "refinement membership differs between route interpretations");
                        return;
                    }
                    if (*required) {
                        membership_claim(
                            range,
                            function.qualified_name + " -> " + contracts::refinement_label(step.binding->declared),
                            contracts::close(stated, state.path, 0, state.path.conditions.size(), false, **required));
                    }
                }
                if (!state.versions.emplace(step.binding->version, step.value).second) {
                    fail(range.begin, "duplicate local version in total-term route");
                    return;
                }
                continue;
            }
            auto actual = actual_value(*step.value, stated, state);
            auto abstract = abstract_value(*step.value, stated, state);
            if (!actual || !abstract) {
                fail(range.begin, "cannot restate branch condition");
                return;
            }
            const auto i = state.path.conditions.size();
            PathCondition guard{kernel::predicate(*actual, step.positive), kernel::predicate(*abstract, step.positive),
                                state.path.calls.size()};
            if (i >= recorded.conditions.size() || recorded.conditions[i].calls != guard.calls ||
                !(recorded.conditions[i].actual == guard.actual) ||
                !(recorded.conditions[i].abstract == guard.abstract))
                fail(range.begin, "generated guard differs from its VIR branch");
            state.path.conditions.push_back(std::move(guard));
        }
        if (!inspect_calls(*route.returned, function, stated, recorded, state))
            return;
        const auto& range = route.returned->provenance.range;
        if (state.path.calls.size() != recorded.calls.size() ||
            state.path.conditions.size() != recorded.conditions.size())
            fail(range.begin, "generated return route adds or omits calls or guards");
        auto actual = actual_value(*route.returned, stated, state);
        auto abstract = abstract_value(*route.returned, stated, state);
        if (!actual || !abstract) {
            fail(range.begin, "cannot restate returned value");
            return;
        }
        if (!(*actual == recorded.returned_value))
            fail(range.begin, "generated returned value differs from VIR");
        const auto abstract_post =
            kernel::shift(stated.postcondition, static_cast<std::uint32_t>(state.path.calls.size()), 1);
        const auto reasoning =
            contracts::close(stated, state.path, state.path.calls.size(), state.path.conditions.size(), true,
                             kernel::instantiate(abstract_post, *abstract));
        if (!(reasoning == recorded.reasoning_goal))
            fail(range.begin, "generated return reasoning proposition differs");
        claim(recorded.obligation, count == 1 ? Origin::FunctionContract : Origin::ReturnPath, range,
              function.qualified_name + (count == 1 ? "" : " path " + std::to_string(position + 1)),
              contracts::close(stated, state.path, 0, state.path.conditions.size(), false,
                               kernel::instantiate(stated.postcondition, *actual)));
    }

    void audit_body(const vir::Function& function, const ContractVerification& plan,
                    const ContractVerification& stated) {
        if (!function.returned_value || !function.contract) {
            fail(function.range.begin, "total-term contract has no source body");
            return;
        }
        auto body = lower_value(*function.returned_value, full_, stated.parameters.size());
        if (!body || !(*body == plan.returned_value)) {
            fail(function.range.begin, "generated total-term body differs from its VIR body");
            return;
        }
        const auto named = full_.find(function.symbol.usr);
        const auto* definition = named == full_.end() ? nullptr : program_.context.lookup(named->second);
        if (!definition || definition->parameters != stated.parameters || !(definition->result == stated.result) ||
            !(definition->body == *body)) {
            fail(function.range.begin, "named kernel definition differs from independently restated body");
            return;
        }
        std::vector<contracts::Route> routes;
        if (!contracts::routes(*function.returned_value, {}, routes) || routes.empty() ||
            routes.size() != plan.paths.size()) {
            fail(function.range.begin, "generated total-term route count differs from source");
            return;
        }
        for (std::size_t i = 0; i < routes.size(); ++i)
            audit_route(function, stated, routes[i], plan.paths[i], i, routes.size());
        if (routes.size() == 1) {
            if (plan.obligation != plan.paths.front().obligation)
                fail(function.range.begin, "single-route primary obligation differs from its return obligation");
        } else {
            const auto goal =
                contracts::close(stated, {}, 0, 0, false, kernel::instantiate(stated.postcondition, *body));
            claim(plan.obligation, Origin::FunctionContract, function.contract->range, function.qualified_name, goal);
        }
    }
};
} // namespace coverage_total

inline std::vector<TotalCoverageError> total_proposition_coverage(const vir::Module& module, const Program& program,
                                                                  const DefinitionMap& definitions) {
    return coverage_total::Auditor(module, program, definitions).run();
}
} // namespace cppl::obligations::detail
