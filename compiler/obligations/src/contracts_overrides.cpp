// What makes a call through a virtual function sound: each override's
// contract checked against the contract of each function it overrides
// (SPEC.md CONTRACT-014, CLASS-006, CLASS-016).

#include "contracts_conditions.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/storage.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "lowering.hpp"
#include "walks.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <iterator>
#include <ranges>
#include <string>
#include <utility>
#include <vector>

namespace cppl::obligations::detail::contracts {

namespace {

// One substitution obligation, identified by what it states and by the two
// functions it compares, and named after the override, with the function it
// overrides first among its explanation for the diagnostic to name.
Obligation substitution(const Program& program, Origin origin, const vir::Function& function, const vir::Function& base,
                        const source::SourceRange& range, kernel::Proposition goal, std::string reason) {
    Obligation obligation;
    obligation.origin = origin;
    obligation.subject = function.qualified_name;
    obligation.range = range;
    obligation.goal = std::move(goal);
    obligation.explanation = {base.qualified_name, std::move(reason)};
    source::Hasher hasher;
    hasher.update_field("override-substitution-v1");
    hasher.update_field(base.symbol.usr);
    hasher.update_field(identify_goal(program.context, obligation.subject, obligation.goal).digest.to_short_hex(64));
    obligation.id = ObligationId{hasher.finish()};
    return obligation;
}

// The obligations checking `function` against `base`, one function it
// overrides, whose contract `stated` states. Each is closed over the
// override's own parameters, the base's restated at the override's: the
// written parameters correspond one to one, after the override's implicit
// object, which the base's contract cannot read, since its class has no data
// members (SPEC.md CLASS-008).
std::expected<std::vector<Obligation>, Failure> against(const vir::Function& function, const ContractVerification& plan,
                                                        const vir::Function& base, const ContractVerification& stated,
                                                        const Program& program) {
    const auto refuse = [&](const std::string& reason) {
        return std::unexpected(Failure{"its contract is not checked against that of '" + base.qualified_name +
                                           "', which it overrides: " + reason,
                                       function.range.begin,
                                       {}});
    };
    if (!function.dispatch.has_value() || !base.dispatch.has_value()) {
        return refuse("the two are not both virtual functions");
    }
    if (base.dispatch->receiver != 0) {
        return refuse("the overridden function reads members of its object, which the override's object need not "
                      "have where it stores them");
    }
    const std::size_t object = function.dispatch->receiver;
    const std::size_t count = plan.parameters.size();
    if (object > count || count - object != stated.parameters.size() || function.parameters.size() != count ||
        base.parameters.size() != stated.parameters.size() || !(plan.result == stated.result)) {
        return refuse("their parameters and results do not correspond");
    }
    // A refined member of the override's object is supposed valid by its
    // body, and a call through the base establishes nothing of it.
    for (std::size_t index = 0; index < object; ++index) {
        auto refined = membership(program, function.parameters[index].type,
                                  kernel::Term::variable(kernel::parameter_reference(count, index)));
        if (!refined) {
            return std::unexpected(refined.error());
        }
        if (refined->has_value()) {
            return refuse("its object has refined member '" + function.parameters[index].name +
                          "', whose refinement a call through the overridden function does not establish");
        }
    }
    if (!function.object_premises.empty()) {
        const vir::Type& refined = function.object_premises.front().type;
        return refuse("its object has a member of type '" +
                      (refined.refinements.empty() ? std::string("a refinement") : refined.refinements.front().name) +
                      "', whose refinement of the whole a call through the overridden function does not establish");
    }
    for (std::size_t index = 0; index < stated.parameters.size(); ++index) {
        if (!(plan.parameters[object + index] == stated.parameters[index]) ||
            function.parameters[object + index].passing != base.parameters[index].passing) {
            return refuse("their parameters and results do not correspond");
        }
    }

    // The base's preconditions, at the override's parameters, beneath their
    // binders.
    std::vector<kernel::Term> entry;
    entry.reserve(stated.parameters.size());
    for (std::size_t index = 0; index < stated.parameters.size(); ++index) {
        entry.push_back(kernel::Term::variable(kernel::parameter_reference(count, object + index)));
    }
    std::vector<kernel::Proposition> required;
    required.reserve(stated.preconditions.size());
    for (const kernel::Proposition& precondition : stated.preconditions) {
        required.push_back(specialize(precondition, stated.parameters, entry));
    }
    const auto supposing = [&required](kernel::Proposition goal) {
        for (const kernel::Proposition& premise : std::views::reverse(required)) {
            goal = kernel::Proposition::implication(premise, std::move(goal));
        }
        return goal;
    };

    std::vector<Obligation> owed;
    // P_base -> P_override, for each precondition the override states, its
    // refined parameters' membership included: a caller through the base
    // establishes only the base's.
    for (std::size_t index = 0; index < plan.preconditions.size(); ++index) {
        const source::SourceRange range =
            function.contract.has_value() && index < function.contract->preconditions.size()
                ? function.contract->preconditions[index].provenance.range
                : function.range;
        owed.push_back(substitution(program, Origin::OverridePrecondition, function, base, range,
                                    quantify(plan.parameters, supposing(plan.preconditions[index])),
                                    "a call through '" + base.qualified_name +
                                        "' establishes its precondition only, so the override may require no "
                                        "more (SPEC.md CONTRACT-014)"));
    }

    // Under P_base, Q_override -> Q_base, at every state the call may leave:
    // a position the function may write is a fresh post-state value, any
    // other keeps its entry value, and the result is fresh.
    std::vector<std::size_t> written;
    for (std::size_t index = 0; index < count; ++index) {
        if (source::may_write(function.parameters[index].passing)) {
            written.push_back(index);
        }
    }
    const std::size_t binders = count + written.size() + 1;
    std::vector<kernel::Term> after;
    for (std::size_t index = 0; index < count; ++index) {
        const auto post = std::ranges::find(written, index);
        const std::size_t position =
            post == written.end() ? index : count + static_cast<std::size_t>(post - written.begin());
        after.push_back(kernel::Term::variable(kernel::parameter_reference(binders, position)));
    }
    const kernel::Term result = kernel::Term::variable(kernel::VarIndex{0});
    // What each parameter was entered with, which `old(...)` reads in either
    // postcondition: the outermost binders (SPEC.md 11.4).
    std::vector<kernel::Term> before;
    for (std::size_t index = 0; index < count; ++index) {
        before.push_back(kernel::Term::variable(kernel::parameter_reference(binders, index)));
    }
    const std::vector<kernel::Term> base_before(before.begin() + static_cast<std::ptrdiff_t>(object), before.end());
    std::vector<kernel::Term> base_arguments(after.begin() + static_cast<std::ptrdiff_t>(object), after.end());
    kernel::Proposition ensured = kernel::Proposition::implication(
        postcondition_at(plan, before, after, result), postcondition_at(stated, base_before, base_arguments, result));
    ensured = kernel::Proposition::for_all(plan.result, std::move(ensured));
    for (const std::size_t index : std::views::reverse(written)) {
        ensured = kernel::Proposition::for_all(plan.parameters[index], std::move(ensured));
    }
    owed.push_back(substitution(program, Origin::OverridePostcondition, function, base,
                                function.contract.has_value() ? function.contract->range : function.range,
                                quantify(plan.parameters, supposing(std::move(ensured))),
                                "a call through '" + base.qualified_name +
                                    "' supposes its postcondition, so under its precondition the override must "
                                    "guarantee it (SPEC.md CONTRACT-014)"));
    return owed;
}

} // namespace

std::expected<void, Failure> check_overrides(const vir::Function& function, ContractVerification& plan,
                                             const Contracts& contracts, const DefinitionMap& pure_definitions,
                                             Program& program) {
    if (!function.dispatch.has_value()) {
        return {};
    }
    std::vector<Obligation> owed;
    for (const vir::SymbolId& overridden : function.dispatch->overridden) {
        // A function that is not verified states no contract to keep: a call
        // through it is not verified (SPEC.md CLASS-016).
        const auto base = contracts.find(overridden.usr);
        if (base == contracts.end()) {
            continue;
        }
        ContractVerification stated;
        if (auto statement = state_contract(*base->second, pure_definitions, program, stated); !statement) {
            return std::unexpected(Failure{"the contract of '" + base->second->qualified_name +
                                               "', which it overrides, cannot be stated: " + statement.error().reason,
                                           function.range.begin,
                                           {}});
        }
        auto checked = against(function, plan, *base->second, stated, program);
        if (!checked) {
            return std::unexpected(checked.error());
        }
        std::ranges::move(*checked, std::back_inserter(owed));
    }
    if (owed.empty()) {
        return {};
    }
    source::Hasher hasher;
    hasher.update_field("overriding-contract-v1");
    hasher.update_field(plan.identity.to_short_hex(64));
    for (Obligation& obligation : owed) {
        hasher.update_field(obligation.id.digest.to_short_hex(64));
        plan.conditions.push_back(VerificationCondition{program.obligations.size(), {}});
        program.obligations.push_back(std::move(obligation));
    }
    plan.identity = hasher.finish();
    return {};
}

std::expected<ContractVerification, Failure> build_abstract(const vir::Function& function, const Contracts& contracts,
                                                            const DefinitionMap& pure_definitions, Program& program) {
    ContractVerification plan;
    if (auto stated = state_contract(function, pure_definitions, program, plan); !stated) {
        return std::unexpected(stated.error());
    }
    plan.partial = true;
    plan.abstract = true;
    source::Hasher hasher;
    hasher.update_field("abstract-contract-v1");
    hasher.update_field(function.qualified_name);
    for (const kernel::Proposition& precondition : plan.preconditions) {
        hasher.update_field(kernel::describe(precondition));
    }
    hasher.update_field(kernel::describe(plan.postcondition));
    plan.identity = hasher.finish();
    if (auto checked = check_overrides(function, plan, contracts, pure_definitions, program); !checked) {
        return std::unexpected(checked.error());
    }
    return plan;
}

} // namespace cppl::obligations::detail::contracts
