// What makes a call through a virtual function sound: each override's
// contract checked against the contract of each function it overrides
// (SPEC.md CONTRACT-014, CLASS-006, CLASS-016).

#include "contracts_conditions.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/storage.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"
#include "definedness.hpp"
#include "exact_counts.hpp"
#include "lowering.hpp"
#include "walks.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <iterator>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail::contracts {

namespace {

// One substitution obligation, identified by what it states and by the two
// functions it compares, and named after the override, with what a failure of
// it says of the override first among its explanation for the diagnostic.
Obligation substitution(const Program& program, Origin origin, const vir::Function& function, const vir::Function& base,
                        const source::SourceRange& range, kernel::Proposition goal, std::string failure,
                        std::string reason) {
    Obligation obligation;
    obligation.origin = origin;
    obligation.subject = function.qualified_name;
    obligation.range = range;
    obligation.goal = std::move(goal);
    obligation.explanation = {std::move(failure), std::move(reason)};
    // The goal quantifies over the override's parameters outermost; beneath
    // them a postcondition's goal binds each written parameter's value after
    // the call, then the result.
    for (const auto& parameter : function.parameters)
        obligation.binder_names.push_back(parameter.name);
    if (origin == Origin::OverridePostcondition) {
        for (const auto& parameter : function.parameters)
            if (source::may_write(parameter.passing))
                obligation.binder_names.push_back(parameter.name + " (2)");
        obligation.binder_names.emplace_back("result");
    }
    source::Hasher hasher;
    hasher.update_field("override-substitution-v1");
    hasher.update_field(base.symbol.usr);
    hasher.update_field(identify_goal(program.context, obligation.subject, obligation.goal).digest.to_short_hex(64));
    obligation.id = ObligationId{hasher.finish()};
    return obligation;
}

// Whether `function` is a destructor, the one member whose own name begins with
// `~` ([class.dtor]).
bool is_destructor(const vir::Function& function) {
    const std::size_t own = function.qualified_name.rfind("::~");
    return own != std::string::npos && function.qualified_name.find("::", own + 2) == std::string::npos;
}

// CONTRACT-014, CLASS-018. A resource cannot be established by the
// propositional implication below. Match the parameter in the validated
// embedding, including the guard and extent. Unknown relations between
// counts do not establish inclusion.
bool supplies(const vir::Capability& given, const vir::Capability& required, const std::vector<std::size_t>& positions,
              std::size_t receiver) {
    const auto entry = [](const vir::Capability& grant) {
        return grant.origin == vir::CapabilityOrigin::Contract &&
               grant.place.root.kind == vir::PlaceRoot::Kind::Parameter && grant.place.root.version == 0 &&
               grant.place.path.empty() && grant.extent.size() <= 1;
    };
    const auto index = given.place.root.id;
    if (!entry(given) || !entry(required) || index < receiver || index >= positions.size() ||
        positions[index] != required.place.root.id || given.kind != required.kind ||
        (given.nullable && !required.nullable) || given.extent.size() != required.extent.size())
        return false;
    if (given.extent.empty())
        return true;
    const auto& from = given.extent.front();
    const auto& to = required.extent.front();
    if (!(from.type == to.type))
        return false;
    if (const auto* count = std::get_if<vir::ParameterRef>(&from.node)) {
        const auto* needed = std::get_if<vir::ParameterRef>(&to.node);
        return needed && count->parameter < positions.size() && positions[count->parameter] == needed->parameter;
    }
    const auto* fixed = std::get_if<vir::IntLiteral>(&from.node);
    const auto* needed = std::get_if<vir::IntLiteral>(&to.node);
    return fixed && needed && *fixed == *needed;
}

// The obligations checking `function` against `base`, one function it
// overrides, whose contract `stated` states. Each is closed over the
// override's own parameters. Base receiver leaves use the resolved subobject
// embedding; written parameters correspond one to one (SPEC.md CLASS-008).
std::expected<std::vector<Obligation>, Failure> against(const vir::Function& function, const ContractVerification& plan,
                                                        const vir::Function& base, const ContractVerification& stated,
                                                        const DefinitionMap& definitions, const Program& program) {
    const auto refuse = [&](const std::string& reason) {
        return std::unexpected(Failure{"its contract is not checked against that of '" + base.qualified_name +
                                           "', which it overrides: " + reason,
                                       function.range.begin,
                                       {}});
    };
    if (!function.dispatch.has_value() || !base.dispatch.has_value()) {
        return refuse("the two are not both virtual functions");
    }
    const std::size_t object = function.dispatch->receiver;
    const std::size_t base_object = base.dispatch->receiver;
    const std::size_t count = plan.parameters.size();
    if (object > count || base_object > stated.parameters.size() ||
        count - object != stated.parameters.size() - base_object || function.parameters.size() != count ||
        base.parameters.size() != stated.parameters.size() || !(plan.result == stated.result)) {
        return refuse("their parameters and results do not correspond");
    }
    std::vector<std::size_t> positions;
    const auto& overrides = function.dispatch->overridden;
    const auto& maps = function.dispatch->receiver_maps;
    const auto parent = std::ranges::find(overrides, base.symbol);
    if (parent == overrides.end())
        return refuse("the overridden declaration is not resolved");
    const auto slot = static_cast<std::size_t>(parent - overrides.begin());
    if (base_object != 0) {
        const auto* embedding = slot < maps.size() ? &maps[slot] : nullptr;
        if (embedding == nullptr || !embedding->has_value() || (*embedding)->size() != base_object)
            return refuse("the receiver's base subobject has no exact modeled leaf embedding");
        positions = **embedding;
    }
    std::vector<bool> reached(object, false);
    for (const std::size_t index : positions) {
        if (index >= object || reached[index])
            return refuse("the receiver's base subobject embedding is not injective");
        reached[index] = true;
    }
    // A destructor ends the lifetime of every member, so none outlives it for a
    // caller through the base to read.
    for (std::size_t index = 0; index < object && !is_destructor(function); ++index) {
        if (!reached[index] && source::may_write(function.parameters[index].passing))
            return refuse("the override may write receiver storage not covered by the base contract");
    }
    for (std::size_t index = base_object; index < stated.parameters.size(); ++index)
        positions.push_back(object + index - base_object);
    for (std::size_t index = 0; index < positions.size(); ++index) {
        const auto mapped = positions[index];
        const auto actual = function.parameters[mapped].passing;
        const auto allowed = base.parameters[index].passing;
        // Explicit parameter modes must agree. For receiver leaves the override
        // may narrow the frame (e.g. a read-only leaf), never widen it.
        const bool same_effect = actual == allowed || (index < base_object && source::aliases_storage(actual) &&
                                                       source::aliases_storage(allowed) && !source::may_write(actual) &&
                                                       source::may_write(allowed));
        if (!(plan.parameters[mapped] == stated.parameters[index]) || !same_effect) {
            return refuse("their mapped parameter types or effects do not correspond");
        }
    }
    if (!function.contract || !base.contract)
        return refuse("a virtual declaration lacks a contract");
    for (const auto& demand : function.contract->capabilities) {
        if (std::ranges::none_of(base.contract->capabilities,
                                 [&](const auto& given) { return supplies(given, demand, positions, base_object); }))
            return refuse("the base contract does not supply the override's memory capability '" +
                          vir::describe(demand) + "' (SPEC.md CONTRACT-014, CLASS-018)");
    }
    // Both plans already include their exact scalar and aggregate refinement
    // memberships. The ordinary P_base -> P_override obligations below decide
    // whether the extra predicates can actually be established.
    std::vector<kernel::Term> entry;
    entry.reserve(positions.size());
    for (const std::size_t index : positions)
        entry.push_back(kernel::Term::variable(kernel::parameter_reference(count, index)));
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
    // A recursive call through a ranked interface decreases the interface's
    // measure. The actual override must enter at a measure no greater than
    // that value. Check this in the base entry context, for every possible
    // value of additional derived leaves. An override of a ranked interface
    // states its rank whether or not it recurses (SPEC.md CLASS-021).
    if (base.contract && !base.contract->measures.empty()) {
        if (!function.contract)
            return refuse("a ranked override has no contract (SPEC.md CLASS-021)");
        const auto& original = base.contract->measures;
        const auto& overriding = function.contract->measures;
        if (overriding.empty())
            return refuse("it states no measure, and an override of a function that states 'decreases' states one "
                          "of as many components (SPEC.md CLASS-021)");
        if (original.size() != overriding.size())
            return refuse("ranked overrides must have the same number of measure components");
        const TermLowerer lower_base = [&](const vir::Expr& term) {
            return lower_value(term, definitions, stated.parameters.size(), nullptr, nullptr, nullptr,
                               &program.guarded);
        };
        const TermLowerer lower_override = [&](const vir::Expr& term) {
            return lower_value(term, definitions, count, nullptr, nullptr, nullptr, &program.guarded);
        };
        std::vector<kernel::Term> ranks_base, ranks_override;
        std::vector<kernel::IntType> types;
        std::vector<kernel::Proposition> defined;
        for (std::size_t i = 0; i < original.size(); ++i) {
            auto type_base = measure_domain(original[i], "a base interface measure");
            auto type_override = measure_domain(overriding[i], "an override measure");
            if (!type_base || !type_override)
                return std::unexpected(!type_base ? type_base.error() : type_override.error());
            auto a = lower_base(original[i]);
            auto b = lower_override(overriding[i]);
            if (!a || !b)
                return std::unexpected(!a ? a.error() : b.error());
            auto a_defined = definedness_of(original[i], lower_base, &program.guarded, &program);
            auto b_defined = definedness_of(overriding[i], lower_override, &program.guarded, &program);
            if (!a_defined || !b_defined)
                return std::unexpected(!a_defined ? a_defined.error() : b_defined.error());
            auto a_member = membership(program, original[i].type, *a);
            auto b_member = membership(program, overriding[i].type, *b);
            if (!a_member || !b_member)
                return std::unexpected(!a_member ? a_member.error() : b_member.error());
            if (*a_defined)
                defined.push_back(specialize(**a_defined, stated.parameters, entry));
            if (*a_member)
                defined.push_back(specialize(**a_member, stated.parameters, entry));
            if (*b_defined)
                defined.push_back(std::move(**b_defined));
            if (*b_member)
                defined.push_back(std::move(**b_member));
            // Same outermost-first substitution as specialize(): each
            // argument is stated in the destination context; instantiate
            // shifts it beneath the remaining original parameter binders.
            auto mapped = *a;
            for (std::size_t j = 0; j < entry.size(); ++j)
                mapped = kernel::instantiate(mapped, entry[j], static_cast<std::uint32_t>(entry.size() - 1 - j));
            if (kernel::is_unbounded(*type_base))
                defined.push_back(exact_counts::nonnegative(mapped));
            if (kernel::is_unbounded(*type_override))
                defined.push_back(exact_counts::nonnegative(*b));
            const bool homogeneous = *type_base == *type_override;
            ranks_base.push_back(homogeneous ? std::move(mapped) : exact_counts::value(*type_base, std::move(mapped)));
            ranks_override.push_back(homogeneous ? std::move(*b) : exact_counts::value(*type_override, std::move(*b)));
            types.push_back(homogeneous ? *type_base : kernel::kMathInteger);
        }
        auto nonincrease = lexicographically_at_most(ranks_override, ranks_base, types);
        owed.push_back(substitution(
            program, Origin::OverridePrecondition, function, base, function.contract->range,
            quantify(plan.parameters, supposing(defined_and(std::move(defined), std::move(nonincrease)))),
            "does not state a measure at most that of '" + base.qualified_name +
                "', which it overrides: under the overridden function's precondition, its measure is not shown to be "
                "defined and no greater",
            "the override's entry measure is no greater than the named interface's measure (TERMINATION-007)"));
    }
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
                                    "requires more than '" + base.qualified_name +
                                        "', which it overrides: its precondition is not shown to follow from the "
                                        "overridden function's",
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
    before.reserve(count);
    for (std::size_t index = 0; index < count; ++index) {
        before.push_back(kernel::Term::variable(kernel::parameter_reference(binders, index)));
    }
    std::vector<kernel::Term> base_before;
    std::vector<kernel::Term> base_arguments;
    base_before.reserve(positions.size());
    base_arguments.reserve(positions.size());
    for (const std::size_t index : positions) {
        base_before.push_back(before[index]);
        base_arguments.push_back(after[index]);
    }
    kernel::Proposition ensured = kernel::Proposition::implication(
        postcondition_at(plan, before, after, result), postcondition_at(stated, base_before, base_arguments, result));
    ensured = kernel::Proposition::for_all(plan.result, std::move(ensured));
    for (const std::size_t index : std::views::reverse(written)) {
        ensured = kernel::Proposition::for_all(plan.parameters[index], std::move(ensured));
    }
    const std::string failure =
        "does not guarantee the postcondition of '" + base.qualified_name + "', which it overrides";
    owed.push_back(substitution(program, Origin::OverridePostcondition, function, base,
                                function.contract.has_value() ? function.contract->range : function.range,
                                quantify(plan.parameters, supposing(std::move(ensured))), failure,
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
        auto checked = against(function, plan, *base->second, stated, pure_definitions, program);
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
    // An abstract function has no body to execute, but every declared
    // ranking must denote a well-founded value under the interface's entry
    // contract. Stage these obligations before mutating Program.
    std::vector<Obligation> ranking;
    if (function.contract) {
        const TermLowerer lower = [&](const vir::Expr& term) {
            return lower_value(term, pure_definitions, plan.parameters.size(), nullptr, nullptr, nullptr,
                               &program.guarded);
        };
        for (std::size_t i = 0; i < function.contract->measures.size(); ++i) {
            const auto& measure = function.contract->measures[i];
            auto domain = measure_domain(measure, "an abstract function measure");
            if (!domain)
                return std::unexpected(domain.error());
            auto value = lower(measure);
            if (!value)
                return std::unexpected(value.error());
            auto defined = definedness_of(measure, lower, &program.guarded, &program);
            if (!defined)
                return std::unexpected(defined.error());
            auto member = membership(program, measure.type, *value);
            if (!member)
                return std::unexpected(member.error());
            hasher.update_field(kernel::describe(*domain));
            hasher.update_field(kernel::describe(*value));
            const auto owe = [&](Origin origin, kernel::Proposition goal) {
                for (const auto& premise : std::views::reverse(plan.preconditions))
                    goal = kernel::Proposition::implication(premise, std::move(goal));
                Obligation item;
                item.origin = origin;
                item.subject = origin == Origin::RefinementIntroduction
                                   ? function.qualified_name + " -> " + refinement_label(measure.type)
                                   : function.qualified_name + " measure " + std::to_string(i + 1);
                item.range = measure.provenance.range;
                item.goal = quantify(plan.parameters, std::move(goal));
                item.id = identify_goal(program.context, item.subject, item.goal);
                item.explanation = {"the abstract interface's measure must be defined and inhabit its declared domain"};
                hasher.update_field(item.id.digest.to_hex());
                ranking.push_back(std::move(item));
            };
            if (*defined)
                owe(Origin::DefinedBehavior, std::move(**defined));
            if (*member)
                owe(Origin::RefinementIntroduction, std::move(**member));
        }
    }
    plan.identity = hasher.finish();
    if (auto checked = check_overrides(function, plan, contracts, pure_definitions, program); !checked) {
        return std::unexpected(checked.error());
    }
    for (auto& item : ranking) {
        plan.conditions.push_back(VerificationCondition{program.obligations.size(), {}});
        program.obligations.push_back(std::move(item));
    }
    return plan;
}

} // namespace cppl::obligations::detail::contracts
