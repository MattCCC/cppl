#pragma once

#include "contracts_conditions.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "definedness.hpp"
#include "exact_counts.hpp"
#include "generate_detail.hpp"
#include "lowering.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace cppl::obligations::detail::coverage_partial {

// Reconstruct each entry application from the original VIR, independently
// of the grant selected by Conditions and the program's copy of the Law.
template <class Claim>
bool memory_requests(const vir::Module& module, const vir::Function& function, const ContractVerification& plan,
                     const Program& program, const DefinitionMap& definitions, std::size_t depth, Claim claim) {
    if (function.memory_uses.size() != plan.memory_uses.size())
        return false;
    for (std::size_t index = 0; index < function.memory_uses.size(); ++index) {
        const auto& use = function.memory_uses[index];
        const auto& requested = use.requested;
        const auto& recorded = plan.memory_uses[index];
        const auto& laws = module.memory_assumptions;
        const auto law = std::ranges::find(laws, requested.trusted_law, &vir::MemoryAssumption::name);
        if (law == laws.end() || law->capabilities.size() != 1 || law->parameters.size() != use.arguments.size() ||
            recorded.name != law->name || recorded.location != requested.location || !recorded.direct ||
            !std::ranges::any_of(program.memory_assumptions, [&](const auto& entry) {
                return entry.name == law->name && entry.location == law->range.begin &&
                       entry.identity.digest == recorded.identity;
            }))
            return false;
        const auto& supplied = law->capabilities.front();
        if (supplied.kind != requested.kind || supplied.place.root.id >= use.arguments.size() ||
            use.arguments[supplied.place.root.id] != requested.place.root.id)
            return false;
        std::vector<kernel::Type> domains;
        std::vector<kernel::Term> values;
        std::string text = vir::describe(requested) + " by " + law->name + "(";
        for (const auto slot : use.arguments) {
            if (slot >= function.parameters.size() || slot >= plan.parameters.size())
                return false;
            const auto& actual = function.parameters[slot];
            const auto& formal = law->parameters[domains.size()];
            if (!(formal.type == actual.type) || formal.type.refinements != actual.type.refinements ||
                formal.passing != actual.passing)
                return false;
            text += (values.empty() ? "" : ", ") + actual.name;
            domains.push_back(plan.parameters[slot]);
            values.push_back(kernel::Term::variable(kernel::parameter_reference(depth, slot)));
        }
        if (recorded.request != text + ")")
            return false;
        const source::SourceRange site{requested.location, {}};
        const auto check = [&](kernel::Proposition goal) {
            return claim(Origin::CallPrecondition, site, contracts::specialize(std::move(goal), domains, values));
        };
        for (const auto& domain : law->dependent_parameters) {
            auto goal = generation::lower_proposition(domain, program, definitions, domains.size());
            if (!goal || !check(std::move(*goal)))
                return false;
        }
        if (law->premise) {
            auto premise = lower_predicate(*law->premise, program, definitions, domains.size());
            if (!premise || !check(std::move(*premise)))
                return false;
        }
        auto prefix = kernel::Term::literal(kernel::kMathInteger, 1);
        auto limit = prefix;
        if (!requested.extent.empty()) {
            const auto& expr = requested.extent.front();
            const auto lower = [&](const vir::Expr& e) {
                return lower_value(e, definitions, depth, nullptr, nullptr, nullptr, &program.guarded);
            };
            auto term = lower(expr);
            auto type = core_type(expr.type);
            auto defined = owed_definedness(expr, lower, &program.guarded, &program);
            if (!term || !type || !type->is_integer() || !defined ||
                (*defined && !claim(Origin::DefinedBehavior, site, std::move(**defined))))
                return false;
            auto member = contracts::membership(program, expr.type, *term);
            if (!member || (*member && !claim(Origin::RefinementIntroduction, site, std::move(**member))))
                return false;
            prefix = exact_counts::value(type->integer_type(), std::move(*term));
        }
        if (!supplied.extent.empty()) {
            const auto& expr = supplied.extent.front();
            auto term = lower_value(expr, definitions, domains.size(), nullptr, nullptr, nullptr, &program.guarded);
            auto type = core_type(expr.type);
            if (!term || !type || !type->is_integer())
                return false;
            limit = exact_counts::value(type->integer_type(), std::move(*term));
        }
        if (!check(exact_counts::at_most(kernel::shift(prefix, static_cast<std::uint32_t>(domains.size())), limit)))
            return false;
    }
    return true;
}

} // namespace cppl::obligations::detail::coverage_partial
