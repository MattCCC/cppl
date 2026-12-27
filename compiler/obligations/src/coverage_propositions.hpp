#pragma once

// Independently restate direct declarations at the coverage boundary.
// This shares the existing expression lowerer (including definedness and
// refinement semantics), not the generated goals. The source declaration is
// the authority for its conclusion, premise and binder order. Consequently
// a goal substitution that preserves the source range/count is refused too.
// This is an executable consistency check, not a proof of lowering itself.
#include "coverage_scalar_lowering.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "generate_detail.hpp"
#include "lowering.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <map>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

struct PropositionCoverageError {
    source::SourceLocation location;
    std::string message;
};

// `body` under the membership a dependent parameter's type states of it: what
// the index owes to be defined is required, and the family's predicate is
// supposed (SPEC.md DEP-006, DEP-007). What a membership states is exactly the
// conjunction of the two.
inline std::expected<kernel::Proposition, Failure> range_over(const vir::Expr& membership, kernel::Proposition body,
                                                              const Program& program, const DefinitionMap& definitions,
                                                              std::size_t parameter_count) {
    auto stated = generation::lower_proposition(membership, program, definitions, parameter_count);
    if (!stated)
        return stated;
    auto required = generation::lower_proposition_requirements(membership, program, definitions, parameter_count);
    if (!required)
        return std::unexpected(required.error());
    if (!*required)
        return kernel::Proposition::implication(std::move(*stated), std::move(body));
    const auto* both = std::get_if<kernel::And>(&stated->node);
    if (both == nullptr || !(*both->left == **required))
        return std::unexpected(Failure{"its membership does not state what it requires", {}, {}});
    return kernel::Proposition::conjunction(**required,
                                            kernel::Proposition::implication(*both->right, std::move(body)));
}

inline std::vector<PropositionCoverageError> declaration_proposition_coverage(const vir::Module& module,
                                                                              const Program& program,
                                                                              const DefinitionMap& definitions) {
    std::vector<PropositionCoverageError> errors;
    const auto fail = [&](const source::SourceLocation& location, std::string message) {
        errors.push_back({location, std::move(message)});
    };
    // Count and origin checks run separately. Refuse an ambiguous matching
    // goal rather than select whichever one happened to be appended first.
    std::map<std::uint32_t, const Obligation*> laws, proofs;
    for (const auto& obligation : program.obligations) {
        if (obligation.origin == Origin::LawProposition && obligation.law) {
            if (!laws.emplace(obligation.law->value, &obligation).second)
                fail(obligation.range.begin, "ambiguous law proposition");
        } else if (obligation.origin == Origin::ProofProposition && obligation.proof) {
            if (!proofs.emplace(obligation.proof->value, &obligation).second)
                fail(obligation.range.begin, "ambiguous direct proof proposition");
        }
    }
    const auto restate = [&](const vir::Expr& expression, const std::optional<vir::Expr>& premise,
                             const std::vector<vir::Parameter>& parameters, const std::vector<vir::Expr>& memberships,
                             const Obligation& actual, const std::string& name) {
        auto conclusion = generation::lower_proposition(expression, program, definitions, parameters.size());
        if (!conclusion) {
            fail(actual.range.begin, "cannot independently restate '" + name + "': " + conclusion.error().reason);
            return;
        }
        if (premise) {
            auto assumed = generation::lower_proposition(*premise, program, definitions, parameters.size());
            if (!assumed) {
                fail(actual.range.begin,
                     "cannot independently restate premise of '" + name + "': " + assumed.error().reason);
                return;
            }
            *conclusion = kernel::Proposition::implication(std::move(*assumed), std::move(*conclusion));
        }
        for (const auto& membership : std::views::reverse(memberships)) {
            auto ranged = range_over(membership, std::move(*conclusion), program, definitions, parameters.size());
            if (!ranged) {
                fail(actual.range.begin,
                     "cannot independently restate a dependent parameter of '" + name + "': " + ranged.error().reason);
                return;
            }
            conclusion = std::move(ranged);
        }
        std::string unrepresented;
        auto expected =
            generation::quantify_over(program, parameters, std::move(*conclusion), unrepresented, &expression);
        if (!expected) {
            fail(actual.range.begin, "cannot independently quantify '" + name + "': " + unrepresented);
            return;
        }
        if (!(*expected == actual.goal))
            fail(actual.range.begin, "generated proposition differs from declaration '" + name + "'");
        if (auto independent =
                coverage_scalar::Lowering{module.refinements}.declaration(expression, premise, parameters, memberships);
            independent && !(*independent == actual.goal))
            fail(actual.range.begin,
                 "independent scalar specification lowering differs from declaration '" + name + "'");
        if (actual.binder_names.size() != parameters.size()) {
            fail(actual.range.begin, "generated binder count differs from declaration '" + name + "'");
        } else {
            for (std::size_t i = 0; i < parameters.size(); ++i)
                if (actual.binder_names[i] != parameters[i].name)
                    fail(actual.range.begin, "generated binder order differs from declaration '" + name + "'");
        }
    };
    for (const auto& law : module.laws) {
        const auto found = laws.find(law.id.value);
        if (found != laws.end())
            restate(law.proposition, law.premise, law.parameters, law.dependent_parameters, *found->second, law.name);
    }
    for (const auto& proof : module.proofs) {
        if (proof.law)
            continue;
        const auto found = proofs.find(proof.id.value);
        if (found != proofs.end())
            restate(proof.proposition, std::nullopt, proof.parameters, proof.dependent_parameters, *found->second,
                    proof.name);
    }
    return errors;
}
} // namespace cppl::obligations::detail
