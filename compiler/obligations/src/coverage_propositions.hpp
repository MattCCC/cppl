#pragma once

// Independently restate direct declarations at the coverage boundary.
// This shares the existing expression lowerer (including definedness and
// refinement semantics), not the generated goals. The source declaration is
// the authority for its conclusion, premise and binder order. Consequently
// a goal substitution that preserves the source range/count is refused too.
// This is an executable consistency check, not a proof of lowering itself.
#include "coverage_scalar_lowering.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "generate_detail.hpp"
#include "lowering.hpp"

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::obligations::detail {

struct PropositionCoverageError {
    source::SourceLocation location;
    std::string message;
};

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
                             const std::vector<vir::Parameter>& parameters, const Obligation& actual,
                             const std::string& name) {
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
        std::string unrepresented;
        auto expected = generation::quantify_over(program, parameters, std::move(*conclusion), unrepresented);
        if (!expected) {
            fail(actual.range.begin, "cannot independently quantify '" + name + "': " + unrepresented);
            return;
        }
        if (!(*expected == actual.goal))
            fail(actual.range.begin, "generated proposition differs from declaration '" + name + "'");
        if (auto independent = coverage_scalar::Lowering{}.declaration(expression, premise, parameters);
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
            restate(law.proposition, law.premise, law.parameters, *found->second, law.name);
    }
    for (const auto& proof : module.proofs) {
        if (proof.law)
            continue;
        const auto found = proofs.find(proof.id.value);
        if (found != proofs.end())
            restate(proof.proposition, std::nullopt, proof.parameters, *found->second, proof.name);
    }
    return errors;
}
} // namespace cppl::obligations::detail
