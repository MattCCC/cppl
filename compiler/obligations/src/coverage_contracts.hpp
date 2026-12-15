#pragma once

// Before using a generated contract as the source of expected path goals,
// restate its declaration. This shares the specification lowerer (including
// old(), object premises and parameter membership), not the generated plan.
// A mutated premise must not make all subsequent path checks vacuous.
#include "contracts_conditions.hpp"
#include "coverage_propositions.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/vir/module.hpp"
#include "lowering.hpp"

#include <cstdint>
#include <map>
#include <string>
#include <utility>
#include <vector>

namespace cppl::obligations::detail {

inline std::vector<PropositionCoverageError> contract_statement_coverage(const vir::Module& module,
                                                                         const Program& program,
                                                                         const DefinitionMap& definitions) {
    std::vector<PropositionCoverageError> errors;
    std::map<std::uint32_t, const vir::Function*> functions;
    for (const auto& function : module.functions) {
        if (function.contract && !functions.emplace(function.id.value, &function).second)
            errors.push_back({function.range.begin, "ambiguous contract declaration"});
    }
    for (const auto& plan : program.contracts) {
        const auto found = functions.find(plan.function.value);
        if (found == functions.end()) {
            errors.push_back({{}, "contract statement has no declaration: " + plan.name});
            continue;
        }
        const auto& function = *found->second;
        ContractVerification stated;
        if (const auto result = contracts::state_contract(function, definitions, program, stated); !result) {
            errors.push_back({function.range.begin, "cannot restate contract declaration: " + result.error().reason});
            continue;
        }
        const auto reject = [&](const std::string& field) {
            errors.push_back({function.range.begin, "contract " + plan.name + " differs from declaration: " + field});
        };
        if (plan.name != stated.name || plan.symbol != stated.symbol)
            reject("resolved identity");
        if (plan.parameters != stated.parameters || plan.result != stated.result)
            reject("signature");
        if (plan.entry_values != stated.entry_values)
            reject("entry-value scope");
        if (plan.preconditions != stated.preconditions)
            reject("preconditions");
        if (!(plan.postcondition == stated.postcondition))
            reject("postcondition");
        if (!(plan.owed_at_return == stated.owed_at_return))
            reject("normal return condition");
        if (plan.library_models != stated.library_models || plan.floating != stated.floating)
            reject("library or floating environment");
    }
    return errors;
}
} // namespace cppl::obligations::detail
