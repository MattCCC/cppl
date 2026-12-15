#pragma once

// Independent structural accounting over the input VIR declarations and the
// completed contract graph. It does not check proofs:
// the semantic coverage passes share existing lowering and restate goals.
// The separate partial-path pass derives counts from VIR, including value
// operations. This is not a source-to-VIR or proposition-equivalence theorem.
#include "coverage_contracts.hpp"
#include "coverage_partial.hpp"
#include "coverage_paths.hpp"
#include "coverage_propositions.hpp"
#include "coverage_total.hpp"
#include "coverage_values.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/module.hpp"
#include "lowering.hpp"

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::obligations::detail {

struct CoverageError {
    source::SourceLocation location;
    std::string message;
};

// Check the declarations independently of the routines which append the
// generated claims. Match by resolved ID, then by the original metadata.
// Repeated textual names are not used to resolve law or proof identities.
[[nodiscard]] inline std::vector<CoverageError> obligation_coverage(const vir::Module& module, const Program& program) {
    std::vector<CoverageError> errors;
    const auto fail = [&errors](const source::SourceLocation& location, std::string message) {
        errors.push_back({location, std::move(message)});
    };
    std::map<std::uint32_t, const vir::Law*> expected_laws;
    std::map<std::uint32_t, const vir::Proof*> expected_proofs;
    std::map<std::uint32_t, const vir::Function*> expected_bodies;
    for (const auto& law : module.laws) {
        if (!expected_laws.emplace(law.id.value, &law).second) {
            fail(law.range.begin, "duplicate resolved VIR law ID: " + law.name);
        }
    }
    for (const auto& proof : module.proofs) {
        if (!expected_proofs.emplace(proof.id.value, &proof).second) {
            fail(proof.range.begin, "duplicate resolved VIR proof ID: " + proof.name);
        }
    }
    for (const auto& function : module.functions) {
        // Imported and abstract contracts may be statements rather than
        // claims of this unit. A verified body is never optional.
        if (function.contract && function.returned_value) {
            if (!expected_bodies.emplace(function.id.value, &function).second) {
                fail(function.range.begin, "duplicate resolved verified body ID: " + function.qualified_name);
            }
        }
    }
    std::map<std::uint32_t, std::size_t> law_counts;
    std::map<std::uint32_t, std::size_t> proof_counts;
    for (const auto& obligation : program.obligations) {
        if (obligation.origin == Origin::LawProposition) {
            if (!obligation.law || obligation.proof) {
                fail(obligation.range.begin, "law obligation without exactly one law ID");
                continue;
            }
            const auto found = expected_laws.find(obligation.law->value);
            if (found == expected_laws.end()) {
                fail(obligation.range.begin, "law obligation names an absent declaration");
                continue;
            }
            ++law_counts[found->first];
            const auto& law = *found->second;
            if (obligation.subject != law.name || obligation.trusted != law.trusted || obligation.range != law.range) {
                fail(obligation.range.begin, "law obligation metadata differs from its VIR declaration: " + law.name);
            }
        } else if (obligation.origin == Origin::ProofProposition) {
            if (!obligation.proof || obligation.law) {
                fail(obligation.range.begin, "direct proof obligation without exactly one proof ID");
                continue;
            }
            const auto found = expected_proofs.find(obligation.proof->value);
            if (found == expected_proofs.end() || found->second->law) {
                fail(obligation.range.begin, "direct proof obligation does not name a direct proves declaration");
                continue;
            }
            ++proof_counts[found->first];
            const auto& proof = *found->second;
            if (obligation.subject != proof.name || obligation.trusted || obligation.range != proof.range) {
                fail(obligation.range.begin,
                     "direct proof obligation metadata differs from its VIR declaration: " + proof.name);
            }
        }
    }
    for (const auto& [id, law] : expected_laws) {
        if (law_counts[id] != 1) {
            fail(law->range.begin, "expected exactly one obligation for law '" + law->name + "', found " +
                                       std::to_string(law_counts[id]));
        }
    }
    for (const auto& [id, proof] : expected_proofs) {
        if (!proof->law && proof_counts[id] != 1) {
            fail(proof->range.begin, "expected exactly one direct obligation for proof '" + proof->name + "', found " +
                                         std::to_string(proof_counts[id]));
        }
    }

    // A proof of a law instance is checked directly by lowering, rather than
    // becoming a second law obligation. On a successful unit each written
    // proof must nevertheless have a lowered evidence record.
    std::map<std::uint32_t, std::size_t> lowered_counts;
    for (const auto& written : program.proofs) {
        const auto found = expected_proofs.find(written.id.value);
        if (found == expected_proofs.end()) {
            fail(written.range.begin, "lowered proof has no VIR declaration");
            continue;
        }
        ++lowered_counts[found->first];
        const auto& proof = *found->second;
        if (written.name != proof.name || written.law != proof.law || written.range != proof.range) {
            fail(written.range.begin, "lowered proof metadata differs from its VIR declaration: " + proof.name);
        }
    }
    for (const auto& [id, proof] : expected_proofs) {
        if (lowered_counts[id] != 1) {
            fail(proof->range.begin, "expected exactly one lowered evidence record for proof '" + proof->name +
                                         "', found " + std::to_string(lowered_counts[id]));
        }
    }
    // Memory assumptions have no kernel proposition, but must be accounted
    // for separately as trusted statements, not as proven obligations.
    std::vector<bool> memory_seen(program.memory_assumptions.size(), false);
    for (const auto& assumption : module.memory_assumptions) {
        std::optional<std::size_t> found;
        for (std::size_t i = 0; i < program.memory_assumptions.size(); ++i) {
            const auto& known = program.memory_assumptions[i];
            if (!memory_seen[i] && known.name == assumption.name && known.location == assumption.range.begin) {
                found = i;
                break;
            }
        }
        if (!found) {
            fail(assumption.range.begin, "missing trusted memory assumption: " + assumption.name);
        } else {
            memory_seen[*found] = true;
        }
    }
    for (std::size_t i = 0; i < memory_seen.size(); ++i) {
        if (!memory_seen[i]) {
            fail(program.memory_assumptions[i].location,
                 "unaccounted trusted memory assumption: " + program.memory_assumptions[i].name);
        }
    }

    // Validate the contract graph independently of the construction order.
    // A single-path contract intentionally uses the same primary obligation
    // as its only return path. Repeated references by that owner are legal;
    // sharing a generated obligation between different owners is not.
    std::map<std::uint32_t, const vir::Function*> declarations;
    for (const auto& function : module.functions)
        if (function.contract)
            declarations.emplace(function.id.value, &function);
    std::map<std::uint32_t, std::size_t> body_counts;
    std::map<std::string, std::size_t> contract_symbols;
    std::vector<std::optional<std::size_t>> owners(program.obligations.size());
    const auto claim = [&](std::size_t contract_index, std::size_t obligation_index,
                           std::optional<Origin> expected_origin, const source::SourceLocation& location) {
        if (obligation_index >= program.obligations.size()) {
            fail(location, "contract refers to an out-of-range obligation index");
            return;
        }
        const auto& obligation = program.obligations[obligation_index];
        if ((expected_origin && obligation.origin != *expected_origin) || obligation.origin == Origin::LawProposition ||
            obligation.origin == Origin::ProofProposition || obligation.trusted) {
            fail(obligation.range.begin, "contract refers to an obligation with an incompatible origin or trust class");
        }
        auto& owner = owners[obligation_index];
        if (owner && *owner != contract_index) {
            fail(obligation.range.begin, "generated obligation is shared by distinct contract owners");
        } else {
            owner = contract_index;
        }
    };
    for (std::size_t i = 0; i < program.contracts.size(); ++i) {
        const auto& contract = program.contracts[i];
        const auto found = expected_bodies.find(contract.function.value);
        const source::SourceLocation location =
            found == expected_bodies.end() ? source::SourceLocation{} : found->second->range.begin;
        if (const auto declared = declarations.find(contract.function.value); declared != declarations.end()) {
            if (coverage_values::declared_preconditions(*declared->second) != contract.preconditions.size())
                fail(declared->second->range.begin, "contract omits or adds logical preconditions: " + contract.name);
        }
        if (!contract_symbols.emplace(contract.symbol, i).second) {
            fail(location, "duplicate generated contract for resolved symbol: " + contract.symbol);
        }
        if (found != expected_bodies.end()) {
            ++body_counts[found->first];
            if (contract.imported || contract.abstract || contract.symbol != found->second->symbol.usr) {
                fail(location, "a verified body is represented by a different, imported or abstract contract");
            }
        } else if (!contract.imported && !contract.abstract) {
            fail(location, "local generated contract has no verified VIR body: " + contract.name);
        }
        if (found != expected_bodies.end() && contract.partial && !contract.imported && !contract.abstract) {
            for (auto& error : partial_path_coverage(module, *found->second, contract, program))
                fail(error.location, std::move(error.message));
        }
        if (contract.imported) {
            if (!contract.paths.empty() || !contract.conditions.empty()) {
                fail(location, "imported contract has local proof obligations");
            }
            continue;
        }
        if (!contract.partial && !contract.abstract) {
            claim(i, contract.obligation, Origin::FunctionContract, location);
            if (contract.paths.empty()) {
                fail(location, "total-term contract has no return paths: " + contract.name);
            }
        }
        for (const auto& path : contract.paths) {
            const Origin expected = contract.paths.size() == 1 ? Origin::FunctionContract : Origin::ReturnPath;
            claim(i, path.obligation, expected, location);
            for (const auto& call : path.calls) {
                for (const auto& precondition : call.preconditions) {
                    claim(i, precondition.obligation, Origin::CallPrecondition, location);
                }
            }
        }
        const auto dependency = [&](std::size_t index) {
            if (index >= program.contracts.size()) {
                fail(location, "contract refers to an out-of-range contract dependency");
            }
        };
        for (const auto& condition : contract.conditions) {
            claim(i, condition.obligation, std::nullopt, location);
            for (const auto index : condition.callees) {
                dependency(index);
            }
        }
        for (const auto index : contract.partial_callees) {
            dependency(index);
        }
        for (const auto index : contract.recursion) {
            dependency(index);
        }
    }
    for (const auto& [id, function] : expected_bodies) {
        if (body_counts[id] != 1) {
            fail(function->range.begin, "expected exactly one local contract for verified body '" +
                                            function->qualified_name + "', found " + std::to_string(body_counts[id]));
        }
    }
    for (std::size_t i = 0; i < program.obligations.size(); ++i) {
        const auto& obligation = program.obligations[i];
        switch (obligation.origin) {
            case Origin::FunctionContract:
            case Origin::ReturnPath:
            case Origin::CallPrecondition:
            case Origin::LoopEntry:
            case Origin::LoopPreservation:
            case Origin::LoopDescent:
            case Origin::CallDescent:
            case Origin::OverridePrecondition:
            case Origin::OverridePostcondition:
                if (!owners[i]) {
                    fail(obligation.range.begin, "generated contract obligation has no owner: " + obligation.subject);
                }
                break;
            default:
                // Other obligations can arise during written proof lowering.
                break;
        }
    }
    if (!program.path_claims.empty()) {
        fail({}, "undischarged path claims remain after obligation generation");
    }
    return errors;
}

inline void report_obligation_coverage(const vir::Module& module, const Program& program,
                                       const DefinitionMap& definitions, diagnostics::Engine& engine) {
    // A deliberately refused unit already has an error. Do not mask its
    // source-level diagnostic with an internal accounting error.
    if (engine.has_errors()) {
        return;
    }
    auto errors = obligation_coverage(module, program);
    for (auto& error : declaration_proposition_coverage(module, program, definitions))
        errors.push_back({std::move(error.location), std::move(error.message)});
    for (auto& error : contract_statement_coverage(module, program, definitions))
        errors.push_back({std::move(error.location), std::move(error.message)});
    for (auto& error : total_proposition_coverage(module, program, definitions))
        errors.push_back({std::move(error.location), std::move(error.message)});
    for (auto& error : partial_proposition_coverage(module, program, definitions))
        errors.push_back({std::move(error.location), std::move(error.message)});
    for (auto& error : errors) {
        diagnostics::Diagnostic diagnostic;
        diagnostic.category = diagnostics::Category::Internal;
        diagnostic.severity = diagnostics::Severity::Error;
        diagnostic.location = error.location;
        diagnostic.message = "obligation coverage: " + error.message;
        engine.report(std::move(diagnostic));
    }
}

} // namespace cppl::obligations::detail
