#include "resource_contracts.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/resource_contract.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <functional>
#include <map>
#include <optional>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

// The summary of a verified definition's resource contract (SPEC.md MEM-059,
// MEM-030 to MEM-033). The bridge records, for the body it lowers, the
// capabilities the contract states as that lowering reads them; the
// verification reads the same contract into its own capability list. The two
// readings must state the same capabilities, of the same parameters, with the
// same counts and the same null guards, or no summary is derived: a contract
// is never given a meaning one layer does not give it.
namespace cppl::driver::detail {
namespace {

using Clause = std::tuple<std::uint32_t, bool, bool, bool>; // parameter, writable, sized, nullable

std::expected<std::vector<Clause>, std::string> verified_clauses(const vir::Function& function) {
    std::vector<Clause> clauses;
    if (!function.contract.has_value()) {
        return clauses;
    }
    clauses.reserve(function.contract->capabilities.size());
    for (const vir::Capability& capability : function.contract->capabilities) {
        if (capability.origin != vir::CapabilityOrigin::Contract ||
            capability.place.root.kind != vir::PlaceRoot::Kind::Parameter || !capability.place.path.empty()) {
            return std::unexpected("its contract states a capability of something other than a parameter");
        }
        if (capability.kind != vir::CapabilityKind::Readable && capability.kind != vir::CapabilityKind::Writable)
            return std::unexpected("a pointer resource summary cannot express a view range (VERIFIED-049)");
        clauses.emplace_back(capability.place.root.id, capability.kind == vir::CapabilityKind::Writable,
                             !capability.extent.empty(), capability.nullable);
    }
    std::ranges::sort(clauses);
    return clauses;
}

// The clauses the bridge recorded of one declaration, in one order whatever
// order the declaration writes them in.
std::vector<Clause> stated_clauses(const clangbridge::StatedResourceContract& stated) {
    std::vector<Clause> clauses;
    clauses.reserve(stated.clauses.size());
    for (const clangbridge::StatedResourceClause& clause : stated.clauses) {
        clauses.emplace_back(clause.parameter, clause.writable, clause.sized, clause.nullable);
    }
    std::ranges::sort(clauses);
    return clauses;
}

std::expected<resource::Summary, std::string> derive(const clangbridge::Function& function,
                                                     const clangbridge::StatedResourceContract& stated,
                                                     const vir::Module& module) {
    const vir::Function* verified = module.find(vir::SymbolId{function.usr});
    if (verified == nullptr) {
        return std::unexpected("the verification of the unit reads no contract of it");
    }
    auto read = verified_clauses(*verified);
    if (!read) {
        return std::unexpected(std::move(read.error()));
    }
    if (stated_clauses(stated) != *read) {
        return std::unexpected("the capabilities its contract states are not the ones its verification reads");
    }

    // Each pointer parameter is the summary's pointer parameter of its
    // position among them; one element of a scalar is one leaf (MEM-009).
    obligations::ResourceContract contract;
    contract.symbol = function.usr;
    std::vector<std::optional<std::uint32_t>> position(stated.parameters.size());
    for (std::size_t index = 0; index < stated.parameters.size(); ++index) {
        const clangbridge::StatedResourceContract::Parameter& parameter = stated.parameters[index];
        if (!parameter.pointer) {
            continue;
        }
        if (!parameter.pointee.has_value()) {
            return std::unexpected("parameter " + std::to_string(index + 1) +
                                   " is a pointer to a type the resource program does not model yet (SPEC.md "
                                   "MEM-059)");
        }
        position[index] = static_cast<std::uint32_t>(contract.pointer_strides.size());
        contract.pointer_strides.push_back(1);
    }
    if (stated.returns) {
        if (!stated.result.has_value()) {
            return std::unexpected("it returns a value the resource program does not model yet (SPEC.md MEM-058)");
        }
        contract.logical_result = kernel::Type{*stated.result};
    }
    for (const clangbridge::StatedResourceClause& stated_clause : stated.clauses) {
        const auto pointer =
            stated_clause.parameter < position.size() ? position[stated_clause.parameter] : std::nullopt;
        if (!pointer) {
            return std::unexpected("its contract states a capability of a parameter that is not a pointer, which "
                                   "the resource program does not model yet (SPEC.md MEM-059)");
        }
        if (stated_clause.sized) {
            return std::unexpected("its contract states a sized 'readable(p, n)' or 'writable(p, n)', which the "
                                   "resource program does not model yet (SPEC.md MEM-059)");
        }
        obligations::ResourceClause clause;
        clause.kind = stated_clause.writable ? obligations::ResourceClauseKind::Writable
                                             : obligations::ResourceClauseKind::Readable;
        clause.pointers = {obligations::ResourcePointer{false, *pointer}};
        clause.guarded = stated_clause.nullable;
        clause.location = stated.definition;
        // A capability of C++L is stated for the call (VERIFIED-036,
        // STDMODEL-016) and no `ensures` of the language states one, so an
        // unguarded one is retained by the caller: the contract states it in
        // its postcondition too. A guarded one is not, so a call consumes it
        // (MEM-031, MEM-032).
        if (!clause.guarded) {
            contract.postconditions.push_back(clause);
        }
        contract.preconditions.push_back(std::move(clause));
    }
    auto summary = obligations::lower_resource_contract(contract);
    if (!summary) {
        return std::unexpected(summary.error().message + " (SPEC.md " + summary.error().rule + ")");
    }
    return std::move(*summary);
}

// Why a second record of one identity is not another verified declaration of
// the first's function, or nothing where it is. Each verified declaration of a
// function has a record, and each carries the body of the one definition it
// resolves to (SPEC.md Annex D.1): the records of one function name that
// definition's place, read the same parameters and result of it, and state the
// same clauses in any order, since the declarations of one function state one
// contract (TU-003). Records of two definitions have no summary: it would be
// neither's.
std::optional<std::string> conflict(const clangbridge::StatedResourceContract& first,
                                    const clangbridge::StatedResourceContract& other) {
    if (!(first.definition == other.definition) || first.parameters != other.parameters ||
        first.returns != other.returns || first.result != other.result) {
        return "two verified definitions of the unit have its identity";
    }
    if (stated_clauses(first) != stated_clauses(other)) {
        return "two verified declarations of it state different capabilities (SPEC.md TU-003)";
    }
    return std::nullopt;
}

} // namespace

DerivedResourceContracts derive_resource_contracts(const clangbridge::TranslationUnit& unit,
                                                   const vir::Module& module) {
    DerivedResourceContracts derived;
    // The record a summary was derived from, by identity.
    std::map<std::string, const clangbridge::StatedResourceContract*, std::less<>> first;
    for (const clangbridge::Function& function : unit.functions) {
        if (!function.resource_contract.has_value() || function.usr.empty()) {
            continue;
        }
        const clangbridge::StatedResourceContract& stated = *function.resource_contract;
        const bool pointers = std::ranges::any_of(
            stated.parameters, [](const clangbridge::StatedResourceContract::Parameter& each) { return each.pointer; });
        if (!pointers && stated.clauses.empty()) {
            continue;
        }
        const auto [known, fresh] = first.try_emplace(function.usr, &stated);
        if (fresh) {
            derived.try_emplace(function.usr, DerivedResourceContract{function.qualified_name, stated.definition,
                                                                      derive(function, stated, module)});
        } else if (auto refused = conflict(*known->second, stated)) {
            derived.find(function.usr)->second.summary = std::unexpected(std::move(*refused));
        }
    }
    return derived;
}

} // namespace cppl::driver::detail
