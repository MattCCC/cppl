#include "termination_evidence.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/clang/runtime_domain.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"

#include <algorithm>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <functional>
#include <map>
#include <optional>
#include <string>
#include <tuple>
#include <utility>
#include <variant>
#include <vector>

// The termination the ordinary verification proved, carried to the memory
// safety profile's admission (SPEC.md MEM-060). A loop counts as ending only
// where nothing about it is assumed: no precondition the function's callers
// would have to establish, no trusted law, unsafe block, model, validation or
// other unit's contract its proof rests on, directly or through a contract of
// the unit it was proven through, and every descent of its measure PROVEN by
// the kernel. A loop is named by where its statement stands, the one position
// erasure keeps in the runtime unit (ERASE-018); the admission requires each
// loop statement of the runtime definition to be one named here.
namespace cppl::driver::detail {
namespace {

// A verified body's tree is bounded by elaboration; a larger one than this is
// refused rather than walked.
constexpr std::size_t kMaxWalked = std::size_t{1} << 22U;

template <class Member> void push_each(std::vector<const vir::Expr*>& pending, const Member& member) {
    if constexpr (std::same_as<Member, std::vector<vir::Expr>>) {
        for (const vir::Expr& each : member) {
            pending.push_back(&each);
        }
    }
}

// Every loop of `root`. Each alternative's subexpressions are reached through
// the member that holds them; one this walk did not reach would leave a loop
// unnamed, which the admission refuses.
std::optional<std::vector<const vir::Expr*>> loops_in(const vir::Expr& root) {
    std::vector<const vir::Expr*> loops;
    std::vector<const vir::Expr*> pending{&root};
    std::size_t walked = 0;
    while (!pending.empty()) {
        if (++walked > kMaxWalked) {
            return std::nullopt;
        }
        const vir::Expr* expression = pending.back();
        pending.pop_back();
        if (std::holds_alternative<vir::Loop>(expression->node)) {
            loops.push_back(expression);
        }
        std::visit(
            [&pending](const auto& node) {
                if constexpr (requires { node.operands; }) {
                    push_each(pending, node.operands);
                }
                if constexpr (requires { node.arguments; }) {
                    push_each(pending, node.arguments);
                }
                if constexpr (requires { node.body; }) {
                    push_each(pending, node.body);
                }
                if constexpr (requires { node.extent; }) {
                    push_each(pending, node.extent);
                }
            },
            expression->node);
    }
    return loops;
}

// Why a proven contract claim does not stand on nothing, if it does not, by
// itself: what it rests on of its own and through every contract it was proven
// through, as its closure gathers them.
std::string assumed_by(const obligations::ClaimClosure& claim) {
    if (claim.vacuous) {
        return "no path of its body returns, so its contract holds vacuously";
    }
    if (!claim.premises.empty()) {
        return "its proof rests on the trusted law '" + claim.premises.front().name + "'";
    }
    if (!claim.memory_uses.empty() || obligations::rests_on_trusted_laws(claim)) {
        return "its proof rests on a trusted law";
    }
    if (!claim.unsafe.empty()) {
        return "its proof rests on the unsafe block at " + source::describe(claim.unsafe.front().location);
    }
    if (!claim.imported.empty()) {
        return "its proof rests on the contract of '" + claim.imported.front().name + "' another unit recorded";
    }
    if (obligations::rests_on_unsafe_code(claim)) {
        return "its proof rests on unsafe code";
    }
    if (obligations::rests_on_library_models(claim)) {
        return "its proof rests on a standard-library model";
    }
    if (obligations::rests_on_runtime_checks(claim)) {
        return "its proof rests on a runtime validation";
    }
    if (obligations::rests_on_floating_environment(claim)) {
        return "its proof rests on the default floating-point environment";
    }
    return {};
}

// Why the termination of `contract` is not established, where its claim
// states partial correctness only (SPEC.md CORRECT-003).
std::string partial_because(const obligations::Program& program, const obligations::ContractVerification& contract) {
    if (!contract.unmeasured_loops.empty()) {
        return "its loop at " + source::describe(contract.unmeasured_loops.front()) +
               " states no measure ('decreases'), so its verification does not prove that the loop ends";
    }
    if (!contract.unsafe_regions.empty()) {
        return "it passes through the unsafe block at " + source::describe(contract.unsafe_regions.front()) +
               ", so its verification does not prove that it ends";
    }
    if (!contract.partial_callees.empty() && contract.partial_callees.front() < program.contracts.size()) {
        return "it calls '" + program.contracts[contract.partial_callees.front()].name +
               "', whose verification does not prove that it ends";
    }
    return "its contract is not a total-correctness claim, so its verification does not prove that it ends";
}

// The proven contract claims of the unit, by function, each with why it is
// not proven outright, if it is not: by itself, or because a contract of the
// unit it was proven through is not. A recursion group stands or falls
// together, so this is the greatest set closed under the claims' uses.
std::map<std::uint32_t, std::pair<const obligations::ClaimClosure*, std::string>> outright_claims(
    const obligations::TrustClosure& closure) {
    std::map<std::uint32_t, std::pair<const obligations::ClaimClosure*, std::string>> claims;
    std::map<std::string, std::uint32_t, std::less<>> by_symbol;
    for (const obligations::ClaimClosure& claim : closure.claims) {
        if (claim.kind != obligations::ClaimKind::Contract || !claim.function.has_value()) {
            continue;
        }
        const std::uint32_t function = claim.function->value;
        const auto [entry, fresh] = claims.try_emplace(function, &claim, assumed_by(claim));
        if (!fresh) {
            entry->second.second = "two proven claims state its contract";
        }
        if (!claim.total && entry->second.second.empty()) {
            entry->second.second = "its contract is not a total-correctness claim";
        }
        if (const auto [named, unique] = by_symbol.try_emplace(claim.symbol, function); !unique) {
            claims.at(named->second).second = "two proven claims have its identity";
            entry->second.second = "two proven claims have its identity";
        }
    }
    for (bool changed = true; changed;) {
        changed = false;
        for (auto& [function, held] : claims) {
            if (!held.second.empty()) {
                continue;
            }
            for (const obligations::ClaimUse& use : held.first->uses) {
                if (use.kind != obligations::ClaimKind::Contract) {
                    continue;
                }
                const auto callee = by_symbol.find(use.symbol);
                if (callee == by_symbol.end()) {
                    held.second = "it was proven through the contract of '" + use.name +
                                  "', which is no proven claim of this compilation";
                } else if (callee->second != function && !claims.at(callee->second).second.empty()) {
                    held.second = "it was proven through the contract of '" + use.name +
                                  "', which is not proven outright: " + claims.at(callee->second).second;
                }
                if (!held.second.empty()) {
                    changed = true;
                    break;
                }
            }
        }
    }
    return claims;
}

const vir::Function* function_of(const vir::Module& module, vir::FunctionId id) {
    const auto found =
        std::ranges::find_if(module.functions, [id](const vir::Function& function) { return function.id == id; });
    return found == module.functions.end() ? nullptr : &*found;
}

// Whether a caller has anything to establish for a call of `function`.
bool has_precondition(const obligations::ContractVerification& contract, const vir::Function& function) {
    const bool stated = function.contract.has_value() &&
                        (!function.contract->preconditions.empty() || !function.contract->capabilities.empty());
    return stated || !contract.preconditions.empty() || !function.object_premises.empty() ||
           function.constructed.has_value() || function.dispatch.has_value() ||
           std::ranges::any_of(function.parameters,
                               [](const vir::Parameter& parameter) { return parameter.type.is_refined(); });
}

// The positions of the loops of `function`'s verified body each of whose
// descent obligations, among `contract`'s, the kernel proved outright, or why
// none is established.
std::expected<std::vector<source::SourceLocation>, std::string> measured_loops(
    const obligations::Program& program, const std::vector<obligations::ObligationResult>& results,
    const obligations::ContractVerification& contract, const vir::Function& function) {
    std::vector<std::size_t> owed;
    if (contract.partial) {
        for (const obligations::VerificationCondition& condition : contract.conditions) {
            owed.push_back(condition.obligation);
        }
    } else {
        owed.push_back(contract.obligation);
    }
    for (const std::size_t index : owed) {
        if (index >= results.size() || index >= program.obligations.size()) {
            return std::unexpected(std::string("an obligation of its body is not in the compilation's results"));
        }
        const obligations::Verdict& verdict = results[index].verdict;
        if (verdict.status() != obligations::Status::Proven || !verdict.premises().empty()) {
            return std::unexpected("its obligation '" + results[index].obligation.subject + "' at " +
                                   source::describe(results[index].obligation.range.begin) + " is not PROVEN outright");
        }
    }
    const std::optional<std::vector<const vir::Expr*>> loops = loops_in(*function.returned_value);
    if (!loops) {
        return std::unexpected(std::string("its verified body is too large to search for its loops"));
    }
    // By position: a loop after a branch stands in the body once per route
    // reaching it, each with its own descent obligations.
    std::map<std::tuple<std::string, std::uint32_t, std::uint32_t>, bool> measured;
    std::vector<source::SourceRange> measures;
    for (const vir::Expr* expression : *loops) {
        const auto& loop = std::get<vir::Loop>(expression->node);
        const source::SourceLocation& at = expression->provenance.range.begin;
        if (!at.is_valid()) {
            return std::unexpected(std::string("a loop of its verified body has no position"));
        }
        const std::size_t measure = loop.heads.size() + loop.invariants;
        const bool stated = loop.measures > 0 && measure < loop.operands.size();
        if (stated) {
            measures.push_back(loop.operands[measure].provenance.range);
        }
        const auto [entry, fresh] = measured.try_emplace(std::tuple{at.file, at.line, at.column}, stated);
        entry->second = entry->second && stated;
    }
    for (const std::size_t index : owed) {
        const obligations::Obligation& obligation = results[index].obligation;
        if (obligation.origin == obligations::Origin::LoopDescent &&
            std::ranges::find(measures, obligation.range) == measures.end()) {
            return std::unexpected("the descent obligation at " + source::describe(obligation.range.begin) +
                                   " belongs to no loop of its verified body");
        }
    }
    std::vector<source::SourceLocation> ending;
    for (const auto& [at, stated] : measured) {
        if (stated) {
            ending.push_back(source::SourceLocation{std::get<0>(at), std::get<1>(at), std::get<2>(at)});
        }
    }
    return ending;
}

// Where the definition a record carries the body of names the function. Each
// verified declaration of a function has a record of its own, and the record
// of a forward declaration stands where that declaration does while its body
// is the definition's: under the memory safety profile the bridge records the
// definition's place beside it (`StatedResourceContract::definition`), and
// that is the place the runtime definition is compared with (MEM-060 (4)).
const source::SourceLocation& defined_at(const clangbridge::Function& function) {
    return function.resource_contract.has_value() ? function.resource_contract->definition : function.location;
}

// The one definition Clang resolved with this identity in the analysis: a
// record carrying its body, where every such record of the identity carries
// the body of that same definition, as a verified forward declaration's and
// its verified definition's do (SPEC.md Annex D.1). Records of two places are
// two definitions, and the identity then names no one body.
const clangbridge::Function* defined(const clangbridge::TranslationUnit& unit, const std::string& symbol) {
    const clangbridge::Function* found = nullptr;
    for (const clangbridge::Function& function : unit.functions) {
        if (function.usr != symbol || !function.has_body) {
            continue;
        }
        if (found == nullptr) {
            found = &function;
        } else if (!(defined_at(*found) == defined_at(function))) {
            return nullptr;
        }
    }
    return found;
}

} // namespace

clangbridge::TerminationEvidences termination_evidence(const obligations::Program& program,
                                                       const std::vector<obligations::ObligationResult>& results,
                                                       const obligations::TrustClosure& closure,
                                                       const vir::Module& module,
                                                       const clangbridge::TranslationUnit& unit) {
    const auto claims = outright_claims(closure);
    clangbridge::TerminationEvidences established;
    for (const obligations::ContractVerification& contract : program.contracts) {
        if (contract.imported.has_value() || contract.abstract || contract.symbol.empty()) {
            continue;
        }
        clangbridge::TerminationEvidence evidence;
        evidence.name = contract.name;
        const vir::Function* function = function_of(module, contract.function);
        const clangbridge::Function* resolved = defined(unit, contract.symbol);
        const auto claim = claims.find(contract.function.value);
        if (resolved != nullptr) {
            evidence.definition = defined_at(*resolved);
        }
        if (function == nullptr || function->defined_elsewhere || !function->returned_value.has_value() ||
            resolved == nullptr) {
            evidence.refusal = "its verified body is not one definition of this unit";
        } else if (has_precondition(contract, *function)) {
            evidence.refusal = "it states a precondition, and termination proven under one does not hold for a "
                               "caller that does not establish it";
        } else if (claim == claims.end()) {
            evidence.refusal = "its contract is not proven in this compilation";
        } else if (!claim->second.first->total) {
            evidence.refusal = partial_because(program, contract);
        } else if (!claim->second.second.empty()) {
            evidence.refusal = claim->second.second;
        } else if (auto loops = measured_loops(program, results, contract, *function); !loops) {
            evidence.refusal = std::move(loops.error());
        } else {
            evidence.loops = std::move(*loops);
        }
        const auto [entry, fresh] = established.try_emplace(contract.symbol, evidence);
        if (!fresh) {
            entry->second.loops.clear();
            entry->second.refusal = "two verified definitions of the unit have its identity";
        }
    }
    return established;
}

} // namespace cppl::driver::detail
