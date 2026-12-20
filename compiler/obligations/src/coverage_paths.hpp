#pragma once

// Independent structural derivation of the mandatory path obligations of a
// partial contract. No calls to Conditions or obligation emission. Value
// operations are enumerated by the separate coverage_values traversal.
#include "coverage_values.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <tuple>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

struct PathCoverageError {
    source::SourceLocation location;
    std::string message;
};

namespace coverage_paths {
using Key = std::tuple<Origin, std::string, std::uint32_t, std::uint32_t, std::size_t, std::size_t>;
inline Key key(Origin origin, const source::SourceRange& range) {
    return {origin, range.begin.file, range.begin.line, range.begin.column, range.span.offset, range.span.length};
}
inline source::SourceLocation location(const Key& k) {
    return {std::get<1>(k), std::get<2>(k), std::get<3>(k)};
}
inline bool structural(Origin origin) {
    switch (origin) {
        case Origin::ReturnPath:
        case Origin::LoopEntry:
        case Origin::LoopPreservation:
        case Origin::LoopDescent:
        case Origin::ElementBounds:
        case Origin::ImpossiblePath:
        case Origin::OmittedCase:
        case Origin::DefinedBehavior:
        case Origin::RefinementIntroduction:
        case Origin::CallPrecondition:
        case Origin::CallDescent:
            return true;
        default:
            return false;
    }
}

// A persistent loop context avoids copying the enclosing stack for every
// branch. Indices remain valid across reallocation of the context vector.
struct LoopScope {
    const vir::Loop* loop;
    std::optional<std::size_t> parent;
};
struct Work {
    const vir::Expr* expr;
    std::optional<std::size_t> scope;
    coverage_values::CallSet calls;
};
struct Inventory {
    std::map<Key, std::size_t> counts;
    std::optional<PathCoverageError> error;
};

inline Inventory derive(const vir::Expr& root, const coverage_values::Declarations& declarations) {
    Inventory out;
    std::vector<LoopScope> scopes;
    std::vector<Work> pending{{&root, std::nullopt, {}}};
    const auto owe = [&](Origin origin, const source::SourceRange& range) {
        ++out.counts[key(origin, range)];
    };
    if (declarations.caller.contract) {
        const auto entry = [&](const vir::Expr& expr) {
            if (coverage_values::has_definedness(expr, declarations))
                owe(Origin::DefinedBehavior, expr.provenance.range);
            if (coverage_values::membership_required(expr.type))
                owe(Origin::RefinementIntroduction, expr.provenance.range);
        };
        for (const auto& capability : declarations.caller.contract->capabilities) {
            if (capability.extent.empty())
                continue;
            entry(capability.extent.front());
            owe(Origin::CallPrecondition, capability.extent.front().provenance.range);
        }
        for (const auto& use : declarations.caller.memory_uses) {
            const auto& grant = use.requested;
            const source::SourceRange site{grant.location, {}};
            owe(Origin::CallPrecondition, site);
            for (const auto& law : declarations.program.memory_rules)
                if (law.name == grant.trusted_law)
                    out.counts[key(Origin::CallPrecondition, site)] +=
                        law.dependent_parameters.size() + (law.premise ? 1U : 0U);
            if (!grant.extent.empty()) {
                const auto& count = grant.extent.front();
                if (coverage_values::has_definedness(count, declarations))
                    owe(Origin::DefinedBehavior, site);
                if (coverage_values::membership_required(count.type))
                    owe(Origin::RefinementIntroduction, site);
            }
        }
        for (const auto& measure : declarations.caller.contract->measures)
            entry(measure);
    }
    while (!pending.empty()) {
        auto [expr, scope, calls] = std::move(pending.back());
        pending.pop_back();
        const auto& range = expr->provenance.range;
        const auto malformed = [&](std::string reason) {
            out.error = PathCoverageError{range.begin, std::move(reason)};
        };
        const auto descend = [&](const vir::Expr& child) {
            pending.push_back({&child, scope, calls});
        };
        const auto evaluate = [&](const vir::Expr& value) {
            coverage_values::evaluated(value, declarations, calls, owe);
        };
        if (const auto* unknown = std::get_if<vir::UnknownVersion>(&expr->node)) {
            if (unknown->operands.size() != 1)
                malformed("invalid mutation continuation");
            else
                descend(unknown->operands.front());
        } else if (const auto* returned = std::get_if<vir::ReturnState>(&expr->node)) {
            if (returned->operands.empty())
                malformed("invalid return state");
            else {
                evaluate(returned->operands.front());
                owe(Origin::ReturnPath, range);
            }
        } else if (const auto* place = std::get_if<vir::PlaceVersion>(&expr->node)) {
            if (place->operands.size() != 2)
                malformed("invalid local continuation");
            else {
                evaluate(place->operands[0]);
                if (coverage_values::membership_required(place->declared))
                    owe(Origin::RefinementIntroduction, place->operands[0].provenance.range);
                descend(place->operands[1]);
            }
        } else if (const auto* bound = std::get_if<vir::ElementBound>(&expr->node)) {
            if (bound->operands.size() != 2 || bound->extent.size() != 1)
                malformed("invalid element bound");
            else {
                evaluate(bound->operands[0]);
                evaluate(bound->extent.front());
                const auto& index = bound->operands[0].provenance.range;
                owe(Origin::ElementBounds, index.begin.is_valid() ? index : range);
                descend(bound->operands[1]);
            }
        } else if (const auto* condition = std::get_if<vir::Conditional>(&expr->node)) {
            if (condition->operands.size() != 3)
                malformed("invalid conditional");
            else {
                evaluate(condition->operands[0]);
                descend(condition->operands[2]);
                descend(condition->operands[1]);
            }
        } else if (const auto* loop_node = std::get_if<vir::Loop>(&expr->node)) {
            const auto carried = loop_node->heads.size();
            const auto n = loop_node->operands.size();
            // Subtract from the actual size before adding any indices.
            if (carried > n || loop_node->invariants > n - carried ||
                loop_node->measures >= n - carried - loop_node->invariants ||
                n - carried - loop_node->invariants - loop_node->measures != 1) {
                malformed("invalid loop layout");
            } else {
                for (std::size_t i = 0; i < carried; ++i)
                    if (coverage_values::membership_required(loop_node->operands[i].type))
                        owe(Origin::RefinementIntroduction, range);
                for (std::size_t i = 0; i < loop_node->invariants; ++i)
                    owe(Origin::LoopEntry, loop_node->operands[carried + i].provenance.range);
                scopes.push_back({loop_node, scope});
                pending.push_back({&loop_node->operands.back(), scopes.size() - 1, std::move(calls)});
            }
        } else if (const auto* iteration = std::get_if<vir::Iterate>(&expr->node)) {
            auto index = scope;
            while (index && scopes[*index].loop->loop != iteration->loop)
                index = scopes[*index].parent;
            if (!index)
                malformed("iteration outside active loop");
            else {
                const auto& loop = *scopes[*index].loop;
                if (loop.heads.size() != iteration->operands.size())
                    malformed("invalid iteration arity");
                else {
                    for (std::size_t i = 0; i < loop.heads.size(); ++i)
                        if (coverage_values::membership_required(loop.operands[i].type))
                            owe(Origin::RefinementIntroduction, range);
                    for (std::size_t i = 0; i < loop.invariants; ++i)
                        owe(Origin::LoopPreservation, range);
                    if (loop.measures != 0)
                        owe(Origin::LoopDescent, loop.operands[loop.heads.size() + loop.invariants].provenance.range);
                }
            }
        } else if (const auto* contradiction = std::get_if<vir::PathContradiction>(&expr->node)) {
            owe(contradiction->omitted ? Origin::OmittedCase : Origin::ImpossiblePath, range);
        } else if (const auto* split = std::get_if<vir::CaseSplit>(&expr->node)) {
            const auto n = split->operands.size();
            if (n == 0 || split->discriminators > n - 1 || split->arms.size() != n - 1 - split->discriminators ||
                split->arms.empty()) {
                malformed("invalid case arm layout");
            } else {
                // Exactly one visit per arm, irrespective of lowering's
                // discriminator order. Do not visit selector expressions.
                for (std::size_t i = n; i > 1 + split->discriminators; --i)
                    descend(split->operands[i - 1]);
            }
        } else if (const auto* edge = std::get_if<vir::ExceptionalEdge>(&expr->node)) {
            if (edge->operands.size() != 2)
                malformed("invalid exceptional edge");
            else {
                descend(edge->operands[1]);
                descend(edge->operands[0]);
            }
        } else if (const auto* exit = std::get_if<vir::ExceptionalExit>(&expr->node)) {
            // The thrown expression is evaluated before the exception exists.
            for (const auto& operand : exit->operands)
                evaluate(operand);
        } else if (const auto* unsafe = std::get_if<vir::UnsafeRegion>(&expr->node)) {
            if (unsafe->operands.size() != 1)
                malformed("invalid unsafe continuation");
            else
                descend(unsafe->operands.front());
        } else {
            evaluate(*expr);
            owe(Origin::ReturnPath, range);
        }
        if (out.error)
            break;
    }
    return out;
}
} // namespace coverage_paths

// Multiset comparison rather than a set of source locations: two distinct
// visits may have exactly the same range, including implicit source ranges.
// A duplicate reference cannot be used to satisfy two expected claims.
inline std::vector<PathCoverageError> partial_path_coverage(const vir::Module& module, const vir::Function& function,
                                                            const ContractVerification& contract,
                                                            const Program& program) {
    using namespace coverage_paths;
    if (!function.returned_value)
        return {};
    const coverage_values::Declarations declarations(module, function, contract, program);
    auto expected = derive(*function.returned_value, declarations);
    if (expected.error)
        return {*expected.error};
    std::map<Key, std::size_t> actual;
    std::map<std::size_t, bool> seen;
    std::vector<PathCoverageError> errors;
    for (const auto& condition : contract.conditions) {
        if (condition.obligation >= program.obligations.size())
            continue; // outer accounting reports this
        const auto& obligation = program.obligations[condition.obligation];
        if (!structural(obligation.origin))
            continue;
        if (!seen.emplace(condition.obligation, true).second) {
            errors.push_back({obligation.range.begin, "duplicate structural condition reference"});
            continue;
        }
        ++actual[key(obligation.origin, obligation.range)];
    }
    for (const auto& [k, n] : expected.counts) {
        const auto found = actual[k];
        if (n != found)
            errors.push_back({location(k), "expected " + std::to_string(n) + " " + describe(std::get<0>(k)) +
                                               " path obligations, found " + std::to_string(found)});
        actual.erase(k);
    }
    for (const auto& [k, n] : actual)
        errors.push_back({location(k), "unexpected structural path obligations: " + describe(std::get<0>(k)) + " (" +
                                           std::to_string(n) + ")"});
    return errors;
}
} // namespace cppl::obligations::detail
