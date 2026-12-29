#pragma once

// DEP-006, DEP-009, PURE-005 to PURE-009, ARITH-011. A collection index
// carries typed scalar operations. Resolve calls against the same lowered
// definitions that elaboration must independently admit as total and pure.
// A contract, including one on another declaration, must never be bypassed.

#include "collect.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/source/storage.hpp"
#include "places.hpp"
#include "refinement_scope.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "symbols.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::clangbridge::detail {

struct IndexDefinitions {
    TranslationUnit& unit;
    RefinementScope scope;
    std::unordered_map<std::string, std::size_t> definitions;
    std::unordered_set<std::size_t> verified;
    const DistinctObjects* distinct = nullptr;
    const PointeeValues* pointees = nullptr;

    IndexDefinitions(const Collector& collector, TranslationUnit& resolved, const DistinctObjects* stated = nullptr,
                     const PointeeValues* spoken = nullptr)
        : unit(resolved),
          scope{collector.selection->refinements, {}},
          distinct(stated),
          pointees(spoken) {
        const auto& selection = *collector.selection;
        if (scope.empty())
            return;
        // Check every redeclaration before admitting a definition. A
        // precondition may be written on a different declaration entirely.
        verified.insert(selection.verified_offsets.begin(), selection.verified_offsets.end());
        std::unordered_set<std::size_t> requirements;
        for (const auto& clause : selection.clause_owners)
            requirements.insert(clause.function_offset);
        const auto guarded = [&](CXCursor cursor) {
            const auto offset = physical_offset(cursor);
            if (!verified.contains(offset))
                return;
            // A refined parameter contributes a premise even without an
            // explicit expects, including through a chain of type aliases.
            if (requirements.contains(offset) || std::ranges::any_of(parameters_of(cursor), [&](CXCursor parameter) {
                    return refinement_use(parameter, selection).has_value();
                }))
                scope.guarded.insert(symbol_of(cursor));
        };
        if (!verified.empty())
            std::ranges::for_each(collector.functions, guarded);
        for (const auto cursor : collector.selected) {
            guarded(cursor);
            const auto offset = physical_offset(cursor);
            const auto kind = clang_getCursorKind(cursor);
            if ((kind == CXCursor_FunctionDecl || (kind == CXCursor_CXXMethod && clang_CXXMethod_isStatic(cursor))) &&
                clang_isCursorDefinition(cursor) && std::ranges::contains(selection.pure_offsets, offset))
                definitions.emplace(symbol_of(cursor), offset);
        }
    }

    // A verified path cannot be expanded like a total scalar expression.
    // Keep the application until the contract builder decides whether it
    // has an established characterization (SPECEXPR-006).
    bool deferred(const Function& function) const {
        if (scope.guarded.contains(function.usr))
            return true;
        if (!verified.contains(definitions.at(function.usr)) || !function.returned_value)
            return false;
        const auto& node = function.returned_value->node;
        return std::holds_alternative<PlaceVersion>(node) || std::holds_alternative<Loop>(node) ||
               std::holds_alternative<Conditional>(node) || std::holds_alternative<CaseSplit>(node) ||
               std::holds_alternative<ReturnState>(node);
    }

    const Function* resolve(const Call& call) const {
        if (call.callee_usr.empty() || !call.effects.empty() || call.library || call.validation ||
            call.formal_membership || !call.dispatch.empty())
            return nullptr;
        const auto found = definitions.find(call.callee_usr);
        if (found == definitions.end())
            return nullptr;
        const auto* function = unit.find_at_offset(found->second);
        if (!function || function->usr != call.callee_usr || !function->primary_usr.empty() || !function->has_body ||
            function->body_rejection || function->hidden_state || function->written_effect || function->dispatch ||
            function->parameters.size() != call.arguments.size())
            return nullptr;
        // A pure marker selects a candidate only. The definition builder
        // checks purity, acyclicity and unconditional definedness separately.
        if (!deferred(*function))
            unit.required_index_definitions.try_emplace(function->usr, function->location);
        return function;
    }
};

// A definition's parameter positions are local to its declaration. Bind
// actuals in the caller first, then substitute their fully scoped trees.
// The membership lowerer already checks at most 4096 nodes per type. Charge
// copies here too so nested duplicating functions cannot grow unboundedly
// before reaching that check.
struct IndexExpansion {
    using Term = source::BoundIndex;
    using Op = source::IndexOperation;
    using Arguments = std::vector<Term>;

    std::size_t remaining = 4096;
    bool unfolded = false;

    bool charge(const Term& term, unsigned depth) {
        if (depth >= kMaxExpressionDepth || remaining == 0)
            return false;
        --remaining;
        return std::ranges::all_of(term.operands, [&](const Term& child) { return charge(child, depth + 1); });
    }

    static bool matches(const Type& type, const Term& term, bool allow_refined = false) {
        if ((!allow_refined && !type.refinements.empty()) || !type.representation.rejection.empty() ||
            type.bit_width != 0)
            return false;
        if (type.kind == TypeKind::Bool)
            return term.boolean;
        return type.kind == TypeKind::Int && !term.boolean && type.width == term.width &&
               type.is_signed == term.is_signed;
    }

    std::optional<Term> substitute(const Arguments& arguments, std::uint32_t position, const Type& type,
                                   unsigned depth) {
        if (position >= arguments.size() || !matches(type, arguments[position]) || !charge(arguments[position], depth))
            return std::nullopt;
        return arguments[position];
    }

    std::optional<Term> apply(const Call& call, const Signature& scope, const Term& target,
                              std::optional<std::uint32_t> self, const Arguments* outer, unsigned depth,
                              const auto& read) {
        const auto* function = scope.index_definitions ? scope.index_definitions->resolve(call) : nullptr;
        // A refined result has the scalar carrier checked here. Its
        // predicate remains an obligation of the verified definition.
        if (!function || !function->returned_value || remaining == 0)
            return std::nullopt;
        const bool guarded = scope.index_definitions->deferred(*function);
        if (!matches(function->result, target, guarded))
            return std::nullopt;
        --remaining;
        Arguments actuals;
        for (std::size_t i = 0; i < call.arguments.size(); ++i) {
            const auto& parameter = function->parameters[i];
            if (parameter.passing != source::ParameterPassing::Value)
                return std::nullopt;
            auto actual = read(call.arguments[i], scope, target.slot, self, *this, outer, depth + 1);
            if (!actual || !matches(parameter.type, *actual, guarded))
                return std::nullopt;
            actuals.push_back(std::move(*actual));
        }
        // A guarded call must survive until its application can be checked
        // in the actual telescope. In particular do not replace it with a
        // body which might ignore an argument or have no definedness sites.
        if (guarded) {
            Term applied = target;
            applied.operation = Op::GuardedCall;
            applied.callee = function->usr;
            applied.operands = std::move(actuals);
            return applied;
        }
        auto body = read(*function->returned_value, scope, target.slot, self, *this, &actuals, depth + 1);
        if (!body || !matches(function->result, *body))
            return std::nullopt;
        // A by-value call evaluates even an unused argument. For a computed
        // actual, retain its definedness before the body, even if the body
        // mentions it only on a short-circuited path. Machine integers and
        // bool are reflexive wherever defined. No fresh premise is assumed.
        for (auto& actual : actuals) {
            if (actual.operation == Op::Parameter || actual.operation == Op::Literal)
                continue;
            if (remaining < 3 || depth + 2 >= kMaxExpressionDepth)
                return std::nullopt;
            remaining -= 3;
            if (!charge(actual, depth + 2))
                return std::nullopt;
            ++depth;
            Term test{target.slot, 0, 1, false, true, Op::Equal};
            test.operands.push_back(actual);
            test.operands.push_back(std::move(actual));
            Term result = target;
            result.operation = Op::Select;
            result.operands.push_back(std::move(test));
            result.operands.push_back(std::move(*body));
            result.operands.push_back(target);
            result.operands.back().operation = Op::Literal;
            body = std::move(result);
        }
        unfolded = true;
        return body;
    }
};

} // namespace cppl::clangbridge::detail
