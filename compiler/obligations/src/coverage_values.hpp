#pragma once

// Independent enumeration of the value obligations of a partial VIR path.
// This pass does not call Conditions, definedness_sites, membership, or the
// obligation generator. It derives counts from the admitted VIR operations,
// resolved declarations and the path's call identities. It deliberately
// compares sites and multiplicities, not the mathematical proposition that
// lowering builds for each site.
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/math_domain.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"
#include "lowering.hpp"
#include "math_collections.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <type_traits>
#include <variant>
#include <vector>

namespace cppl::obligations::detail::coverage_values {

inline bool signed_machine(const vir::Type& type) {
    return type.is_integer() && !type.is_domain() && type.integer_type().is_signed;
}
inline bool natural(const vir::Type& type) {
    return type.is_domain() && !type.integer_type().is_signed;
}

// Inclusion of integer ranges without computing a signed shift or a maximum
// intermediate. A signed source always includes a negative value; an unsigned
// source fits a signed target only when the target has another bit.
inline bool conversion_owes(const vir::Type& to, const vir::Type& from, bool exact_store) {
    if (!to.is_integer() || !from.is_integer() || to.is_domain() || from.is_domain())
        return false;
    const auto dst = to.integer_type();
    const auto src = from.integer_type();
    if (!exact_store && !dst.is_signed)
        return false;
    if (src.is_signed != dst.is_signed)
        return src.is_signed || src.width >= dst.width;
    return src.width > dst.width;
}

// Every result is the number of distinct conditions the operation owes.
// Short-circuit guards affect the proposition, not the number of sites in a
// value expression; each evaluated expression is enumerated exactly once.
inline std::size_t own_definedness(const vir::Expr& expression) {
    if (std::holds_alternative<vir::InitializedRead>(expression.node))
        return 1;
    if (const auto* f = std::get_if<vir::Floating>(&expression.node)) {
        using Op = vir::Floating::Op;
        switch (f->op) {
            case Op::Div:
                return 2;
            case Op::Add:
            case Op::Sub:
            case Op::Mul:
            case Op::Neg:
            case Op::Truncate:
                return 1;
            case Op::Convert: {
                const auto* to = std::get_if<vir::FloatType>(&expression.type.node);
                const auto* from =
                    f->operands.size() == 1 ? std::get_if<vir::FloatType>(&f->operands.front().type.node) : nullptr;
                return !to || !from || to->width < from->width ? 1 : 0;
            }
            case Op::Literal:
            case Op::Equal:
            case Op::NotEqual:
            case Op::Less:
            case Op::LessEqual:
            case Op::Greater:
            case Op::GreaterEqual:
            case Op::FromInteger:
                return 0;
        }
    }
    if (const auto* binary = std::get_if<vir::Binary>(&expression.node)) {
        const bool sign = signed_machine(expression.type);
        switch (binary->op) {
            case vir::BinaryOp::Add:
            case vir::BinaryOp::Mul:
                return sign ? 1 : 0;
            case vir::BinaryOp::Sub:
                return static_cast<std::size_t>(sign || natural(expression.type));
            case vir::BinaryOp::Div:
            case vir::BinaryOp::Rem:
                return expression.type.is_integer() ? (sign ? 2 : 1) : 0;
            case vir::BinaryOp::ShiftLeft:
            case vir::BinaryOp::ShiftRight:
                if (!expression.type.is_integer())
                    return 0;
                return 1 + (sign && !binary->every_operand ? (binary->op == vir::BinaryOp::ShiftLeft ? 2 : 1) : 0);
            default:
                return 0;
        }
    }
    if (std::holds_alternative<vir::Minus>(expression.node))
        return signed_machine(expression.type) ? 1 : 0;
    if (const auto* cast = std::get_if<vir::Conversion>(&expression.node); cast && cast->operands.size() == 1) {
        const auto& from = cast->operands.front().type;
        return static_cast<std::size_t>(conversion_owes(expression.type, from, cast->stored || cast->enumerated)) +
               static_cast<std::size_t>(natural(expression.type) && !natural(from));
    }
    return 0;
}

// One membership obligation per crossing, no matter how many refinements or
// refined fields it conjoins. Core type admission is shared; no refinement
// proposition is lowered here. Unsupported aggregate projections do not add
// a condition in the admitted value model.
inline bool membership_required(const vir::Type& root) {
    std::vector<const vir::Type*> pending{&root};
    while (!pending.empty()) {
        const auto* type = pending.back();
        pending.pop_back();
        if (natural(*type) || !type->refinements.empty())
            return true;
        if (source::is_math_collection(type->representation.identity)) {
            const auto shape = math_collections::shape(*type);
            if (!shape || shape->family == source::MathDomain::Sequence)
                return true;
            const auto* signature = math_collections::signature((*shape->channels)[shape->slot]);
            if (!signature || !math_collections::finite_key_domain((*signature)[0]) ||
                math_collections::has_observational_equality((*signature)[0]))
                return true;
            pending.push_back(&(*signature)[0]);
            if (shape->family == source::MathDomain::Map)
                pending.push_back(&(*signature)[1]);
            continue;
        }
        if (type->is_value()) {
            const auto domain = core_type(*type);
            if (!domain || !domain->is_value())
                continue;
            for (const auto& member : std::get<vir::ValueType>(type->node).projections)
                if (core_type(member))
                    pending.push_back(&member);
        }
    }
    return false;
}

// Reconstruct the number of stated logical preconditions from the VIR
// declaration rather than count whatever the contract lowerer produced.
inline std::size_t declared_preconditions(const vir::Function& function) {
    if (!function.contract)
        return 0;
    std::size_t result = function.contract->preconditions.size();
    for (std::size_t i = function.constructed.value_or(0); i < function.parameters.size(); ++i)
        result += membership_required(function.parameters[i].type) ? 1U : 0U;
    if (!function.constructed)
        result += function.object_premises.size();
    return result;
}

// `applied` is told each call the walk passes: a body's calls owe their
// preconditions by `calls`, a specification's as applications.
template <class Owe, class Applied> void definedness(const vir::Expr& root, const Owe& owe, const Applied& applied) {
    std::vector<const vir::Expr*> pending{&root};
    while (!pending.empty()) {
        const auto* expression = pending.back();
        pending.pop_back();
        const auto visit = [&](const auto& children) {
            for (const auto& child : children)
                pending.push_back(&child);
        };
        if (const auto* conditional = std::get_if<vir::Conditional>(&expression->node)) {
            if (conditional->operands.size() == 3)
                visit(conditional->operands);
            continue;
        }
        if (const auto* bounded = std::get_if<vir::ElementBound>(&expression->node)) {
            visit(bounded->operands);
            visit(bounded->extent);
            owe(Origin::DefinedBehavior, expression->provenance.range);
            continue;
        }
        std::visit(
            [&](const auto& node) {
                using Node = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<Node, vir::Call>) {
                    applied(node);
                    visit(node.arguments);
                } else if constexpr (std::is_same_v<Node, vir::Binary> || std::is_same_v<Node, vir::Negation> ||
                                     std::is_same_v<Node, vir::Minus> || std::is_same_v<Node, vir::Conversion> ||
                                     std::is_same_v<Node, vir::Projection> || std::is_same_v<Node, vir::Element> ||
                                     std::is_same_v<Node, vir::FormalEquality> ||
                                     std::is_same_v<Node, vir::Aggregate> ||
                                     std::is_same_v<Node, vir::InitializedRead> ||
                                     std::is_same_v<Node, vir::Floating>) {
                    if constexpr (requires { node.operands; })
                        visit(node.operands);
                    else if constexpr (requires { node.arguments; })
                        visit(node.arguments);
                }
            },
            expression->node);
        for (std::size_t n = own_definedness(*expression); n != 0; --n)
            owe(Origin::DefinedBehavior, expression->provenance.range);
    }
}
template <class Owe> void definedness(const vir::Expr& root, const Owe& owe) {
    definedness(root, owe, [](const vir::Call&) {});
}

struct Declarations {
    const vir::Function& caller;
    const ContractVerification& contract;
    const Program& program;
    std::map<std::string, const vir::Function*> functions;
    std::map<std::string, std::size_t> contracts;

    Declarations(const vir::Module& module, const vir::Function& caller_, const ContractVerification& contract_,
                 const Program& program_)
        : caller(caller_),
          contract(contract_),
          program(program_) {
        for (const auto& function : module.functions)
            if (function.contract)
                functions.emplace(function.symbol.usr, &function);
        for (std::size_t i = 0; i < program.contracts.size(); ++i)
            contracts.emplace(program.contracts[i].symbol, i);
    }
};

// A specification combines its definedness conditions into one proposition. An
// application owes the preconditions its function states there (SPEC.md
// PURE-008), read from the declaration and not from what the generator
// recorded of it.
inline bool has_definedness(const vir::Expr& expr, const Declarations& declarations) {
    bool found = false;
    definedness(
        expr, [&](Origin, const auto&) { found = true; },
        [&](const vir::Call& call) {
            const auto applied = declarations.functions.find(call.callee.usr);
            found =
                found || (applied != declarations.functions.end() && !applied->second->contract->preconditions.empty());
        });
    return found;
}

inline std::size_t count_conditions(const vir::Expr& expr, const Declarations& declarations) {
    return (has_definedness(expr, declarations) ? 1U : 0U) + (membership_required(expr.type) ? 1U : 0U);
}

inline const vir::Capability* held_permission(const vir::Function& caller, const vir::Capability& required,
                                              std::uint32_t parameter) {
    const auto matches = [&](const vir::Capability& candidate) {
        return candidate.kind == required.kind && candidate.place.root.kind == vir::PlaceRoot::Kind::Parameter &&
               candidate.place.root.id == parameter && (!candidate.nullable || required.nullable);
    };
    if (caller.contract)
        for (const auto& candidate : caller.contract->capabilities)
            if (matches(candidate))
                return &candidate;
    for (const auto& use : caller.memory_uses)
        if (matches(use.requested))
            return &use.requested;
    return nullptr;
}

// Each declared capability and each actual storage region supplies its
// own bound. The default count for an omitted extent is one.
inline std::size_t capability_counts(const Declarations& declarations, const vir::Function& callee,
                                     const vir::Call& call) {
    const vir::Function& caller = declarations.caller;
    if (!callee.contract || !caller.contract)
        return 0;
    std::size_t count = 0;
    for (const auto& required : callee.contract->capabilities) {
        if (required.place.root.id >= call.arguments.size())
            continue; // malformed call is refused elsewhere
        if (!required.extent.empty())
            count += count_conditions(required.extent.front(), declarations);
        const auto& actual = call.arguments[required.place.root.id];
        if (required.nullable && required.extent.empty() &&
            actual.type.representation.kind == source::RepresentationKind::Pointer &&
            std::holds_alternative<vir::Aggregate>(actual.node)) {
            ++count; // VERIFIED-046. The guard must be inactive.
            continue;
        }
        const auto* passed = std::get_if<vir::ParameterRef>(&actual.node);
        bool region = actual.type.representation.kind == source::RepresentationKind::Span;
        if (region && required.extent.empty())
            continue; // the view's own elements
        if (const auto* handed = std::get_if<vir::Call>(&actual.node);
            handed && handed->library && handed->arguments.size() == 1 &&
            handed->library->operation == source::LibraryOperation::DataOf) {
            region = true;
            passed = std::get_if<vir::ParameterRef>(&handed->arguments.front().node);
        }
        if (region)
            ++count;
        if (!passed)
            continue;
        if (const auto* held = held_permission(caller, required, passed->parameter)) {
            if (!held->extent.empty())
                count += 1 + count_conditions(held->extent.front(), declarations);
            else if (!region)
                ++count;
        }
    }
    return count;
}

using CallSet = std::set<std::uint32_t>;

// Traverse call arguments before the call. A projection's only callable
// subject in the admitted VIR is a library payload read; local reads do not
// re-evaluate their originating expressions. The per-path set is inherited
// at branches, so a call result bound before a split is never owed twice.
template <class Owe>
void calls(const vir::Expr& root, const Declarations& declarations, CallSet& seen, const Owe& owe) {
    struct Pending {
        const vir::Expr* expr;
        bool emit;
    };
    std::vector<Pending> pending{{&root, false}};
    while (!pending.empty()) {
        const auto [expression, emit] = pending.back();
        pending.pop_back();
        if (const auto* call = std::get_if<vir::Call>(&expression->node)) {
            if (!emit) {
                pending.push_back({expression, true});
                for (auto arg = call->arguments.rbegin(); arg != call->arguments.rend(); ++arg)
                    pending.push_back({&*arg, false});
                continue;
            }
            const auto known = declarations.contracts.find(call->callee.usr);
            const auto declared = declarations.functions.find(call->callee.usr);
            const bool checked = call->validation || call->library || known != declarations.contracts.end();
            if (!checked || !seen.insert(expression->id.value).second)
                continue;
            std::size_t preconditions = 0;
            if (call->validation) {
                // The runtime test has no logical precondition.
            } else if (call->library) {
                if (const auto* summary = declarations.program.library_summary(call->callee.usr))
                    preconditions = summary->preconditions.size();
            } else {
                // A successfully resolved verified call must name a VIR
                // declaration. Its local/imported plan is not the authority
                // for how many preconditions that declaration states.
                if (declared != declarations.functions.end())
                    preconditions = declared_preconditions(*declared->second) +
                                    capability_counts(declarations, *declared->second, *call);
                else
                    preconditions = declarations.program.contracts[known->second].preconditions.size();
                const auto recursive = [&](const std::string& symbol) {
                    const auto target = declarations.contracts.find(symbol);
                    return target != declarations.contracts.end() &&
                           std::ranges::contains(declarations.contract.recursion, target->second);
                };
                // A dispatched call recurses where any override it may run does.
                if (recursive(call->callee.usr) || std::ranges::any_of(call->dispatch, recursive, &vir::SymbolId::usr))
                    owe(Origin::CallDescent, expression->provenance.range);
            }
            for (; preconditions > 0; --preconditions)
                owe(Origin::CallPrecondition, expression->provenance.range);
            for (const auto& effect : call->effects)
                if (membership_required(effect.declared))
                    owe(Origin::RefinementIntroduction, expression->provenance.range);
            continue;
        }
        const auto visit = [&](const auto& children) {
            for (auto child = children.rbegin(); child != children.rend(); ++child)
                pending.push_back({&*child, false});
        };
        std::visit(
            [&](const auto& node) {
                using Node = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<Node, vir::Projection>) {
                    const vir::Expr* subject = node.operands.empty() ? nullptr : &node.operands.front();
                    while (subject && std::holds_alternative<vir::Projection>(subject->node)) {
                        const auto& inner = std::get<vir::Projection>(subject->node).operands;
                        subject = inner.empty() ? nullptr : &inner.front();
                    }
                    const auto* read = subject ? std::get_if<vir::Call>(&subject->node) : nullptr;
                    if (read && read->library)
                        pending.push_back({subject, false});
                } else if constexpr (std::is_same_v<Node, vir::ElementBound>) {
                    visit(node.operands);
                    visit(node.extent);
                } else if constexpr (std::is_same_v<Node, vir::ReturnState> ||
                                     std::is_same_v<Node, vir::UnknownVersion> ||
                                     std::is_same_v<Node, vir::PlaceVersion> || std::is_same_v<Node, vir::Binary> ||
                                     std::is_same_v<Node, vir::Negation> || std::is_same_v<Node, vir::Minus> ||
                                     std::is_same_v<Node, vir::Conversion> || std::is_same_v<Node, vir::Floating> ||
                                     std::is_same_v<Node, vir::Aggregate> ||
                                     std::is_same_v<Node, vir::InitializedRead> ||
                                     std::is_same_v<Node, vir::Conditional> || std::is_same_v<Node, vir::Loop> ||
                                     std::is_same_v<Node, vir::Iterate> || std::is_same_v<Node, vir::ExceptionalEdge> ||
                                     std::is_same_v<Node, vir::ExceptionalExit> ||
                                     std::is_same_v<Node, vir::CaseSplit> || std::is_same_v<Node, vir::UnsafeRegion>) {
                    if constexpr (requires { node.operands; })
                        visit(node.operands);
                    else if constexpr (requires { node.arguments; })
                        visit(node.arguments);
                }
            },
            expression->node);
    }
}

template <class Owe>
void evaluated(const vir::Expr& expression, const Declarations& declarations, CallSet& seen, const Owe& owe) {
    definedness(expression, owe);
    calls(expression, declarations, seen, owe);
}

} // namespace cppl::obligations::detail::coverage_values
