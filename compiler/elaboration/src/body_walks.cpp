#include "body_walks.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"
#include "elaborate_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <type_traits>
#include <variant>
#include <vector>

namespace cppl::elaboration::detail {

// Every function a body calls, wherever the call stands: in a value, a
// condition, the rest of the body under a binding or a bound, a subscript's
// extent, or the arguments of a claim, which are never evaluated but must still
// be terms the formal core can state. Every node's children are visited, so a
// node kind added later is searched without being listed here.
void collect_callees(const vir::Expr& expr, std::vector<vir::SymbolId>& callees) {
    // A library summary is no function of this unit: what it states is a
    // trusted model assumption, recorded apart (RFC 0020 §6).
    // Nor is a validation's predicate probe: the program tests the value, and
    // what that establishes is RUNTIME-CHECKED, never a contract (SPEC.md
    // RUNTIMECHECK-011).
    // A call dispatched on the object's dynamic type may run any override of
    // its callee, so each is a function it calls (SPEC.md CLASS-016).
    if (const auto* call = std::get_if<vir::Call>(&expr.node);
        call != nullptr && !call->library.has_value() && !call->validation.has_value()) {
        callees.push_back(call->callee);
        callees.insert(callees.end(), call->dispatch.begin(), call->dispatch.end());
    }
    std::visit(
        [&callees](const auto& node) {
            if constexpr (requires { node.operands; }) {
                for (const vir::Expr& child : node.operands)
                    collect_callees(child, callees);
            }
            if constexpr (requires { node.arguments; }) {
                for (const vir::Expr& child : node.arguments)
                    collect_callees(child, callees);
            }
            if constexpr (requires { node.extent; }) {
                for (const vir::Expr& child : node.extent)
                    collect_callees(child, callees);
            }
            if constexpr (requires { node.body; }) {
                for (const vir::Expr& child : node.body)
                    collect_callees(child, callees);
            }
        },
        expr.node);
}

// The standard-library model a type is an instance of, recorded in `models`
// when it is one (RFC 0020 §10).
void note_model(const vir::Type& type, std::set<source::RepresentationKind>& models) {
    const source::RepresentationKind kind = type.representation.kind;
    if (source::is_sequence(kind) || source::is_product(kind) || kind == source::RepresentationKind::StdArray) {
        models.insert(kind);
    }
}

// Equality of a sum invokes the comparisons of the active payloads, which
// can themselves be library products or other sums.
static void comparison_models(const vir::Type& type, std::set<source::RepresentationKind>& models) {
    note_model(type, models);
    if (source::is_sum(type.representation.kind))
        models.insert(type.representation.kind);
    if (const auto* value = std::get_if<vir::ValueType>(&type.node)) {
        for (const auto& member : value->projections)
            comparison_models(member, models);
    }
}

// Every standard-library model an expression's values are instances of. Every
// node's children are visited, so a node kind added later is searched without
// being listed here.
void collect_models(const vir::Expr& expr, std::set<source::RepresentationKind>& models) {
    note_model(expr.type, models);
    if (const auto* call = std::get_if<vir::Call>(&expr.node); call != nullptr && call->library.has_value()) {
        models.insert(call->library->container);
        if (call->library->operation == source::LibraryOperation::SameValue && !call->arguments.empty())
            comparison_models(call->arguments.front().type, models);
    }
    std::visit(
        [&models](const auto& node) {
            if constexpr (requires { node.operands; }) {
                for (const vir::Expr& child : node.operands)
                    collect_models(child, models);
            }
            if constexpr (requires { node.arguments; }) {
                for (const vir::Expr& child : node.arguments)
                    collect_models(child, models);
            }
            if constexpr (requires { node.extent; }) {
                for (const vir::Expr& child : node.extent)
                    collect_models(child, models);
            }
            if constexpr (requires { node.body; }) {
                for (const vir::Expr& child : node.body)
                    collect_models(child, models);
            }
        },
        expr.node);
}

// Whether a body passes through an unsafe block anywhere. Every statement-like
// node keeps the rest of its path among its operands, so searching them finds
// every region whatever node a later change adds.
bool contains_unsafe_region(const vir::Expr& expr) {
    if (std::holds_alternative<vir::UnsafeRegion>(expr.node)) {
        return true;
    }
    return std::visit(
        [](const auto& node) {
            if constexpr (requires { node.operands; }) {
                return std::ranges::any_of(node.operands,
                                           [](const vir::Expr& child) { return contains_unsafe_region(child); });
            } else {
                return false;
            }
        },
        expr.node);
}

// SPEC: PURE-001, PURE-002, PURE-003, PURE-005, ARITH-011. The same
// TermLowering that reads a version in a contract can substitute its value
// in a definition. A path needing a capability, refinement crossing, or
// caller-visible write cannot be reduced to the returned term this way.
bool local_definition(const vir::Expr& expr) {
    if ((!expr.type.is_integer() && !expr.type.is_boolean()) || expr.type.is_domain() || expr.type.is_refined() ||
        expr.type.representation.kind != source::RepresentationKind::None) {
        return false;
    }
    return std::visit(
        [](const auto& node) {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, vir::ParameterRef> || std::is_same_v<Node, vir::IntLiteral>) {
                return true;
            } else if constexpr (std::is_same_v<Node, vir::PlaceRef>) {
                return node.place.root.kind == vir::PlaceRoot::Kind::Local && node.place.path.empty();
            } else if constexpr (std::is_same_v<Node, vir::PlaceVersion>) {
                return node.place.root.kind == vir::PlaceRoot::Kind::Local && node.place.path.empty() &&
                       node.operands.size() == 2 && !node.declared.is_refined() &&
                       node.declared == node.operands.front().type &&
                       std::ranges::all_of(node.operands, local_definition);
            } else if constexpr (std::is_same_v<Node, vir::Call>) {
                return node.effects.empty() && node.dispatch.empty() && !node.library && !node.validation &&
                       !node.formal_membership && !node.dependent_equality &&
                       std::ranges::all_of(node.arguments, local_definition);
            } else if constexpr (std::is_same_v<Node, vir::Binary> || std::is_same_v<Node, vir::Conditional> ||
                                 std::is_same_v<Node, vir::Negation> || std::is_same_v<Node, vir::Minus> ||
                                 std::is_same_v<Node, vir::Conversion>) {
                return std::ranges::all_of(node.operands, local_definition);
            } else {
                return false;
            }
        },
        expr.node);
}

namespace {

// `expr` with each read of a version `entry` binds replaced by the leaf
// parameter bound to it. False where it reads any other version.
bool read_from_parameters(vir::Expr& expr, const std::map<std::uint32_t, const vir::Expr*>& entry) {
    if (const auto* read = std::get_if<vir::PlaceRef>(&expr.node)) {
        const auto bound = entry.find(read->version);
        if (bound == entry.end()) {
            return false;
        }
        expr.node = bound->second->node;
        return true;
    }
    bool closed = true;
    std::visit(
        [&](auto& node) {
            const auto each = [&](std::vector<vir::Expr>& children) {
                for (vir::Expr& child : children) {
                    closed = closed && read_from_parameters(child, entry);
                }
            };
            if constexpr (requires { node.operands; }) {
                each(node.operands);
            }
            if constexpr (requires { node.arguments; }) {
                each(node.arguments);
            }
            if constexpr (requires { node.extent; }) {
                each(node.extent);
            }
            if constexpr (requires { node.body; }) {
                each(node.body);
            }
        },
        expr.node);
    return closed;
}

} // namespace

std::optional<vir::Expr> unchanged_object_value(const vir::Expr& body) {
    std::map<std::uint32_t, const vir::Expr*> entry;
    const vir::Expr* at = &body;
    while (const auto* bound = std::get_if<vir::PlaceVersion>(&at->node)) {
        if (bound->operands.size() != 2 || !std::holds_alternative<vir::ParameterRef>(bound->operands[0].node) ||
            !entry.emplace(bound->version, &bound->operands[0]).second) {
            return std::nullopt;
        }
        at = &bound->operands[1];
    }
    // The result, then each leaf at the version the function returns with,
    // in the order of the leaves, which are the first parameters.
    const auto* returned = std::get_if<vir::ReturnState>(&at->node);
    if (returned == nullptr || returned->operands.size() < 2) {
        return std::nullopt;
    }
    for (std::size_t index = 1; index < returned->operands.size(); ++index) {
        const auto* read = std::get_if<vir::PlaceRef>(&returned->operands[index].node);
        const auto bound = read != nullptr ? entry.find(read->version) : entry.end();
        if (bound == entry.end() || std::get<vir::ParameterRef>(bound->second->node).parameter != index - 1) {
            return std::nullopt;
        }
    }
    vir::Expr value = returned->operands.front();
    if (!read_from_parameters(value, entry)) {
        return std::nullopt;
    }
    return value;
}

namespace elaborator {

// The first call a resolved body makes, wherever it stands, to a function
// `modeled` does not admit, for a diagnostic to name: the function, and the
// default argument it stands in when it stands in one a call relies on, since
// no call there shows it (SPEC.md R.16). A library summary and a validation's
// probe are no function of this unit, as in `collect_callees`. A call
// dispatched on the object's dynamic type is found when an override it may
// run is not admitted, though its callee is.
const clangbridge::Call* first_unmodeled_call(const clangbridge::Expr& expr,
                                              const std::function<bool(const std::string&)>& modeled) {
    if (const auto* call = std::get_if<clangbridge::Call>(&expr.node);
        call != nullptr && !call->library.has_value() && !call->validation.has_value() &&
        (!modeled(call->callee_usr) || !std::ranges::all_of(call->dispatch, modeled))) {
        return call;
    }
    const clangbridge::Call* found = nullptr;
    const auto search = [&](const std::vector<clangbridge::Expr>& children) {
        for (const clangbridge::Expr& child : children) {
            if (found == nullptr) {
                found = first_unmodeled_call(child, modeled);
            }
        }
    };
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.operands; }) {
                search(node.operands);
            }
            if constexpr (requires { node.arguments; }) {
                search(node.arguments);
            }
            if constexpr (requires { node.extent; }) {
                search(node.extent);
            }
            if constexpr (requires { node.body; }) {
                search(node.body);
            }
        },
        expr.node);
    return found;
}

} // namespace elaborator

} // namespace cppl::elaboration::detail
