#include "walks.hpp"

#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"

#include <algorithm>
#include <set>
#include <string>
#include <type_traits>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

// The calls an expression evaluates, in evaluation order. A read of a local is
// not one of them: the call its value came from was evaluated where the local
// was written, and is collected there.
void collect_calls(const vir::Expr& expression, const Contracts& contracts, std::vector<const vir::Expr*>& calls) {
    if (const auto* call = std::get_if<vir::Call>(&expression.node)) {
        // A proof-only refinement application is not evaluated on a runtime
        // path, including any pure calls in its index tuple.
        if (call->formal_membership)
            return;
        for (const auto& argument : call->arguments) {
            collect_calls(argument, contracts, calls);
        }
        // A library call is evaluated like a verified one, against its
        // trusted summary rather than a contract (RFC 0020 §6), and so is a
        // validation, against the test it performs (SPEC.md RUNTIMECHECK-011).
        if (contracts.contains(call->callee.usr) || call->library.has_value() || call->validation.has_value()) {
            calls.push_back(&expression);
        }
    } else if (const auto* returned = std::get_if<vir::ReturnState>(&expression.node)) {
        for (const auto& operand : returned->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* unknown = std::get_if<vir::UnknownVersion>(&expression.node)) {
        for (const auto& operand : unknown->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* bound = std::get_if<vir::PlaceVersion>(&expression.node)) {
        for (const auto& operand : bound->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* bounded = std::get_if<vir::ElementBound>(&expression.node)) {
        // The extent is a term of its own, so a call inside it is a call this
        // body makes and must be collected with the rest.
        for (const auto& extent : bounded->extent)
            collect_calls(extent, contracts, calls);
        for (const auto& operand : bounded->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* binary = std::get_if<vir::Binary>(&expression.node)) {
        for (const auto& operand : binary->operands) {
            collect_calls(operand, contracts, calls);
        }
    } else if (const auto* negation = std::get_if<vir::Negation>(&expression.node)) {
        for (const auto& operand : negation->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* minus = std::get_if<vir::Minus>(&expression.node)) {
        for (const auto& operand : minus->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* conversion = std::get_if<vir::Conversion>(&expression.node)) {
        for (const auto& operand : conversion->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* floating = std::get_if<vir::Floating>(&expression.node)) {
        for (const auto& operand : floating->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* aggregate = std::get_if<vir::Aggregate>(&expression.node)) {
        for (const auto& operand : aggregate->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* projection = std::get_if<vir::Projection>(&expression.node)) {
        // A member of a payload a library summary reads, as `(*o).count`, is
        // a member of the value that summary's call returns. Any other
        // projection's subject is a value read, never a call.
        const vir::Expr* subject = projection->operands.empty() ? nullptr : &projection->operands.front();
        while (subject != nullptr && std::holds_alternative<vir::Projection>(subject->node)) {
            const auto& inner = std::get<vir::Projection>(subject->node).operands;
            subject = inner.empty() ? nullptr : &inner.front();
        }
        const auto* read = subject == nullptr ? nullptr : std::get_if<vir::Call>(&subject->node);
        if (read != nullptr && read->library.has_value()) {
            collect_calls(*subject, contracts, calls);
        }
    } else if (const auto* checked = std::get_if<vir::InitializedRead>(&expression.node)) {
        for (const auto& operand : checked->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* branch = std::get_if<vir::Conditional>(&expression.node)) {
        for (const auto& operand : branch->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* loop = std::get_if<vir::Loop>(&expression.node)) {
        for (const auto& operand : loop->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* next = std::get_if<vir::Iterate>(&expression.node)) {
        for (const auto& operand : next->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* edge = std::get_if<vir::ExceptionalEdge>(&expression.node)) {
        // Both continuations need their callees and library summaries before
        // the path walk checks them independently (SPEC.md EXCEPT-001).
        for (const auto& operand : edge->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* thrown = std::get_if<vir::ExceptionalExit>(&expression.node)) {
        for (const auto& operand : thrown->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* split = std::get_if<vir::CaseSplit>(&expression.node)) {
        for (const auto& operand : split->operands)
            collect_calls(operand, contracts, calls);
    } else if (const auto* region = std::get_if<vir::UnsafeRegion>(&expression.node)) {
        // The block's own calls are not lowered; these are the path's after it.
        for (const auto& operand : region->operands)
            collect_calls(operand, contracts, calls);
    }
}

// Whether the condition selecting a path makes a verified call. The total walk
// lowers such a call to its callee's definition and supposes nothing its
// contract proves, so no fact of that contract would reach an obligation the
// path owes; the conditions walk supposes the postcondition where the call is
// made (SPEC.md RUNTIMECHECK-006, VERIFIED-014).
bool calls_in_condition(const vir::Expr& expression, const Contracts& contracts) {
    bool found = false;
    const auto visit = [&](const auto& operands) {
        for (const auto& operand : operands) {
            found = found || calls_in_condition(operand, contracts);
        }
    };
    std::visit(
        [&](const auto& node) {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, vir::Call>) {
                visit(node.arguments);
            } else if constexpr (std::is_same_v<Node, vir::ElementBound>) {
                visit(node.extent);
                visit(node.operands);
            } else if constexpr (std::is_same_v<Node, vir::Conditional>) {
                std::vector<const vir::Expr*> calls;
                collect_calls(node.operands.front(), contracts, calls);
                found = std::ranges::any_of(calls, [](const vir::Expr* site) {
                    const auto& call = std::get<vir::Call>(site->node);
                    return !call.library.has_value() && !call.validation.has_value();
                });
                visit(node.operands);
            } else if constexpr (requires { node.operands; }) {
                visit(node.operands);
            }
        },
        expression.node);
    return found;
}

bool requires_conditions(const vir::Expr& expression) {
    if (std::holds_alternative<vir::Loop>(expression.node) ||
        std::holds_alternative<vir::ReturnState>(expression.node) ||
        std::holds_alternative<vir::UnknownVersion>(expression.node) ||
        // A bound states an obligation, which only the path walk emits.
        std::holds_alternative<vir::ElementBound>(expression.node) ||
        // So does a path claimed not to occur, which also has no value.
        std::holds_alternative<vir::PathContradiction>(expression.node) ||
        // So does a read of a local that may not have been assigned.
        std::holds_alternative<vir::InitializedRead>(expression.node) ||
        // A path that throws ends without a value, and only the walk knows it.
        std::holds_alternative<vir::ExceptionalExit>(expression.node) ||
        // So does a statement that may throw: its two continuations are paths.
        std::holds_alternative<vir::ExceptionalEdge>(expression.node) ||
        // A case split is paths, one per state, and no value.
        std::holds_alternative<vir::CaseSplit>(expression.node) ||
        // An unsafe block is not modeled, so no term states what it does.
        std::holds_alternative<vir::UnsafeRegion>(expression.node)) {
        return true;
    }
    if (const auto* bound = std::get_if<vir::PlaceVersion>(&expression.node)) {
        return std::ranges::any_of(bound->operands, requires_conditions);
    }
    if (const auto* branch = std::get_if<vir::Conditional>(&expression.node)) {
        // The core selects between integers, so no term states which of two
        // values of another type a body returns: each path returns its own.
        return expression.type.is_float() || expression.type.is_value() ||
               std::ranges::any_of(branch->operands, requires_conditions);
    }
    return false;
}

void collect_callees(const vir::Expr& expr, std::set<std::string>& callees) {
    if (const auto* call = std::get_if<vir::Call>(&expr.node)) {
        if (!call->formal_membership)
            callees.insert(call->callee.usr);
        for (const vir::Expr& argument : call->arguments) {
            collect_callees(argument, callees);
        }
        return;
    }
    if (const auto* binary = std::get_if<vir::Binary>(&expr.node)) {
        for (const vir::Expr& operand : binary->operands) {
            collect_callees(operand, callees);
        }
    }
    if (const auto* branch = std::get_if<vir::Conditional>(&expr.node)) {
        for (const auto& operand : branch->operands)
            collect_callees(operand, callees);
    }
    if (const auto* edge = std::get_if<vir::ExceptionalEdge>(&expr.node)) {
        for (const auto& operand : edge->operands)
            collect_callees(operand, callees);
    }
    if (const auto* bound = std::get_if<vir::PlaceVersion>(&expr.node)) {
        for (const auto& operand : bound->operands)
            collect_callees(operand, callees);
    }
    if (const auto* negation = std::get_if<vir::Negation>(&expr.node)) {
        for (const auto& operand : negation->operands)
            collect_callees(operand, callees);
    }
    if (const auto* minus = std::get_if<vir::Minus>(&expr.node)) {
        for (const auto& operand : minus->operands)
            collect_callees(operand, callees);
    }
    if (const auto* conversion = std::get_if<vir::Conversion>(&expr.node)) {
        for (const auto& operand : conversion->operands)
            collect_callees(operand, callees);
    }
    if (const auto* floating = std::get_if<vir::Floating>(&expr.node)) {
        for (const auto& operand : floating->operands)
            collect_callees(operand, callees);
    }
    if (const auto* aggregate = std::get_if<vir::Aggregate>(&expr.node)) {
        for (const auto& operand : aggregate->operands)
            collect_callees(operand, callees);
    }
    if (const auto* projection = std::get_if<vir::Projection>(&expr.node)) {
        for (const auto& operand : projection->operands)
            collect_callees(operand, callees);
    }
    if (const auto* checked = std::get_if<vir::InitializedRead>(&expr.node)) {
        for (const auto& operand : checked->operands)
            collect_callees(operand, callees);
    }
    if (const auto* loop = std::get_if<vir::Loop>(&expr.node)) {
        for (const auto& operand : loop->operands)
            collect_callees(operand, callees);
    }
    if (const auto* next = std::get_if<vir::Iterate>(&expr.node)) {
        for (const auto& operand : next->operands)
            collect_callees(operand, callees);
    }
}

namespace {

bool floating_type(const vir::Type& type) {
    if (type.is_float()) {
        return true;
    }
    const auto* value = std::get_if<vir::ValueType>(&type.node);
    return value != nullptr && std::ranges::any_of(value->projections, floating_type);
}

bool floating_expression(const vir::Expr& expression) {
    if (floating_type(expression.type) || std::holds_alternative<vir::Floating>(expression.node)) {
        return true;
    }
    return std::visit(
        [](const auto& node) {
            const auto any = [](const std::vector<vir::Expr>& children) {
                return std::ranges::any_of(children, floating_expression);
            };
            bool found = false;
            if constexpr (requires { node.operands; }) {
                found = found || any(node.operands);
            }
            if constexpr (requires { node.arguments; }) {
                found = found || any(node.arguments);
            }
            if constexpr (requires { node.extent; }) {
                found = found || any(node.extent);
            }
            if constexpr (requires { node.body; }) {
                found = found || any(node.body);
            }
            if constexpr (requires { node.binders; }) {
                found = found || std::ranges::any_of(node.binders, floating_type);
            }
            if constexpr (requires { node.value_type; }) {
                found = found || floating_type(node.value_type);
            }
            return found;
        },
        expression.node);
}

} // namespace

bool mentions_floating(const vir::Function& function) {
    if (floating_type(function.result) || std::ranges::any_of(function.parameters, [](const vir::Parameter& parameter) {
            return floating_type(parameter.type);
        })) {
        return true;
    }
    if (function.returned_value.has_value() && floating_expression(*function.returned_value)) {
        return true;
    }
    const auto contract = [](const vir::Contract& stated) {
        return std::ranges::any_of(stated.preconditions, floating_expression) ||
               floating_expression(stated.postcondition);
    };
    return function.contract.has_value() && contract(*function.contract);
}

} // namespace cppl::obligations::detail
