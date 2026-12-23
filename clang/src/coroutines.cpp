#include "coroutines.hpp"

#include "library_functions.hpp"
#include "noexcept_bodies.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

// SPEC: EXPR-030, CONSTRUCT-082 through CONSTRUCT-084. Validate the selected
// protocol, including the implicit operations of Clang's CoroutineBodyStmt.
namespace cppl::clangbridge::detail {
namespace {
using bridge::children_of;
using bridge::strip_parens;
using bridge::take;

CXCursor record_of(CXType type) {
    return clang_getCursorDefinition(clang_getTypeDeclaration(clang_getCanonicalType(type)));
}

bool never_suspends(CXType type) {
    const auto record = record_of(type);
    return clang_getCursorKind(record) == CXCursor_StructDecl && in_std(record) &&
           clang_Location_isInSystemHeader(clang_getCursorLocation(record)) &&
           take(clang_getCursorSpelling(record)) == "suspend_never";
}

// No bases, constructors, destruction, overloaded allocation, await_transform,
// mutable promise state, or extra methods with hidden protocol semantics.
bool stateless(CXCursor record) {
    if (clang_getCursorKind(record) != CXCursor_StructDecl || !clang_isPODType(clang_getCursorType(record)))
        return false;
    return std::ranges::all_of(children_of(record), [](CXCursor item) {
        return clang_getCursorKind(item) == CXCursor_CXXMethod && !clang_CXXMethod_isVirtual(item) &&
               !clang_CXXMethod_isStatic(item) && !clang_Cursor_hasAttrs(item) &&
               take(clang_getCursorSpelling(item)) != "await_transform" &&
               !take(clang_getCursorSpelling(item)).starts_with("operator");
    });
}

bool unsigned_value(CXType type) {
    return type.kind == CXType_UInt && !clang_isVolatileQualifiedType(type);
}

bool frame_input(CXCursor parameter) {
    const auto type = clang_getCursorType(parameter);
    if (unsigned_value(type))
        return true;
    const auto record = record_of(type);
    if (clang_getCursorKind(record) != CXCursor_StructDecl || !clang_isPODType(type) ||
        clang_isVolatileQualifiedType(type))
        return false;
    return std::ranges::all_of(children_of(record), [](CXCursor field) {
        return clang_getCursorKind(field) == CXCursor_FieldDecl && !clang_Cursor_isBitField(field) &&
               !clang_Cursor_hasAttrs(field) && unsigned_value(clang_getCursorType(field));
    });
}

// Only unsigned arithmetic on the frame copies. In particular a discarded
// yield operand cannot introduce a call, mutation, reference or an unwind.
bool value_tree(CXCursor cursor, const Signature& signature, unsigned depth) {
    if (depth >= kMaxExpressionDepth)
        return false;
    switch (clang_getCursorKind(cursor)) {
        case CXCursor_IntegerLiteral:
            return unsigned_value(clang_getCursorType(cursor));
        case CXCursor_DeclRefExpr:
            return std::ranges::any_of(signature.parameters, [&](CXCursor p) {
                return clang_equalCursors(p, clang_getCursorReferenced(cursor));
            });
        case CXCursor_MemberRefExpr:
            if (clang_getCursorKind(clang_getCursorReferenced(cursor)) != CXCursor_FieldDecl)
                return false;
            break;
        case CXCursor_BinaryOperator:
            if (clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Assign)
                return false;
            break;
        case CXCursor_ParenExpr:
        case CXCursor_UnexposedExpr:
            if (!bridge::enclosed_operand(cursor))
                return false;
            break;
        default:
            return false;
    }
    const auto parts = children_of(cursor);
    return unsigned_value(clang_getCursorType(cursor)) && !parts.empty() &&
           std::ranges::all_of(parts, [&](CXCursor part) { return value_tree(part, signature, depth + 1); });
}

// Inspect the definition of the exact selected method. A verified method
// could have extra entry obligations, so it cannot use this structural model.
std::optional<CXCursor> method_body(CXCursor call, CXCursor record, std::string_view name, int arity,
                                    const Signature& signature) {
    const auto method = clang_getCursorReferenced(call);
    if (clang_getCursorKind(call) != CXCursor_CallExpr || clang_getCursorKind(method) != CXCursor_CXXMethod ||
        !clang_equalCursors(clang_getCursorSemanticParent(method), record) ||
        take(clang_getCursorSpelling(method)) != name || !declared_non_throwing(method) ||
        clang_Cursor_getNumArguments(method) != arity || clang_Cursor_getNumArguments(call) != arity ||
        clang_Cursor_isVariadic(method) || !signature.verified ||
        std::ranges::contains(*signature.verified, physical_offset(clang_getCanonicalCursor(method))))
        return std::nullopt;
    const auto parts = children_of(method);
    if (parts.empty() || clang_getCursorKind(parts.back()) != CXCursor_CompoundStmt)
        return std::nullopt;
    return parts.back();
}

std::optional<CXCursor> returned(const std::optional<CXCursor>& body) {
    if (!body)
        return std::nullopt;
    const auto statements = children_of(*body);
    if (statements.size() != 1 || clang_getCursorKind(statements.front()) != CXCursor_ReturnStmt)
        return std::nullopt;
    const auto values = children_of(statements.front());
    if (values.size() != 1)
        return std::nullopt;
    return values.front();
}

bool returns_false(const std::optional<CXCursor>& body) {
    const auto value = returned(body);
    if (!value || clang_getCursorKind(*value) != CXCursor_CXXBoolLiteralExpr)
        return false;
    CXEvalResult result = clang_Cursor_Evaluate(*value);
    if (!result)
        return false;
    const bool zero = clang_EvalResult_getKind(result) == CXEval_Int && clang_EvalResult_getAsInt(result) == 0;
    clang_EvalResult_dispose(result);
    return zero;
}

bool empty_list(CXCursor list) {
    return clang_getCursorKind(list) == CXCursor_InitListExpr && children_of(list).empty();
}

bool immediate_await(const std::vector<CXCursor>& parts, const Signature& signature) {
    const auto source = parts.front();
    const auto construction = children_of(source);
    if (clang_getCursorKind(source) != CXCursor_CXXFunctionalCastExpr || construction.empty() ||
        !empty_list(construction.back()) || !clang_equalCursors(strip_parens(parts[1]), source))
        return false;
    const auto type = clang_getCursorType(source);
    const auto record = record_of(type);
    if (never_suspends(type))
        return true;
    if (!stateless(record))
        return false;
    const auto ready = strip_parens(parts[2]);
    const auto suspend = strip_parens(parts[3]);
    const auto resume = strip_parens(parts[4]);
    if (clang_getCursorType(ready).kind != CXType_Bool || clang_getCursorType(suspend).kind != CXType_Bool ||
        clang_getCursorType(resume).kind != CXType_Void ||
        !returns_false(method_body(ready, record, "await_ready", 0, signature)) ||
        !returns_false(method_body(suspend, record, "await_suspend", 1, signature)))
        return false;
    const auto formal = clang_Cursor_getArgument(clang_getCursorReferenced(suspend), 0);
    const auto handle = clang_getCanonicalType(clang_getCursorType(formal));
    const auto body = method_body(resume, record, "await_resume", 0, signature);
    return is_standard_template(handle, "coroutine_handle") &&
           clang_Type_getTemplateArgumentAsType(handle, 0).kind == CXType_Void &&
           clang_Location_isInSystemHeader(clang_getCursorLocation(record_of(handle))) && body &&
           children_of(*body).empty();
}

bool returns_ready(CXCursor call, CXCursor promise, std::string_view name, int arity, const Signature& signature) {
    const auto value = returned(method_body(call, promise, name, arity, signature));
    return value && empty_list(*value) && never_suspends(clang_getCursorType(call));
}

bool promise_suspend(CXCursor expression, CXCursor promise, std::string_view name, const Signature& signature) {
    const auto parts = children_of(strip_parens(expression));
    return parts.size() == 5 && returns_ready(parts.front(), promise, name, 0, signature) &&
           clang_equalCursors(strip_parens(parts[1]), parts.front());
}

bool record_operand(CXCursor call, const Signature& signature, Coroutine& plan) {
    const auto parameter = clang_Cursor_getArgument(clang_getCursorReferenced(call), 0);
    const auto argument = clang_Cursor_getArgument(call, 0);
    if (!unsigned_value(clang_getCursorType(parameter)) || !unsigned_value(clang_getCursorType(argument)) ||
        !value_tree(argument, signature, 0))
        return false;
    plan.operands.push_back(argument);
    return true;
}
} // namespace

std::optional<Coroutine> immediate_coroutine(CXCursor function, CXCursor transformed, const Signature& signature) {
    if (clang_getCursorKind(transformed) != CXCursor_UnexposedStmt ||
        clang_getCursorKind(function) != CXCursor_FunctionDecl || declared_non_throwing(function) ||
        !unsigned_value(clang_getCursorResultType(function)) || !std::ranges::all_of(signature.parameters, frame_input))
        return std::nullopt;
    const auto nodes = children_of(transformed);
    // CoroutineBodyStmt: user block, promise declaration, initial and final
    // await, exception handler, allocation, release, result, implicit return,
    // followed by the declarations for the parameter copies.
    if (nodes.size() < 9 || nodes.size() - 9 != signature.parameters.size() ||
        clang_getCursorKind(nodes[0]) != CXCursor_CompoundStmt || clang_getCursorKind(nodes[1]) != CXCursor_DeclStmt ||
        clang_getCursorKind(nodes[8]) != CXCursor_ReturnStmt)
        return std::nullopt;
    const auto promise = clang_getCursorSemanticParent(clang_getCursorReferenced(nodes[7]));
    if (!stateless(promise) || !promise_suspend(nodes[2], promise, "initial_suspend", signature) ||
        !promise_suspend(nodes[3], promise, "final_suspend", signature))
        return std::nullopt;
    const auto handler = method_body(nodes[4], promise, "unhandled_exception", 0, signature);
    const auto result = returned(method_body(nodes[7], promise, "get_return_object", 0, signature));
    if (!handler || clang_getCursorType(nodes[4]).kind != CXType_Void || !children_of(*handler).empty() || !result ||
        clang_getCursorKind(*result) != CXCursor_IntegerLiteral || !unsigned_value(clang_getCursorType(*result)) ||
        !unsigned_value(clang_getCursorType(nodes[7])))
        return std::nullopt;
    for (std::size_t index = 5; index <= 6; ++index) {
        const auto target = clang_getCursorReferenced(nodes[index]);
        if (clang_getCursorKind(target) != CXCursor_FunctionDecl ||
            take(clang_getCursorSpelling(target)) != (index == 5 ? "operator new" : "operator delete"))
            return std::nullopt;
    }
    Coroutine plan{nodes.front(), *result, {}};
    const auto steps = children_of(plan.block);
    if (steps.empty() || steps.size() > kMaxTrackedLeaves)
        return std::nullopt;
    for (std::size_t i = 0; i < steps.size(); ++i) {
        const auto parts = children_of(strip_parens(steps[i]));
        if (i + 1 == steps.size()) {
            if (clang_getCursorKind(steps[i]) != CXCursor_UnexposedStmt || parts.size() != 2)
                return std::nullopt;
            const auto body = method_body(parts.back(), promise, "return_value", 1, signature);
            if (!body || clang_getCursorType(parts.back()).kind != CXType_Void || !children_of(*body).empty() ||
                !record_operand(parts.back(), signature, plan))
                return std::nullopt;
            continue;
        }
        if (clang_getCursorKind(steps[i]) != CXCursor_UnexposedExpr || parts.size() != 5)
            return std::nullopt;
        if (clang_getCursorKind(parts.front()) == CXCursor_CallExpr) {
            if (!returns_ready(parts.front(), promise, "yield_value", 1, signature) ||
                !clang_equalCursors(strip_parens(parts[1]), parts.front()) ||
                !record_operand(parts.front(), signature, plan))
                return std::nullopt;
        } else if (!immediate_await(parts, signature)) {
            return std::nullopt;
        }
    }
    return plan;
}
} // namespace cppl::clangbridge::detail
