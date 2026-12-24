#include "continuation.hpp"
#include "cppl/clang/ast.hpp"
#include "effect_events.hpp"
#include "lowering.hpp"
#include "passed_objects.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "statements.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

// SPEC: EXCEPT-001, EXCEPTCONCUR-001, EXCEPTCONCUR-007, EXPR-015, EXPR-020.
// A throw is a control transfer, never a value of the enclosing expression.
// Find the next decision C++ must make before that transfer. Only a route
// which actually produces a value resumes the enclosing statement.
namespace cppl::clangbridge::detail {
namespace {

using bridge::children_of;

struct Raise {
    CXCursor expression;
};

struct Comma {
    CXCursor expression;
    CXCursor left;
    CXCursor right;
};

struct ReadBefore {
    CXCursor expression;
};

struct Unordered {};
using Route = std::variant<std::monostate, Raise, SelectedValue, Comma, ReadBefore, Unordered>;

bool has_throw(CXCursor root) {
    if (clang_getCursorKind(root) == CXCursor_CXXThrowExpr) {
        return true;
    }
    if (clang_getCursorKind(root) == CXCursor_UnaryExpr || clang_getCursorKind(root) == CXCursor_LambdaExpr) {
        return false;
    }
    return clang_visitChildren(
               root,
               [](CXCursor child, CXCursor, CXClientData) {
                   switch (clang_getCursorKind(child)) {
                       case CXCursor_UnaryExpr:
                       case CXCursor_LambdaExpr:
                           return CXChildVisit_Continue;
                       case CXCursor_CXXThrowExpr:
                           return CXChildVisit_Break;
                       default:
                           return CXChildVisit_Recurse;
                   }
               },
               nullptr) != 0;
}

// An operand that cannot impose a read, effect, call or definedness
// obligation even if C++ evaluates it before its sibling throws.
bool literal(CXCursor operand) {
    switch (clang_getCursorKind(operand)) {
        case CXCursor_IntegerLiteral:
        case CXCursor_CharacterLiteral:
        case CXCursor_CXXBoolLiteralExpr:
        case CXCursor_CXXNullPtrLiteralExpr:
        case CXCursor_FloatingLiteral:
            return true;
        default:
            return false;
    }
}

// Neither operand of an unsequenced operation may change what the other
// reads. Require built-in scalar computations throughout. In particular a
// call, an increment, an assignment or a volatile read never commutes here.
bool independent_read(CXCursor expression, unsigned depth) {
    if (depth > kMaxExpressionDepth || clang_isVolatileQualifiedType(clang_getCursorType(expression)) != 0) {
        return false;
    }
    switch (clang_getCursorKind(expression)) {
        case CXCursor_DeclRefExpr:
            return true;
        case CXCursor_ParenExpr:
        case CXCursor_UnexposedExpr: {
            const std::optional<CXCursor> enclosed = bridge::enclosed_operand(expression);
            return enclosed.has_value() && independent_read(*enclosed, depth + 1);
        }
        case CXCursor_CXXThrowExpr:
        case CXCursor_ConditionalOperator:
            break;
        case CXCursor_BinaryOperator:
            switch (clang_getCursorBinaryOperatorKind(expression)) {
                case CXBinaryOperator_Add:
                case CXBinaryOperator_Sub:
                case CXBinaryOperator_Mul:
                case CXBinaryOperator_Div:
                case CXBinaryOperator_Rem:
                case CXBinaryOperator_LT:
                case CXBinaryOperator_LE:
                case CXBinaryOperator_GT:
                case CXBinaryOperator_GE:
                case CXBinaryOperator_EQ:
                case CXBinaryOperator_NE:
                    break;
                default:
                    return false;
            }
            break;
        default:
            return literal(expression);
    }
    const auto children = children_of(expression);
    return !children.empty() &&
           std::ranges::all_of(children, [depth](CXCursor child) { return independent_read(child, depth + 1); });
}

Route next_route(CXCursor value, const std::vector<ChosenArm>& chosen, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return Unordered{};
    }
    if (const auto* taken = chosen_for(chosen, value)) {
        return taken->arm ? next_route(*taken->arm, chosen, depth + 1) : Route{};
    }
    if (!has_throw(value)) {
        return {};
    }
    const auto kind = clang_getCursorKind(value);
    if (kind == CXCursor_CXXThrowExpr) {
        return Raise{value};
    }
    // SPEC: EXPR-031. A `throw` within a type the text writes never runs.
    if (kind == CXCursor_ParenExpr || kind == CXCursor_UnexposedExpr) {
        const std::optional<CXCursor> enclosed = bridge::enclosed_operand(value);
        return enclosed.has_value() ? next_route(*enclosed, chosen, depth + 1) : Route{Unordered{}};
    }
    const auto parts = children_of(value);
    if ((kind == CXCursor_UnaryOperator || kind == CXCursor_CXXStaticCastExpr || kind == CXCursor_CStyleCastExpr ||
         kind == CXCursor_CXXFunctionalCastExpr) &&
        parts.size() == 1) {
        return next_route(parts.front(), chosen, depth + 1);
    }
    const auto op = clang_getCursorBinaryOperatorKind(value);
    if ((kind == CXCursor_ConditionalOperator && parts.size() == 3) ||
        (kind == CXCursor_BinaryOperator && parts.size() == 2 &&
         (op == CXBinaryOperator_LAnd || op == CXBinaryOperator_LOr))) {
        Route condition = next_route(parts.front(), chosen, depth + 1);
        if (!std::holds_alternative<std::monostate>(condition)) {
            return condition;
        }
        if (!has_throw(parts[1]) && (parts.size() == 2 || !has_throw(parts[2]))) {
            return {};
        }
        // The condition's effects precede the selected operand. This
        // also covers a void conditional, including two throwing arms.
        if (kind == CXCursor_ConditionalOperator) {
            return SelectedValue{parts[0], parts[1], parts[2], {}, value, true};
        }
        if (auto selection = selected_value(value)) {
            selection->sequenced = true;
            return *selection;
        }
        return Unordered{};
    }
    if (kind == CXCursor_BinaryOperator && parts.size() == 2) {
        if (op == CXBinaryOperator_Comma) {
            Route first = next_route(parts[0], chosen, depth + 1);
            if (!std::holds_alternative<std::monostate>(first)) {
                return first;
            }
            return has_throw(parts[1]) ? Route{Comma{value, parts[0], parts[1]}} : Route{};
        }
        if (literal(parts[0]) || literal(parts[1])) {
            return next_route(literal(parts[0]) ? parts[1] : parts[0], chosen, depth + 1);
        }
        // Either sibling can run first. Check the non-throwing one even
        // on the path which throws: dividing by zero in it would be UB.
        if (has_throw(parts[0]) != has_throw(parts[1]) && independent_read(value, depth)) {
            const std::size_t sibling = has_throw(parts[0]) ? 1u : 0u;
            if (chosen_for(chosen, parts[sibling])) {
                return next_route(parts[1 - sibling], chosen, depth + 1);
            }
            return ReadBefore{parts[sibling]};
        }
    }
    // A direct free call has no receiver to evaluate. Do not select one
    // argument before another whose evaluation could matter.
    if (kind == CXCursor_CallExpr && clang_getCursorKind(clang_getCursorReferenced(value)) == CXCursor_FunctionDecl &&
        !parts.empty() && clang_getCursorKind(bridge::strip_parens(parts.front())) == CXCursor_DeclRefExpr &&
        clang_Cursor_getNumArguments(value) == 1) {
        return next_route(clang_Cursor_getArgument(value, 0), chosen, depth + 1);
    }
    return Unordered{};
}

} // namespace

std::optional<CXCursor> throwing_value(CXCursor statement, bool ordered_assignment) {
    const auto kind = clang_getCursorKind(statement);
    if (kind == CXCursor_ReturnStmt || kind == CXCursor_CXXThrowExpr || kind == CXCursor_DeclStmt) {
        const auto parts = bridge::children_of(statement);
        if (parts.size() != 1) {
            return std::nullopt;
        }
        if (kind != CXCursor_DeclStmt) {
            return parts.front();
        }
        if (clang_getCursorKind(parts.front()) == CXCursor_VarDecl) {
            const auto init = clang_Cursor_getVarDeclInitializer(parts.front());
            if (!clang_Cursor_isNull(init)) {
                return init;
            }
        }
    }
    if (ordered_assignment && (kind == CXCursor_CompoundAssignOperator ||
                               (kind == CXCursor_BinaryOperator &&
                                clang_getCursorBinaryOperatorKind(statement) == CXBinaryOperator_Assign))) {
        const auto parts = bridge::children_of(statement);
        if (parts.size() == 2) {
            return parts[1];
        }
    }
    if (kind == CXCursor_CallExpr || kind == CXCursor_ConditionalOperator) {
        return statement;
    }
    return std::nullopt;
}

std::optional<Expr> BodyLowering::route_throws(CXCursor value, const Continuation& next, const Locals& locals,
                                               unsigned depth, const Branch& normal) {
    if (signature.clause || !has_throw(value)) {
        return normal(locals);
    }
    if (depth > kMaxExpressionDepth) {
        return reject("a throwing expression exceeds the nesting limit");
    }
    if (!temporaries_destroy_silently(value, &signature)) {
        return reject("a throwing expression requires unmodeled temporary destruction (SPEC.md EXCEPT-001)");
    }
    const Route route = next_route(value, chosen_arms, 0);
    if (const auto* raised = std::get_if<Raise>(&route)) {
        return lower_statement(raised->expression, next, locals, depth + 1);
    }
    const auto resume = [&](const Locals& state) {
        return route_throws(value, next, state, depth + 1, normal);
    };
    if (const auto* selection = std::get_if<SelectedValue>(&route)) {
        return lower_selection(*selection, value, resume, locals, depth);
    }
    if (const auto* prior = std::get_if<ReadBefore>(&route)) {
        return forming(prior->expression, [&]() -> std::optional<Expr> {
            Locals state = locals;
            if (!begin_unordered(value, clang_getNullCursor(), state, Parts::Steps)) {
                return std::nullopt;
            }
            std::vector<std::size_t> invalidated;
            auto read = evaluate(prior->expression, state, invalidated);
            if (!read || !invalidated.empty() || std::holds_alternative<Call>(read->node)) {
                return reject("an operand beside a throwing expression must be an independent scalar read");
            }
            return sequence_evaluated(prior->expression, std::move(*read), anonymous_place("the other operand"), state,
                                      invalidated, [&](const Locals& after, Expr bound) {
                                          chosen_arms.push_back(
                                              {prior->expression, std::nullopt, std::move(bound), true});
                                          auto result = resume(after);
                                          chosen_arms.pop_back();
                                          return result;
                                      });
        });
    }
    if (const auto* comma = std::get_if<Comma>(&route)) {
        auto effects = value_effects(comma->left, comma->left, locals);
        if (!effects) {
            return std::nullopt;
        }
        effects->events.push_back(EffectEvent{EffectEvent::Kind::Discard, comma->left});
        effects->expression = value;
        effects->whole = clang_getNullCursor();
        return lower_effects(*effects, locals, depth, [&](const Locals& state) {
            chosen_arms.push_back(ChosenArm{comma->expression, comma->right, {}, false, false, true});
            auto result = resume(state);
            chosen_arms.pop_back();
            return result;
        });
    }
    if (std::holds_alternative<Unordered>(route)) {
        return reject("a 'throw' inside this expression cannot be sequenced with its other operands "
                      "(SPEC.md EXCEPT-001, CONSTRUCT-103)");
    }
    if (clang_equalCursors(value, current_statement) != 0 &&
        clang_getCursorKind(value) == CXCursor_ConditionalOperator) {
        if (const auto* selected = chosen_for(chosen_arms, value); selected && selected->arm) {
            const CXCursor arm = *selected->arm;
            return lower_statement(arm, next, locals, depth + 1);
        }
    }
    return normal(locals);
}

} // namespace cppl::clangbridge::detail
