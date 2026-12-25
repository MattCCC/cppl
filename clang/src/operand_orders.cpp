#include "operand_orders.hpp"

#include "call_objects.hpp"
#include "cppl/clang/ast.hpp"
#include "effect_events.hpp"
#include "lowering.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "statements.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <limits>
#include <optional>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;

namespace {

constexpr std::size_t kNone = std::numeric_limits<std::size_t>::max();

bool floating(CXType type) {
    const CXTypeKind kind = clang_getCanonicalType(type).kind;
    return kind >= CXType_Float && kind <= CXType_LongDouble;
}

// Whether arithmetic in `type` wraps around, which C++ defines for every value.
bool wraps(CXType type) {
    switch (clang_getCanonicalType(type).kind) {
        case CXType_UInt:
        case CXType_ULong:
        case CXType_ULongLong:
        case CXType_UInt128:
            return true;
        default:
            return false;
    }
}

// What `node` evaluates, in the order it is written: the initializer of a local
// a declaration declares, the value of a braced list's element, and any other
// operand. The body of a lambda and the operand of `sizeof` run nowhere in it.
std::vector<CXCursor> operands_of(CXCursor node) {
    std::vector<CXCursor> operands;
    const CXCursorKind kind = clang_getCursorKind(node);
    if (kind == CXCursor_LambdaExpr || kind == CXCursor_UnaryExpr || bridge::type_identity_comparison(node)) {
        return operands;
    }
    if (kind == CXCursor_VarDecl) {
        if (const CXCursor initializer = clang_Cursor_getVarDeclInitializer(node);
            clang_Cursor_isNull(initializer) == 0) {
            operands.push_back(initializer);
        }
        return operands;
    }
    for (const CXCursor child : children_of(node)) {
        const CXCursorKind part = clang_getCursorKind(child);
        if (part == CXCursor_VarDecl || clang_isExpression(part) != 0) {
            operands.push_back(kind == CXCursor_InitListExpr ? element_value(child) : child);
        }
    }
    return operands;
}

// Whether C++ evaluates operand `first` of `node` before operand `second`. An
// operator's operands are unsequenced and a call's arguments indeterminately so
// unless the standard orders them ([expr.comma], [expr.log.and], [expr.log.or],
// [expr.cond], [dcl.init.list], and since C++17 [expr.shift], [expr.mptr.oper],
// [expr.sub], [expr.call], [expr.ass]). An overloaded operator is taken for a
// call, which orders less.
bool sequenced_before(CXCursor node, const std::vector<CXCursor>& operands, std::size_t first, std::size_t second,
                      bool cxx17_or_later) {
    switch (clang_getCursorKind(node)) {
        case CXCursor_InitListExpr:
        case CXCursor_CXXParenListInitExpr:
        case CXCursor_DeclStmt:
            return first < second;
        case CXCursor_ConditionalOperator:
            return first == 0;
        case CXCursor_ArraySubscriptExpr:
            return cxx17_or_later && first < second;
        case CXCursor_CompoundAssignOperator:
            return cxx17_or_later && first > second;
        case CXCursor_CallExpr:
            return cxx17_or_later && first == 0 && clang_getCursorKind(operands.front()) == CXCursor_MemberRefExpr;
        case CXCursor_BinaryOperator:
            switch (clang_getCursorBinaryOperatorKind(node)) {
                case CXBinaryOperator_Comma:
                case CXBinaryOperator_LAnd:
                case CXBinaryOperator_LOr:
                    return first < second;
                case CXBinaryOperator_Shl:
                case CXBinaryOperator_Shr:
                case CXBinaryOperator_PtrMemD:
                case CXBinaryOperator_PtrMemI:
                    return cxx17_or_later && first < second;
                case CXBinaryOperator_Assign:
                    return cxx17_or_later && first > second;
                default:
                    return false;
            }
        default:
            return false;
    }
}

// Whether evaluating `node` may call a function or throw. Only that may end
// without going on, so only what stands after it knows more than what stands
// before it.
bool may_not_return(CXCursor node, unsigned depth) {
    const CXCursorKind kind = clang_getCursorKind(node);
    if (depth > kMaxExpressionDepth || kind == CXCursor_CallExpr || kind == CXCursor_CXXThrowExpr) {
        return true;
    }
    return std::ranges::any_of(operands_of(node),
                               [depth](CXCursor operand) { return may_not_return(operand, depth + 1); });
}

class Orders {
  public:
    Orders(const std::vector<EffectEvent>& steps, const std::vector<ChosenArm>& chosen, bool cxx17_or_later)
        : steps_(steps),
          chosen_(chosen),
          cxx17_or_later_(cxx17_or_later) {}

    std::vector<EarlyOperand> early;

    void visit(CXCursor node, unsigned depth) {
        if (const ChosenArm* chosen = chosen_for(chosen_, node)) {
            if (chosen->arm.has_value() && depth <= kMaxExpressionDepth) {
                visit(*chosen->arm, depth + 1);
            }
            return;
        }
        const std::vector<CXCursor> operands = operands_of(node);
        std::vector<Held> held;
        std::size_t due = kNone;
        for (const CXCursor operand : operands) {
            held.push_back(held_in(operand, depth + 1));
            due = std::min(due, held.back().first);
        }
        if (due == kNone) {
            return;
        }
        for (std::size_t index = 0; index < operands.size(); ++index) {
            // An operand that is a step is evaluated where that step runs, and
            // any other one after every step.
            const std::size_t evaluated = step_of(operands[index]);
            bool earlier = false;
            for (std::size_t other = 0; other < operands.size(); ++other) {
                earlier = earlier || (other != index && held[other].returns < evaluated &&
                                      !sequenced_before(node, operands, other, index, cxx17_or_later_));
            }
            if (earlier && owes(operands[index], depth + 1)) {
                early.push_back(EarlyOperand{due, operands[index]});
            } else if (held[index].first != kNone) {
                visit(operands[index], depth + 1);
            }
        }
    }

  private:
    // The first step an operand holds, and the first of those that may not
    // return.
    struct Held {
        std::size_t first = kNone;
        std::size_t returns = kNone;
    };

    [[nodiscard]] std::size_t step_of(CXCursor operand) const {
        const CXCursor inner = unwrapped(operand);
        for (std::size_t index = 0; index < steps_.size(); ++index) {
            if (same_node(steps_[index].cursor, operand) || same_node(steps_[index].cursor, inner)) {
                return index;
            }
        }
        return kNone;
    }

    [[nodiscard]] Held held_in(CXCursor node, unsigned depth) const {
        Held held;
        if (depth > kMaxExpressionDepth) {
            return Held{0, 0};
        }
        if (const ChosenArm* chosen = chosen_for(chosen_, node)) {
            return chosen->arm.has_value() ? held_in(*chosen->arm, depth + 1) : held;
        }
        for (std::size_t index = 0; index < steps_.size(); ++index) {
            if (same_node(steps_[index].cursor, node)) {
                held.first = std::min(held.first, index);
                if (may_not_return(node, depth + 1)) {
                    held.returns = std::min(held.returns, index);
                }
            }
        }
        for (const CXCursor operand : operands_of(node)) {
            const Held inner = held_in(operand, depth + 1);
            held.first = std::min(held.first, inner.first);
            held.returns = std::min(held.returns, inner.returns);
        }
        return held;
    }

    // Whether evaluating `node` may owe something: every node but those C++
    // defines for each value its operands may have.
    [[nodiscard]] bool owes(CXCursor node, unsigned depth) const {
        if (depth > kMaxExpressionDepth) {
            return true;
        }
        if (const ChosenArm* chosen = chosen_for(chosen_, node)) {
            return chosen->arm.has_value() && owes(*chosen->arm, depth + 1);
        }
        const std::vector<CXCursor> operands = operands_of(node);
        const bool inside = std::ranges::any_of(operands, [&](CXCursor operand) { return owes(operand, depth + 1); });
        const CXType type = clang_getCursorType(node);
        switch (clang_getCursorKind(node)) {
            case CXCursor_IntegerLiteral:
            case CXCursor_FloatingLiteral:
            case CXCursor_CharacterLiteral:
            case CXCursor_StringLiteral:
            case CXCursor_CXXBoolLiteralExpr:
            case CXCursor_CXXNullPtrLiteralExpr:
            case CXCursor_CXXThisExpr:
            case CXCursor_UnaryExpr:
            case CXCursor_LambdaExpr:
                return false;
            case CXCursor_DeclRefExpr:
                return unassigned(clang_getCursorReferenced(node));
            case CXCursor_ParenExpr:
            case CXCursor_InitListExpr:
            case CXCursor_ConditionalOperator:
                return inside;
            case CXCursor_UnexposedExpr:
                return inside || converts(operands, type);
            case CXCursor_CXXStaticCastExpr:
            case CXCursor_CStyleCastExpr:
            case CXCursor_CXXFunctionalCastExpr:
                // A cast to a named type may be one to a refinement or an
                // enumeration, which not every value inhabits.
                return inside || type.kind != clang_getCanonicalType(type).kind || !integral(type) ||
                       converts(operands, type);
            case CXCursor_MemberRefExpr: {
                const std::optional<CXCursor> object = accessed_object(node);
                return !object.has_value() || inside ||
                       (clang_Cursor_isNull(*object) == 0 &&
                        clang_getCanonicalType(clang_getCursorType(*object)).kind == CXType_Pointer &&
                        clang_getCursorKind(unwrapped(*object)) != CXCursor_CXXThisExpr);
            }
            case CXCursor_ArraySubscriptExpr:
                return inside || operands.size() != 2 || !is_array(clang_getCursorType(unwrapped(operands[0]))) ||
                       clang_getCursorKind(unwrapped(operands[1])) != CXCursor_IntegerLiteral;
            case CXCursor_UnaryOperator:
                switch (clang_getCursorUnaryOperatorKind(node)) {
                    case CXUnaryOperator_Plus:
                    case CXUnaryOperator_Not:
                    case CXUnaryOperator_LNot:
                    case CXUnaryOperator_AddrOf:
                        return inside;
                    case CXUnaryOperator_Minus:
                        return inside || !wraps(type);
                    default:
                        return true;
                }
            case CXCursor_BinaryOperator:
                switch (clang_getCursorBinaryOperatorKind(node)) {
                    case CXBinaryOperator_Add:
                    case CXBinaryOperator_Sub:
                    case CXBinaryOperator_Mul:
                        return inside || !wraps(type);
                    case CXBinaryOperator_And:
                    case CXBinaryOperator_Xor:
                    case CXBinaryOperator_Or:
                    case CXBinaryOperator_LAnd:
                    case CXBinaryOperator_LOr:
                    case CXBinaryOperator_Comma:
                        return inside;
                    case CXBinaryOperator_LT:
                    case CXBinaryOperator_GT:
                    case CXBinaryOperator_LE:
                    case CXBinaryOperator_GE:
                    case CXBinaryOperator_EQ:
                    case CXBinaryOperator_NE:
                        return inside || operands.empty() || !integral(clang_getCursorType(operands.front()));
                    default:
                        return true;
                }
            default:
                return true;
        }
    }

    // A local declared without an initializer, whose read owes that the path
    // has assigned it.
    static bool unassigned(CXCursor declaration) {
        return clang_getCursorKind(declaration) == CXCursor_VarDecl &&
               clang_Cursor_isNull(clang_Cursor_getVarDeclInitializer(declaration)) != 0;
    }

    // A floating operand converted to a type that may not hold its value.
    static bool converts(const std::vector<CXCursor>& operands, CXType type) {
        return std::ranges::any_of(operands, [&](CXCursor operand) {
            const CXType from = clang_getCursorType(operand);
            return floating(from) && clang_getCanonicalType(from).kind != clang_getCanonicalType(type).kind;
        });
    }

    const std::vector<EffectEvent>& steps_;
    const std::vector<ChosenArm>& chosen_;
    bool cxx17_or_later_;
};

// The parts of `operand` a value can be read of: the object a member function is
// named on, each element of a braced list, and an array itself where it is
// converted to a pointer. Any other operand is one itself.
std::vector<CXCursor> read_parts(CXCursor operand, unsigned depth) {
    const CXCursor inner = unwrapped(operand);
    const CXCursorKind kind = clang_getCursorKind(inner);
    if (kind != CXCursor_InitListExpr && is_array(clang_getCursorType(inner))) {
        return {inner};
    }
    const bool names_member_function =
        kind == CXCursor_MemberRefExpr && clang_getCursorKind(clang_getCursorReferenced(inner)) != CXCursor_FieldDecl;
    if (depth > kMaxExpressionDepth || (!names_member_function && kind != CXCursor_InitListExpr)) {
        return {operand};
    }
    std::vector<CXCursor> parts;
    for (const CXCursor held : operands_of(inner)) {
        for (const CXCursor part : read_parts(held, depth + 1)) {
            parts.push_back(part);
        }
    }
    return parts;
}

// The path on which C++ evaluates `operand` before anything its full-expression
// leaves unordered with it: its own steps, its value, and the end.
std::optional<Expr> evaluated_first(BodyLowering& body, CXCursor operand, const Locals& locals, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return body.reject("an expression with side effects inside it nests deeper than the bridge allows");
    }
    if (const std::optional<SelectedValue> selected = selected_operand(operand, body.chosen_arms)) {
        return body.lower_selection(
            *selected, operand, [&](const Locals& state) { return evaluated_first(body, operand, state, depth + 1); },
            locals, depth + 1);
    }
    const std::optional<SideEffects> effects = body.value_effects(operand, operand, locals);
    if (!effects.has_value()) {
        return std::nullopt;
    }
    const auto end = [&](const Locals&, const Expr&) -> std::optional<Expr> {
        Expr ended;
        ended.type = body.outcome_type();
        ended.location = presumed_location(clang_getCursorLocation(operand));
        ended.node = ExceptionalExit{};
        return ended;
    };
    const auto read = [&](const Locals& after) -> std::optional<Expr> {
        return body.forming(operand, [&]() -> std::optional<Expr> {
            Locals state = after;
            std::vector<std::size_t> invalidated;
            std::optional<Expr> value = body.evaluate(operand, state, invalidated);
            if (!value.has_value()) {
                return std::nullopt;
            }
            return body.sequence_evaluated(operand, std::move(*value),
                                           BodyLowering::anonymous_place("an operand evaluated first"), state,
                                           invalidated, end);
        });
    };
    return effects->events.empty() ? read(locals) : body.lower_effects(*effects, locals, depth + 1, read);
}

} // namespace

std::vector<EarlyOperand> early_operands(const SideEffects& effects, const std::vector<ChosenArm>& chosen,
                                         bool cxx17_or_later) {
    Orders orders(effects.events, chosen, cxx17_or_later);
    if (clang_Cursor_isNull(effects.expression) == 0) {
        orders.visit(effects.expression, 0);
    }
    return std::move(orders.early);
}

std::optional<Expr> beside_early(BodyLowering& body, const std::vector<EarlyOperand>& early, std::size_t step,
                                 const Locals& locals, unsigned depth, std::optional<Expr> rest) {
    for (const EarlyOperand& due : early) {
        if (due.step != step) {
            continue;
        }
        for (const CXCursor part : read_parts(due.operand, depth)) {
            if (!rest.has_value()) {
                return std::nullopt;
            }
            // Whether a step's value is read is asked of the path that goes on.
            std::vector<bool> read;
            read.reserve(body.chosen_arms.size());
            for (const ChosenArm& chosen : body.chosen_arms) {
                read.push_back(chosen.read);
            }
            std::optional<Expr> first = evaluated_first(body, part, locals, depth + 1);
            for (std::size_t index = 0; index < read.size(); ++index) {
                body.chosen_arms[index].read = read[index];
            }
            if (!first.has_value()) {
                return std::nullopt;
            }
            Expr either;
            either.type = rest->type;
            either.location = presumed_location(clang_getCursorLocation(part));
            either.node =
                ExceptionalEdge{{}, {std::move(*rest), std::move(*first)}, ExceptionalEdge::Kind::OperandOrder};
            rest = std::move(either);
        }
    }
    return rest;
}

} // namespace cppl::clangbridge::detail
