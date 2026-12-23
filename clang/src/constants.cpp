#include "constants.hpp"

#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "domains.hpp"
#include "expressions.hpp"
#include "numeric_functions.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <variant>

// `const int kSum = 1 + 2;`: a constant of static storage no `constexpr` makes
// C++ check.
//
// Where its initializer is a constant expression the constant holds that value
// before anything runs and for the whole run ([basic.start.static]), and where
// it is not, the variable is initialized when the program starts, so that code
// running earlier reads zero, and an operation of it may be undefined. Clang
// folds both alike, so the folded value is never taken. The initializer is
// lowered instead, where the constant is read: operations on constants whose
// conditions all hold are a constant expression ([expr.const]), and those
// conditions are the ones each operation owes where it is evaluated (SPEC.md
// ARITH-006, ARITH-008, FLOAT-003). An initializer that overflows is refused at
// every read of the constant by the obligation it fails.
//
// Every operand has to be one a constant expression may hold. A constant the
// initializer names is initialized before it; an integer or an enumeration may
// be read whatever initializes it, if that is a constant expression too, and a
// floating one only where it is `constexpr`. Any call but that of a constant the
// library states may run code, and is refused.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

// The nodes one read of a constant is expanded into, those of the constants its
// initializer names included: each names others, so the expansion may grow
// exponentially in the text. A cost threshold, not a statement about C++.
constexpr std::size_t kMaxInitializerNodes = 512;

bool initialized(CXCursor declaration) {
    return clang_Cursor_isNull(declaration) == 0 &&
           clang_Cursor_isNull(clang_Cursor_getVarDeclInitializer(declaration)) == 0;
}

// Why the variable `named`, read in the initializer of a constant, is not one a
// constant expression may read, or nothing; `expanded` is its initializer, where
// the read is lowered into that.
std::optional<std::string> named_refusal(CXCursor named, std::optional<CXCursor>& expanded) {
    const std::string name = "'" + take(clang_getCursorSpelling(named)) + "'";
    const CXType type = clang_getCursorType(named);
    if (clang_getCursorKind(named) != CXCursor_VarDecl || clang_Cursor_hasVarDeclGlobalStorage(named) == 0 ||
        clang_isConstQualifiedType(type) == 0 || clang_isVolatileQualifiedType(type) != 0) {
        return "reads " + name +
               ", which is not a constant of static storage, so C++ does not check that it is a "
               "constant expression";
    }
    if (!initialized_before(named)) {
        return "reads " + name + ", which is not initialized before it, so it is not a constant expression";
    }
    const CXCursor declaration = initialized(named) ? named : clang_getCanonicalCursor(named);
    if (declared_constexpr(declaration)) {
        return std::nullopt;
    }
    const CXTypeKind kind = clang_getCanonicalType(type).kind;
    if ((kind < CXType_Bool || kind > CXType_Int128) && kind != CXType_Enum) {
        return "reads " + name +
               ", which is neither an integer nor declared 'constexpr', so it is not a constant "
               "expression";
    }
    if (!initializer_is_checked(named)) {
        expanded = clang_Cursor_getVarDeclInitializer(declaration);
    }
    return std::nullopt;
}

// Why `expression`, part of the initializer of a constant, is not an operation
// on constants whose conditions make it a constant expression, or nothing.
// Whether those conditions hold is owed where the constant is read.
std::optional<std::string> refusal(CXCursor expression, std::size_t& remaining, unsigned depth) {
    if (remaining == 0 || depth > kMaxExpressionDepth) {
        return "is made of more than the " + std::to_string(kMaxInitializerNodes) +
               " operations one read of a constant states, or nests too deeply";
    }
    --remaining;
    switch (clang_getCursorKind(expression)) {
        case CXCursor_IntegerLiteral:
        case CXCursor_CharacterLiteral:
        case CXCursor_CXXBoolLiteralExpr:
        case CXCursor_FloatingLiteral:
        // `sizeof`, `alignof`, `noexcept` and `requires` evaluate no operand.
        case CXCursor_UnaryExpr:
        case CXCursor_RequiresExpr:
        case CXCursor_SizeOfPackExpr:
            return std::nullopt;
        case CXCursor_DeclRefExpr: {
            const CXCursor named = clang_getCursorReferenced(expression);
            const CXCursorKind kind = clang_getCursorKind(named);
            // A template argument Clang substituted has no referent left.
            if (kind == CXCursor_EnumConstantDecl || kind == CXCursor_NonTypeTemplateParameter ||
                kind == CXCursor_NoDeclFound || clang_Cursor_isNull(named) != 0) {
                return std::nullopt;
            }
            std::optional<CXCursor> expanded;
            if (std::optional<std::string> refused = named_refusal(named, expanded)) {
                return refused;
            }
            return expanded ? refusal(*expanded, remaining, depth + 1) : std::nullopt;
        }
        case CXCursor_CallExpr: {
            const std::optional<Expr> constant = numeric_constant(expression);
            if (constant && !std::holds_alternative<Unsupported>(constant->node)) {
                return std::nullopt;
            }
            return "calls '" + take(clang_getCursorSpelling(expression)) +
                   "', so C++ does not check that it is a constant expression";
        }
        case CXCursor_UnaryOperator:
            switch (clang_getCursorUnaryOperatorKind(expression)) {
                case CXUnaryOperator_Plus:
                case CXUnaryOperator_Minus:
                case CXUnaryOperator_Not:
                case CXUnaryOperator_LNot:
                    break;
                default:
                    return "performs '" +
                           take(clang_getUnaryOperatorKindSpelling(clang_getCursorUnaryOperatorKind(expression))) +
                           "', which a constant's value is not stated by";
            }
            break;
        case CXCursor_BinaryOperator:
            switch (clang_getCursorBinaryOperatorKind(expression)) {
                case CXBinaryOperator_Add:
                case CXBinaryOperator_Sub:
                case CXBinaryOperator_Mul:
                case CXBinaryOperator_Div:
                case CXBinaryOperator_Rem:
                case CXBinaryOperator_Shl:
                case CXBinaryOperator_Shr:
                case CXBinaryOperator_And:
                case CXBinaryOperator_Or:
                case CXBinaryOperator_Xor:
                case CXBinaryOperator_LT:
                case CXBinaryOperator_LE:
                case CXBinaryOperator_GT:
                case CXBinaryOperator_GE:
                case CXBinaryOperator_EQ:
                case CXBinaryOperator_NE:
                case CXBinaryOperator_LAnd:
                case CXBinaryOperator_LOr:
                    break;
                default:
                    return "performs '" +
                           take(clang_getBinaryOperatorKindSpelling(clang_getCursorBinaryOperatorKind(expression))) +
                           "', which a constant's value is not stated by";
            }
            break;
        case CXCursor_ConditionalOperator:
        case CXCursor_ParenExpr:
        case CXCursor_InitListExpr:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXFunctionalCastExpr:
            break;
        default:
            if (bridge::implicit_operand(expression).has_value()) {
                break;
            }
            return "is not made of literals, constants and operators on them alone, so C++ does not check that it is a "
                   "constant expression";
    }
    for (const CXCursor& child : children_of(expression)) {
        if (clang_isExpression(clang_getCursorKind(child)) == 0) {
            continue;
        }
        if (std::optional<std::string> refused = refusal(child, remaining, depth + 1)) {
            return refused;
        }
    }
    return std::nullopt;
}

} // namespace

std::optional<CXCursor> shown_initializer(CXCursor variable) {
    // A static member may be initialized in its class and defined outside it.
    for (const CXCursor& declaration :
         {clang_getCursorDefinition(variable), variable, clang_getCanonicalCursor(variable)}) {
        if (initialized(declaration)) {
            return clang_Cursor_getVarDeclInitializer(declaration);
        }
    }
    return std::nullopt;
}

// Name lookup found `named` where the initializer stands, so a declaration of it
// that is this one or an earlier one comes before the initializer; its definition
// may come after, and then the constant it names holds no value a constant
// expression reads.
bool initialized_before(CXCursor named) {
    return initialized(named) || initialized(clang_getCanonicalCursor(named));
}

Expr computed_constant(CXCursor read, CXCursor variable, const Type& type, const Signature& signature, unsigned depth) {
    const std::string name = "'" + take(clang_getCursorSpelling(variable)) + "'";
    const std::optional<CXCursor> shown = shown_initializer(variable);
    if (!shown) {
        return unsupported_expression(read, name + " is a constant whose initializer this translation unit does not "
                                                   "show");
    }
    const CXCursor initializer = *shown;
    std::size_t remaining = kMaxInitializerNodes;
    if (const std::optional<std::string> refused = refusal(initializer, remaining, 0)) {
        return unsupported_expression(read, name + " is a constant whose initializer " + *refused +
                                                "; declare it 'constexpr'");
    }
    // The initializer names nothing of the function reading the constant, so it
    // is lowered with none of that in scope, as a default argument is.
    const Signature declared{{}, std::nullopt, signature.clause, signature.refinements, signature.unsafe_effects};
    Expr value = build_expression(initializer, declared, Locals{}, depth + 1);
    if (std::holds_alternative<Unsupported>(value.node)) {
        return value;
    }
    const std::string given = value.type.spelling;
    std::optional<Expr> held = scalar_conversion(std::move(value), type, read);
    if (!held) {
        return unsupported_expression(read, name + " is a constant of type '" + type.spelling +
                                                "' whose initializer is a value of type '" + given +
                                                "', a conversion that is not modeled");
    }
    held->type = type;
    return std::move(*held);
}

} // namespace cppl::clangbridge::detail
