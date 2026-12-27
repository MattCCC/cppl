#include "constant_values.hpp"

#include "constants.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/source/representation.hpp"
#include "domains.hpp"
#include "numeric_functions.hpp"
#include "places.hpp"
#include "refinement_indices.hpp"
#include "sequences.hpp"
#include "symbols.hpp"

#include <bit>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/CXString.h>
#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <variant>
#include <vector>

// Which integer an expression is, where a decision rests on it: the element a
// constant subscript selects, the value a default member initializer gives.
//
// Clang folds more than a constant expression ([expr.const]): `2147483647 + 1`
// as the wrapped sum, `(i = 1, 2)` as 2 with the assignment dropped, and a
// constant of static storage whose initializer is no constant expression as the
// value that computes, though code running before it is initialized reads zero
// ([basic.start.dynamic]). A value taken from such a fold is one the program need
// not have, and what the expression evaluates would owe nothing.
//
// So only a leaf is read from Clang: a literal, an enumerator, a size, a template
// argument, and what the language or the library guarantees constant. Each
// operator on them is computed here, exactly, and an undefined one has no value.
// An expression with no value here is not refused: it is lowered as any other,
// and owes what it evaluates.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;
using refinement_indices::Index;

namespace {

// Only the runtime-domain scan also visits every call and every referenced
// initializer. Keep its extra leaves out of ordinary constant substitution.
struct Budget : refinement_indices::Budget {
    bool startup = false;
};

std::optional<Index> value_of(CXCursor expression, bool initializing, Budget& budget, unsigned depth);

// Clang exposes these type queries as UnexposedExpr. A field offset may
// contain an evaluated index. Only accept one direct field and no expressions.
bool layout_query(CXCursor expression) {
    const CXTranslationUnit unit = clang_Cursor_getTranslationUnit(expression);
    CXToken* token = clang_getToken(unit, clang_getRangeStart(clang_getCursorExtent(expression)));
    if (token == nullptr) {
        return false;
    }
    const CXString spelling = clang_getTokenSpelling(unit, *token);
    const bool keyword = clang_getTokenKind(*token) == CXToken_Keyword;
    clang_disposeTokens(unit, token, 1);
    const std::string name = bridge::take(spelling);
    if (!keyword) {
        return false;
    }
    unsigned fields = 0;
    for (const CXCursor child : children_of(expression)) {
        const auto kind = clang_getCursorKind(child);
        if (kind == CXCursor_MemberRef && clang_getCursorKind(clang_getCursorReferenced(child)) == CXCursor_FieldDecl) {
            ++fields;
        } else if (kind != CXCursor_TypeRef && kind != CXCursor_TemplateRef && kind != CXCursor_NamespaceRef) {
            return false;
        }
    }
    return name == "__builtin_offsetof"
               ? fields == 1
               : fields == 0 && (name == "__is_final" || name == "__is_trivially_equality_comparable");
}

// The one-argument builtin is undefined for zero. Count in the operand's
// target type, without promotion, and compare with Clang at the call itself.
std::optional<Index> leading_zeros(CXCursor call, Budget& budget, unsigned depth) {
    const CXCursor function = clang_getCursorReferenced(call);
    if (clang_getCursorKind(function) != CXCursor_FunctionDecl || symbol_of(function) != "c:@F@__builtin_clzg") {
        return std::nullopt;
    }
    const CXCursor scope = clang_getCursorSemanticParent(function);
    if (clang_getCursorKind(scope) != CXCursor_LinkageSpec ||
        clang_getCursorKind(clang_getCursorSemanticParent(scope)) != CXCursor_TranslationUnit ||
        clang_Cursor_isVariadic(function) == 0 || clang_Cursor_getNumArguments(function) != 0 ||
        clang_Cursor_getNumArguments(call) != 1) {
        return std::nullopt;
    }
    const CXCursor operand = clang_Cursor_getArgument(call, 0);
    const auto type = refinement_indices::type(operand);
    if (!type || type->signedness || type->boolean) {
        return std::nullopt;
    }
    const auto value = value_of(operand, true, budget, depth + 1);
    if (!value || value->negative() || value->magnitude() == 0 || value != refinement_indices::constant(operand)) {
        return std::nullopt;
    }
    const auto bits = static_cast<unsigned>(std::bit_width(value->magnitude()));
    if (bits > type->width) {
        return std::nullopt;
    }
    const Index count = Index::from_unsigned(type->width - bits);
    return count == refinement_indices::constant(call) ? std::optional{count} : std::nullopt;
}

// Whether evaluating `expression` only names an object, or a member of one.
bool names_object(CXCursor expression) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        expression = strip_parens(expression);
        const CXCursorKind kind = clang_getCursorKind(expression);
        if (kind == CXCursor_DeclRefExpr || kind == CXCursor_CXXThisExpr) {
            return true;
        }
        if (kind != CXCursor_MemberRefExpr) {
            return false;
        }
        const std::vector<CXCursor> children = children_of(expression);
        if (children.size() != 1) {
            return children.empty();
        }
        expression = children.front();
    }
    return false;
}

// Whether `expression` selects a member or an element of an object declared
// `constexpr`, at indices that are themselves decided.
bool selects_constant(CXCursor expression, bool initializing, Budget& budget, unsigned depth) {
    for (unsigned steps = 0; steps < kMaxExpressionDepth; ++steps) {
        expression = strip_parens(expression);
        const CXCursor named = clang_getCursorReferenced(expression);
        const std::vector<CXCursor> children = children_of(expression);
        switch (clang_getCursorKind(expression)) {
            case CXCursor_DeclRefExpr: {
                const CXTypeKind kind = clang_getCanonicalType(clang_getCursorType(named)).kind;
                return steps != 0 && clang_getCursorKind(named) == CXCursor_VarDecl &&
                       (kind == CXType_Record || kind == CXType_ConstantArray) &&
                       (declared_constexpr(named) || declared_constexpr(clang_getCanonicalCursor(named)));
            }
            case CXCursor_MemberRefExpr:
                if (clang_getCursorKind(named) != CXCursor_FieldDecl || children.size() != 1 ||
                    clang_getCanonicalType(clang_getCursorType(children.front())).kind != CXType_Record) {
                    return false;
                }
                break;
            case CXCursor_ArraySubscriptExpr:
                if (children.size() != 2 ||
                    clang_getCanonicalType(clang_getCursorType(strip_parens(children[0]))).kind !=
                        CXType_ConstantArray ||
                    !value_of(children[1], initializing, budget, depth + 1)) {
                    return false;
                }
                break;
            default:
                return false;
        }
        expression = children.front();
    }
    return false;
}

// The value `read` reads of the variable `variable`: the one Clang computes where
// C++ checks the initializer to be a constant expression, and otherwise the one
// the initializer of a `const` integer is, where that is a value. A reference
// names an object this does not look for, and a variable of static storage may be
// read by the initializer of another only after its own ([expr.const]).
std::optional<Index> variable_value(CXCursor read, CXCursor variable, bool initializing, Budget& budget,
                                    unsigned depth) {
    const CXType type = clang_getCanonicalType(clang_getCursorType(variable));
    const bool integral = (type.kind >= CXType_Bool && type.kind <= CXType_Int128) || type.kind == CXType_Enum;
    if (!integral || clang_isConstQualifiedType(type) == 0 || clang_isVolatileQualifiedType(type) != 0 ||
        (initializing && !initialized_before(variable))) {
        return std::nullopt;
    }
    if (initializer_is_checked(variable)) {
        return refinement_indices::constant(read);
    }
    const std::optional<CXCursor> initializer = shown_initializer(variable);
    const std::optional<refinement_indices::Integer> held = refinement_indices::type(variable);
    if (!initializer || !held) {
        return std::nullopt;
    }
    const std::optional<Index> value =
        value_of(*initializer, initializing || clang_Cursor_hasVarDeclGlobalStorage(variable) != 0, budget, depth + 1);
    return value ? refinement_indices::convert(*held, *value) : std::nullopt;
}

// `initializing` where `expression` is part of the initializer of a constant of
// static storage.
std::optional<Index> value_of(CXCursor expression, bool initializing, Budget& budget, unsigned depth) {
    if (!budget.take(depth)) {
        return std::nullopt;
    }
    switch (clang_getCursorKind(expression)) {
        case CXCursor_IntegerLiteral:
        case CXCursor_CharacterLiteral:
        case CXCursor_CXXBoolLiteralExpr:
        // `sizeof`, `alignof` and `noexcept` evaluate no operand.
        case CXCursor_UnaryExpr:
        case CXCursor_SizeOfPackExpr:
            return refinement_indices::constant(expression);
        case CXCursor_DeclRefExpr: {
            const CXCursor named = clang_getCursorReferenced(expression);
            const CXCursorKind kind = clang_getCursorKind(named);
            // A template argument Clang substituted has no referent left.
            if (kind == CXCursor_EnumConstantDecl || kind == CXCursor_NonTypeTemplateParameter ||
                kind == CXCursor_NoDeclFound || clang_Cursor_isNull(named) != 0) {
                return refinement_indices::constant(expression);
            }
            const bool specialization =
                budget.startup && kind == CXCursor_UnexposedDecl && clang_Cursor_hasVarDeclGlobalStorage(named) == 1;
            return kind == CXCursor_VarDecl || specialization
                       ? variable_value(expression, named, initializing, budget, depth)
                       : std::nullopt;
        }
        case CXCursor_MemberRefExpr:
        case CXCursor_ArraySubscriptExpr:
            return selects_constant(expression, initializing, budget, depth) ? refinement_indices::constant(expression)
                                                                             : std::nullopt;
        case CXCursor_CallExpr: {
            if (budget.startup) {
                return leading_zeros(expression, budget, depth);
            }
            if (const std::optional<SequenceCall> call = sequence_call(expression)) {
                const bool extent = call->family == source::RepresentationKind::StdArray && !call->constructor &&
                                    call->arguments.empty() && (call->name == "size" || call->name == "empty") &&
                                    names_object(call->object);
                return extent ? refinement_indices::constant(expression) : std::nullopt;
            }
            const std::optional<Expr> stated = numeric_constant(expression);
            return stated && !std::holds_alternative<Unsupported>(stated->node)
                       ? refinement_indices::constant(expression)
                       : std::nullopt;
        }
        case CXCursor_InitListExpr:
        case CXCursor_ParenExpr:
        case CXCursor_UnexposedExpr:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXFunctionalCastExpr:
        case CXCursor_ConditionalOperator:
        case CXCursor_UnaryOperator:
        case CXCursor_BinaryOperator: {
            const std::optional<refinement_indices::Integer> type = refinement_indices::type(expression);
            if (!type) {
                return std::nullopt;
            }
            if (budget.startup && clang_getCursorKind(expression) == CXCursor_UnexposedExpr &&
                layout_query(expression)) {
                return refinement_indices::constant(expression);
            }
            return refinement_indices::operation(expression, *type, [&](CXCursor operand) {
                return value_of(operand, initializing, budget, depth + 1);
            });
        }
        default:
            return std::nullopt;
    }
}

} // namespace

std::optional<source::RefinementIndex> constant_value(CXCursor expression) {
    Budget budget;
    const std::optional<Index> value = value_of(expression, false, budget, 0);
    // Clang has the last word on what the expression is: a value it computes
    // otherwise is none.
    return value && value == refinement_indices::constant(expression) ? value : std::nullopt;
}

bool constant_at_startup(CXCursor expression) {
    Budget budget;
    budget.startup = true;
    const auto value = value_of(expression, true, budget, 0);
    return value && value == refinement_indices::constant(expression);
}

} // namespace cppl::clangbridge::detail
