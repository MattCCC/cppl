// The proof-only mathematical integers `@Z` and `@N` (SPEC.md 19.1).
//
// The projector writes each `@Z` and `@N` of a specification into the analysis
// text as the scoped enumeration `$Z` or `$N` it declares there, together with
// the operators a domain has (frontend/src/domains.cpp). Clang then resolves
// every operation on a domain value to one of those declarations, so nothing
// here re-derives C++'s overload resolution: a call of one is read back as the
// exact operation it names, at the integer type of width 0 the core gives the
// integers (KERNEL.md 3), whose quotient truncates (SPEC.md CXXTYPE-011). `@N`
// is that type at its nonnegative values; what keeps a value there is owed
// where it is formed (obligations/definedness.cpp).
//
// A domain value has no machine representation, so no implicit conversion
// relates one to a machine integer in either direction, nor `@N` to `@Z`
// (SPEC.md CXXTYPE-007, SPEC.md CXXTYPE-012): a machine operand of a domain
// operation is admitted only as an integer literal, which denotes its exact
// value, and anything else is refused with the explicit conversion that would
// say it.

#include "domains.hpp"

#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "expressions.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <array>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

namespace {

constexpr std::string_view kNoImplicitConversion =
    "there is no implicit conversion between a machine integer and a mathematical domain; write @Z(x) or "
    "@N(x) (SPEC.md 19.1)";

// What the domain is written as in the program.
std::string domain_spelling(bool natural) {
    return natural ? "@N" : "@Z";
}

std::optional<bool> domain_of_cursor_type(CXCursor cursor) {
    return mathematical_domain(clang_getCanonicalType(clang_getCursorType(cursor)));
}

// Through the nodes Clang inserts around an operand: parentheses and the
// implicit conversions an argument of `long long` receives.
CXCursor unwrapped(CXCursor cursor) {
    while (clang_getCursorKind(cursor) == CXCursor_UnexposedExpr || clang_getCursorKind(cursor) == CXCursor_ParenExpr) {
        const std::vector<CXCursor> inner = children_of(cursor);
        if (inner.size() != 1) {
            break;
        }
        cursor = inner[0];
    }
    return cursor;
}

// The value of an integer literal, negated as many times as a unary minus is
// written before it, or nothing when the operand is anything else or its value
// is outside what the bridge carries.
std::optional<std::int64_t> literal_value(CXCursor cursor) {
    cursor = unwrapped(cursor);
    if (clang_getCursorKind(cursor) == CXCursor_UnaryOperator &&
        clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_Minus) {
        const std::vector<CXCursor> inner = children_of(cursor);
        if (inner.size() != 1) {
            return std::nullopt;
        }
        const std::optional<std::int64_t> value = literal_value(inner[0]);
        if (!value || *value == std::numeric_limits<std::int64_t>::min()) {
            return std::nullopt;
        }
        return -*value;
    }
    if (clang_getCursorKind(cursor) != CXCursor_IntegerLiteral) {
        return std::nullopt;
    }
    CXEvalResult evaluated = clang_Cursor_Evaluate(cursor);
    if (evaluated == nullptr) {
        return std::nullopt;
    }
    std::optional<std::int64_t> value;
    if (clang_EvalResult_getKind(evaluated) == CXEval_Int) {
        if (clang_EvalResult_isUnsignedInt(evaluated) == 0) {
            value = static_cast<std::int64_t>(clang_EvalResult_getAsLongLong(evaluated));
        } else if (const unsigned long long magnitude = clang_EvalResult_getAsUnsigned(evaluated);
                   magnitude <= static_cast<unsigned long long>(std::numeric_limits<std::int64_t>::max())) {
            value = static_cast<std::int64_t>(magnitude);
        }
    }
    clang_EvalResult_dispose(evaluated);
    return value;
}

Type domain_type(bool natural) {
    Type type;
    type.kind = TypeKind::Int;
    type.width = 0;
    type.is_signed = !natural;
    type.spelling = domain_spelling(natural);
    return type;
}

Expr literal_expression(CXCursor at, std::int64_t value, bool natural) {
    if (natural && value < 0) {
        return unsupported_expression(at, "a negative value is not a valid @N literal (SPEC.md 19.1)");
    }
    Expr literal;
    literal.type = domain_type(natural);
    literal.location = presumed_location(clang_getCursorLocation(at));
    literal.node = IntLiteral{value};
    return literal;
}

struct DomainOperator {
    std::string_view spelling;
    BinaryOp op;
};

constexpr auto kOperators = std::to_array<DomainOperator>({
    {"operator+", BinaryOp::Add},
    {"operator-", BinaryOp::Sub},
    {"operator*", BinaryOp::Mul},
    {"operator/", BinaryOp::Div},
    {"operator%", BinaryOp::Rem},
    {"operator<", BinaryOp::Less},
    {"operator<=", BinaryOp::LessEqual},
    {"operator>", BinaryOp::Greater},
    {"operator>=", BinaryOp::GreaterEqual},
    {"operator==", BinaryOp::Equal},
    {"operator!=", BinaryOp::NotEqual},
});

// A call of an operator the projector declared for a domain: one whose every
// parameter is a domain or the `long long` a literal operand is passed as, at
// least one of them a domain. No other declaration can have such a parameter,
// because no code that runs can name a domain.
std::optional<Expr> operator_call(CXCursor cursor, const Signature& signature, const Locals& locals, unsigned depth) {
    const CXCursor referenced = clang_getCursorReferenced(cursor);
    if (clang_Cursor_isNull(referenced) != 0 || clang_getCursorKind(referenced) != CXCursor_FunctionDecl) {
        return std::nullopt;
    }
    const int parameters = clang_Cursor_getNumArguments(referenced);
    std::optional<bool> natural;
    for (int index = 0; index < parameters; ++index) {
        const CXCursor parameter = clang_Cursor_getArgument(referenced, static_cast<unsigned>(index));
        if (const std::optional<bool> domain = domain_of_cursor_type(parameter)) {
            natural = domain;
        }
    }
    if (!natural.has_value()) {
        return std::nullopt;
    }
    const std::string name = take(clang_getCursorSpelling(referenced));
    const DomainOperator* chosen = nullptr;
    for (const DomainOperator& candidate : kOperators) {
        if (candidate.spelling == name) {
            chosen = &candidate;
        }
    }
    const int arguments = clang_Cursor_getNumArguments(cursor);
    if (chosen == nullptr || arguments != parameters || arguments < 1 || arguments > 2) {
        return unsupported_expression(cursor, "'" + name + "' is not an operation of a mathematical domain");
    }

    std::vector<Expr> operands;
    for (int index = 0; index < arguments; ++index) {
        const CXCursor argument = clang_Cursor_getArgument(cursor, static_cast<unsigned>(index));
        if (domain_of_cursor_type(clang_Cursor_getArgument(referenced, static_cast<unsigned>(index)))) {
            operands.push_back(build_expression(argument, signature, locals, depth + 1));
        } else if (const std::optional<std::int64_t> value = literal_value(argument)) {
            operands.push_back(literal_expression(argument, *value, *natural));
        } else {
            return unsupported_expression(argument, std::string(kNoImplicitConversion));
        }
        if (std::holds_alternative<Unsupported>(operands.back().node)) {
            return std::move(operands.back());
        }
    }

    Expr expression;
    expression.type = convert_type(clang_getCursorType(cursor));
    expression.location = presumed_location(clang_getCursorLocation(cursor));
    if (operands.size() == 1) {
        if (chosen->op != BinaryOp::Sub || *natural) {
            return unsupported_expression(cursor, "'" + name + "' is not an operation of a mathematical domain");
        }
        expression.node = Minus{std::move(operands)};
        return expression;
    }
    expression.node = Binary{chosen->op, std::move(operands)};
    return expression;
}

// `@Z(x)` and `@N(x)`: the exact value of a modeled integer, or of the other
// domain's value, at the domain written. A literal is that value directly.
Expr conversion_into(CXCursor cursor, CXCursor operand, bool natural, const Signature& signature, const Locals& locals,
                     unsigned depth) {
    if (const std::optional<std::int64_t> value = literal_value(operand)) {
        return literal_expression(cursor, *value, natural);
    }
    const Type source = convert_type(clang_getCursorType(operand));
    const std::optional<bool> from = domain_of_cursor_type(operand);
    if (!from.has_value() && !integral(source)) {
        return unsupported_expression(cursor, "'" + source.spelling + "' is not a modeled integer type, so " +
                                                  domain_spelling(natural) + "(x) has no value for it (SPEC.md 19.1)");
    }
    Expr value = build_expression(operand, signature, locals, depth + 1);
    if (std::holds_alternative<Unsupported>(value.node) || from == natural) {
        return value;
    }
    Expr converted;
    converted.type = domain_type(natural);
    converted.location = presumed_location(clang_getCursorLocation(cursor));
    converted.node = Conversion{{std::move(value)}, true};
    return converted;
}

} // namespace

std::optional<bool> mathematical_domain(CXType canonical) {
    if (canonical.kind != CXType_Enum) {
        return std::nullopt;
    }
    const CXCursor declaration = clang_getTypeDeclaration(canonical);
    if (clang_getCursorKind(clang_getCursorSemanticParent(declaration)) != CXCursor_TranslationUnit) {
        return std::nullopt;
    }
    const std::string name = take(clang_getCursorSpelling(declaration));
    if (name == "$Z") {
        return false;
    }
    if (name == "$N") {
        return true;
    }
    return std::nullopt;
}

std::optional<Expr> domain_expression(CXCursor cursor, const Signature& signature, const Locals& locals,
                                      unsigned depth) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_CallExpr) {
        return operator_call(cursor, signature, locals, depth);
    }
    if (kind != CXCursor_CXXStaticCastExpr && kind != CXCursor_CStyleCastExpr &&
        kind != CXCursor_CXXFunctionalCastExpr) {
        return std::nullopt;
    }
    CXCursor operand = clang_getNullCursor();
    for (const CXCursor child : children_of(cursor)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            operand = child;
        }
    }
    const std::optional<bool> into = domain_of_cursor_type(cursor);
    const std::optional<bool> from =
        clang_Cursor_isNull(operand) != 0 ? std::nullopt : domain_of_cursor_type(unwrapped(operand));
    if (!into.has_value() && !from.has_value()) {
        return std::nullopt;
    }
    if (!into.has_value()) {
        return unsupported_expression(
            cursor, "a value of " + domain_spelling(*from) +
                        " has no conversion back to a machine integer: relate the two by stating that the machine "
                        "value equals it, as " +
                        domain_spelling(*from) + "(x) == e (SPEC.md CXXTYPE-007)");
    }
    if (kind != CXCursor_CXXFunctionalCastExpr || clang_Cursor_isNull(operand) != 0) {
        return unsupported_expression(cursor, "a conversion into " + domain_spelling(*into) + " is written " +
                                                  domain_spelling(*into) + "(x) (SPEC.md 19.1)");
    }
    return conversion_into(cursor, operand, *into, signature, locals, depth);
}

// Whether C++ guarantees the value Clang computes for the constant `variable`:
// a `constexpr` initializer is checked to be a constant expression, and a
// literal, a negated one or an enumerator performs no operation that could be
// undefined. Clang folds any other initializer it can, the overflowing
// `2147483647 + 1` included, which no constant expression is ([expr.const]).
bool initializer_is_checked(CXCursor variable) {
    CXCursor declaration = clang_getCursorDefinition(variable);
    if (clang_Cursor_isNull(declaration) != 0) {
        declaration = variable;
    }
    const CXTranslationUnit unit = clang_Cursor_getTranslationUnit(declaration);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(declaration), &tokens, &count);
    const std::string name = take(clang_getCursorSpelling(declaration));
    bool constant_expression = false;
    for (unsigned index = 0; index < count; ++index) {
        const std::string spelled = take(clang_getTokenSpelling(unit, tokens[index]));
        if (spelled == name || spelled == "=" || spelled == "{") {
            break;
        }
        constant_expression = constant_expression || spelled == "constexpr";
    }
    clang_disposeTokens(unit, tokens, count);
    if (constant_expression) {
        return true;
    }
    CXCursor initializer = clang_Cursor_getVarDeclInitializer(declaration);
    for (unsigned depth = 0; depth < kMaxExpressionDepth && clang_Cursor_isNull(initializer) == 0; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(initializer);
        const std::vector<CXCursor> inner = children_of(initializer);
        const bool sign =
            kind == CXCursor_UnaryOperator && (clang_getCursorUnaryOperatorKind(initializer) == CXUnaryOperator_Minus ||
                                               clang_getCursorUnaryOperatorKind(initializer) == CXUnaryOperator_Plus);
        if ((kind != CXCursor_UnexposedExpr && kind != CXCursor_ParenExpr && !sign) || inner.size() != 1) {
            break;
        }
        initializer = inner.front();
    }
    const CXCursorKind kind = clang_getCursorKind(initializer);
    return kind == CXCursor_IntegerLiteral || kind == CXCursor_CharacterLiteral ||
           kind == CXCursor_CXXBoolLiteralExpr ||
           (kind == CXCursor_DeclRefExpr &&
            clang_getCursorKind(clang_getCursorReferenced(initializer)) == CXCursor_EnumConstantDecl);
}

} // namespace cppl::clangbridge::detail
