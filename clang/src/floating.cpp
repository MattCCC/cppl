// `float` and `double` as the bridge reads them (SPEC.md FLOAT-001, RFC 0030).
//
// A floating value is modeled only on a target whose `float` and `double` are
// IEC 559 binary32 and binary64, evaluated with no excess precision and no
// contraction under nothing that relaxes IEEE 754 (SPEC.md FLOAT-004), which
// the driver establishes and the type conversion applies (types.cpp). There,
// every operation is read as the exact one Clang resolved, at the types Clang
// gave it after the usual arithmetic conversions, into a `Floating` node of
// its own: nothing stated of a machine integer is ever applied to a floating
// value, and nothing here reasons about one as a real number (FLOAT-002).
//
// A literal is the interchange encoding of the value Clang gives it, which is
// already rounded to its type; a minus written before one is the same value
// with its sign flipped, which is exact. The value is moved from Clang's
// evaluation into its encoding with no arithmetic: a `float` literal arrives
// widened to `double`, which is exact, and its binary32 encoding is read from
// that one by integer operations, refused where it is not exact.
//
// What C++ leaves undefined of an operation is owed where it is evaluated
// (obligations/definedness.cpp, FLOAT-003); nothing here assumes or decides
// it. Every floating form not read here is refused by name.

#include "floating.hpp"

#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "domains.hpp"
#include "expressions.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "statements.hpp"
#include "types.hpp"

#include <algorithm>
#include <bit>
#include <clang-c/Index.h>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

namespace {

bool floating_kind(CXTypeKind kind) {
    return kind >= CXType_Float && kind <= CXType_LongDouble;
}

// Whether `type` is a floating type of any kind, modeled or not.
bool floating_type(CXType type) {
    const CXType canonical = clang_getCanonicalType(type);
    return floating_kind(canonical.kind) || canonical.kind == CXType_Half || canonical.kind == CXType_Float16 ||
           canonical.kind == CXType_Float128 || canonical.kind == CXType_BFloat16 || canonical.kind == CXType_Ibm128;
}

CXCursor unwrapped(CXCursor cursor) {
    while (clang_getCursorKind(cursor) == CXCursor_UnexposedExpr || clang_getCursorKind(cursor) == CXCursor_ParenExpr) {
        const std::vector<CXCursor> inner = children_of(cursor);
        if (inner.size() != 1 || clang_equalTypes(clang_getCanonicalType(clang_getCursorType(cursor)),
                                                  clang_getCanonicalType(clang_getCursorType(inner[0]))) == 0) {
            break;
        }
        cursor = inner[0];
    }
    return cursor;
}

// Whether a conversion between `outer` and `nested` involves a floating type
// and every floating type it involves is modeled. Any other is left to what
// reads the rest of the program, which refuses it.
bool modeled_pair(CXType outer, CXType nested) {
    const bool from = floating_type(nested);
    const bool to = floating_type(outer);
    return (from || to) && (!from || convert_type(nested).kind == TypeKind::Float) &&
           (!to || convert_type(outer).kind == TypeKind::Float);
}

// Why a floating type is not modeled here, naming it.
std::string unmodeled(const Type& type) {
    std::string reason = "floating-point values are not modeled: '" + type.spelling + "'";
    if (!type.representation.rejection.empty()) {
        reason += " is not modeled because " + type.representation.rejection;
    }
    return reason;
}

Expr floating(CXCursor at, Type type, Floating node) {
    Expr expression;
    expression.type = std::move(type);
    expression.location = presumed_location(clang_getCursorLocation(at));
    expression.node = std::move(node);
    return expression;
}

// The most arms the selections one floating operation reads hold together.
constexpr std::size_t kMaxSelectedArms = 64;

// The floating `?:` that `value` is, or null.
const Conditional* selection(const Expr& value) {
    const auto* choice = std::get_if<Conditional>(&value.node);
    return choice != nullptr && value.type.kind == TypeKind::Float && choice->operands.size() == 3 ? choice : nullptr;
}

std::size_t arms_of(const Expr& value) {
    const Conditional* choice = selection(value);
    return choice == nullptr ? 1 : arms_of(choice->operands[1]) + arms_of(choice->operands[2]);
}

// `op` on `operands`, of `type`. The core selects between integers only, so an
// operation that reads a floating `?:` is the `?:` of the operation on each arm:
// the condition is evaluated once and then exactly one arm, as C++ evaluates
// them, and the operation and every other operand with it ([expr.cond]).
Expr selected_operation(CXCursor at, const Type& type, FloatOperation op, std::vector<Expr> operands) {
    for (std::size_t index = 0; index < operands.size(); ++index) {
        const Conditional* choice = selection(operands[index]);
        if (choice == nullptr) {
            continue;
        }
        std::vector<Expr> arms = choice->operands;
        std::vector<Expr> otherwise = operands;
        operands[index] = std::move(arms[1]);
        otherwise[index] = std::move(arms[2]);
        Expr chosen;
        chosen.type = type;
        chosen.location = presumed_location(clang_getCursorLocation(at));
        chosen.node = Conditional{{std::move(arms[0]), selected_operation(at, type, op, std::move(operands)),
                                   selected_operation(at, type, op, std::move(otherwise))}};
        return chosen;
    }
    return floating(at, type, Floating{op, 0, std::move(operands)});
}

// `op` on `operands`, where the selections they hold are few enough to state.
Expr operation(CXCursor at, const Type& type, FloatOperation op, std::vector<Expr> operands) {
    std::size_t arms = 1;
    for (const Expr& operand : operands) {
        arms *= arms_of(operand);
        if (arms > kMaxSelectedArms) {
            return unsupported_expression(at, "a floating operation over the values of more than " +
                                                  std::to_string(kMaxSelectedArms) + " arms of '?:' is not modeled");
        }
    }
    return selected_operation(at, type, op, std::move(operands));
}

// The binary32 encoding of the value binary64 `bits` encodes, where that
// value is one binary32 holds exactly, read from the encoding alone: no host
// floating-point arithmetic decides it (TRUST.md TCB-ARITH-008).
std::optional<std::uint32_t> exact_binary32(std::uint64_t bits) {
    const std::uint32_t sign = static_cast<std::uint32_t>(bits >> 63U) << 31U;
    const auto exponent = static_cast<std::int64_t>((bits >> 52U) & 0x7FFU);
    const std::uint64_t fraction = bits & ((std::uint64_t{1} << 52U) - 1U);
    if (exponent == 0 && fraction == 0) {
        return sign;
    }
    // A binary64 subnormal is far below binary32's least value.
    if (exponent == 0) {
        return std::nullopt;
    }
    const std::int64_t power = exponent - 1023;
    if (power >= -126 && power <= 127) {
        if ((fraction & ((std::uint64_t{1} << 29U) - 1U)) != 0) {
            return std::nullopt;
        }
        return sign | (static_cast<std::uint32_t>(power + 127) << 23U) | static_cast<std::uint32_t>(fraction >> 29U);
    }
    // A binary32 subnormal: the significand, 2^52 + fraction, scaled to
    // units of 2^-149, with nothing shifted out.
    if (power >= -149 && power < -126) {
        const std::uint64_t significand = (std::uint64_t{1} << 52U) | fraction;
        const auto shift = static_cast<unsigned>(-(power + 97));
        if ((significand & ((std::uint64_t{1} << shift) - 1U)) != 0) {
            return std::nullopt;
        }
        return sign | static_cast<std::uint32_t>(significand >> shift);
    }
    return std::nullopt;
}

} // namespace

// The encoding at `type` of the value Clang evaluates `cursor` to in its type, a
// NaN as the one a literal of the core has, or why it has none. Clang gives the
// value as a binary64, which holds a binary32 value exactly; its encoding is
// read as it is.
std::expected<std::uint64_t, std::string> evaluated_encoding(CXCursor cursor, const Type& type) {
    CXEvalResult evaluated = clang_Cursor_Evaluate(cursor);
    if (evaluated == nullptr) {
        return std::unexpected("Clang could not evaluate this floating constant");
    }
    const bool is_float = clang_EvalResult_getKind(evaluated) == CXEval_Float;
    const auto value = std::bit_cast<std::uint64_t>(is_float ? clang_EvalResult_getAsDouble(evaluated) : 0.0);
    clang_EvalResult_dispose(evaluated);
    if (!is_float) {
        return std::unexpected("this floating constant does not evaluate to a floating value");
    }
    const bool single = type.width == 32;
    const std::uint64_t magnitude = value & ~(std::uint64_t{1} << 63U);
    constexpr std::uint64_t kInfinity = std::uint64_t{0x7FF} << 52U;
    // A NaN has no sign and no payload here: the core has one (KERNEL.md 4).
    if (magnitude > kInfinity) {
        return single ? std::uint64_t{0x7FC0'0000U} : std::uint64_t{0x7FF8'0000'0000'0000U};
    }
    if (!single) {
        return value;
    }
    if (magnitude == kInfinity) {
        return ((value >> 63U) << 31U) | std::uint64_t{0x7F80'0000U};
    }
    const std::optional<std::uint32_t> narrowed = exact_binary32(value);
    if (!narrowed.has_value()) {
        return std::unexpected("Clang's value of this 'float' constant is not a 'float' value");
    }
    return std::uint64_t{*narrowed};
}

namespace {

// Whether `bits` encodes an infinity or a NaN in the format of `type`.
bool not_finite(std::uint64_t bits, const Type& type) {
    return type.width == 32 ? ((bits >> 23U) & 0xFFU) == 0xFFU : ((bits >> 52U) & 0x7FFU) == 0x7FFU;
}

// The literal `cursor` is, its sign flipped where `negated`, at the modeled
// floating type `type`.
Expr literal(CXCursor at, CXCursor cursor, const Type& type, bool negated) {
    const std::expected<std::uint64_t, std::string> encoded = evaluated_encoding(cursor, type);
    if (!encoded) {
        return unsupported_expression(at, encoded.error());
    }
    // A literal whose value is outside its type's range is ill-formed
    // ([lex.fcon]); Clang gives it an infinity and only warns.
    if (not_finite(*encoded, type)) {
        return unsupported_expression(at, "the value of this floating literal is not in the range of '" +
                                              type.spelling + "', which makes the program ill-formed ([lex.fcon])");
    }
    std::uint64_t bits = *encoded;
    if (negated) {
        bits ^= std::uint64_t{1} << (type.width == 32 ? 31U : 63U);
    }
    return floating(at, type, Floating{FloatOperation::Literal, bits, {}});
}

// Whether a floating literal stands anywhere in `expression`, or it nests deeper
// than is read.
bool writes_literal(CXCursor expression, unsigned depth = 0) {
    return depth > kMaxExpressionDepth || clang_getCursorKind(expression) == CXCursor_FloatingLiteral ||
           std::ranges::any_of(children_of(expression),
                               [depth](CXCursor child) { return writes_literal(child, depth + 1); });
}

// Whether a literal its type does not hold stands anywhere in `expression`, or
// it nests deeper than is read.
bool writes_out_of_range(CXCursor expression, unsigned depth = 0) {
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    if (clang_getCursorKind(expression) == CXCursor_FloatingLiteral) {
        const Type type = convert_type(clang_getCursorType(expression));
        if (type.kind != TypeKind::Float) {
            return true;
        }
        const std::expected<std::uint64_t, std::string> encoded = evaluated_encoding(expression, type);
        return !encoded || not_finite(*encoded, type);
    }
    return std::ranges::any_of(children_of(expression),
                               [depth](CXCursor child) { return writes_out_of_range(child, depth + 1); });
}

// The constant `cursor` names: a variable of static storage, `const` and not
// `volatile`, of a modeled floating type. It holds the value its initializer
// gives it for the whole run, which is the one Clang computes where C++ checks
// that initializer to be a constant expression, or it is a literal.
std::optional<Expr> named_constant(CXCursor cursor, const Type& type) {
    const CXCursor variable = clang_getCursorReferenced(cursor);
    if (clang_getCursorKind(variable) != CXCursor_VarDecl || clang_Cursor_hasVarDeclGlobalStorage(variable) == 0) {
        return std::nullopt;
    }
    const CXType declared = clang_getCursorType(variable);
    if (clang_isConstQualifiedType(declared) == 0 || clang_isVolatileQualifiedType(declared) != 0) {
        return std::nullopt;
    }
    const std::string name = "'" + take(clang_getCursorSpelling(variable)) + "'";
    if (!initializer_is_checked(variable)) {
        return unsupported_expression(cursor, name + " is a constant whose initializer is neither 'constexpr' nor a "
                                                     "literal, so C++ does not check that it is a constant "
                                                     "expression; declare it 'constexpr'");
    }
    CXCursor definition = clang_getCursorDefinition(variable);
    if (clang_Cursor_isNull(definition) != 0) {
        definition = variable;
    }
    if (writes_out_of_range(definition)) {
        return unsupported_expression(cursor, name + " is a constant whose initializer writes a literal not in the "
                                                     "range of its type, which makes the program ill-formed "
                                                     "([lex.fcon])");
    }
    const std::expected<std::uint64_t, std::string> encoded = evaluated_encoding(cursor, type);
    if (!encoded) {
        return unsupported_expression(cursor, name + " is a constant whose value Clang cannot compute");
    }
    // Every literal here is finite, so an infinity or a NaN beside one is the
    // result of an operation C++ leaves undefined (SPEC.md FLOAT-003), which
    // Clang computes as IEC 559 defines it.
    if (not_finite(*encoded, type) && writes_literal(definition)) {
        return unsupported_expression(cursor, name + " is a constant whose initializer overflows or is invalid, "
                                                     "which C++ leaves undefined (SPEC.md FLOAT-003)");
    }
    return floating(cursor, type, Floating{FloatOperation::Literal, *encoded, {}});
}

// The floating literal `cursor` is, possibly beneath a written minus, or
// nothing when it is not one.
std::optional<std::pair<CXCursor, bool>> written_literal(CXCursor cursor) {
    cursor = unwrapped(cursor);
    if (clang_getCursorKind(cursor) == CXCursor_FloatingLiteral) {
        return std::pair{cursor, false};
    }
    if (clang_getCursorKind(cursor) == CXCursor_UnaryOperator &&
        clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_Minus) {
        const std::vector<CXCursor> inner = children_of(cursor);
        if (inner.size() == 1) {
            const CXCursor operand = unwrapped(inner[0]);
            if (clang_getCursorKind(operand) == CXCursor_FloatingLiteral) {
                return std::pair{operand, true};
            }
        }
    }
    return std::nullopt;
}

// Why a conversion between a floating type and one this does not pair with it is
// refused.
Expr unmodeled_conversion(CXCursor at, const Type& from, const Type& to) {
    return unsupported_expression(at, "a conversion from '" + from.spelling + "' to '" + to.spelling +
                                          "' is not modeled: only a built-in integer type, 'bool' or another floating "
                                          "type converts to or from a floating type here");
}

std::optional<FloatOperation> binary_operation(CXBinaryOperatorKind kind) {
    switch (kind) {
        case CXBinaryOperator_Add:
            return FloatOperation::Add;
        case CXBinaryOperator_Sub:
            return FloatOperation::Sub;
        case CXBinaryOperator_Mul:
            return FloatOperation::Mul;
        case CXBinaryOperator_Div:
            return FloatOperation::Div;
        case CXBinaryOperator_EQ:
            return FloatOperation::Equal;
        case CXBinaryOperator_NE:
            return FloatOperation::NotEqual;
        case CXBinaryOperator_LT:
            return FloatOperation::Less;
        case CXBinaryOperator_LE:
            return FloatOperation::LessEqual;
        case CXBinaryOperator_GT:
            return FloatOperation::Greater;
        case CXBinaryOperator_GE:
            return FloatOperation::GreaterEqual;
        default:
            return std::nullopt;
    }
}

std::optional<Expr> read_floating(CXCursor cursor, const Signature& signature, const Locals& locals, unsigned depth);

// The value of `cursor` as an operand of a floating operation, which a floating
// `?:` may be: the operation is then taken on each of its arms.
Expr operand_value(CXCursor cursor, const Signature& signature, const Locals& locals, unsigned depth) {
    const std::vector<CXCursor> wrapped = children_of(cursor);
    const CXCursorKind kind = clang_getCursorKind(cursor);
    const bool chosen = signature.chosen != nullptr && chosen_for(*signature.chosen, cursor) != nullptr;
    if (!chosen && depth <= kMaxExpressionDepth) {
        if ((kind == CXCursor_ParenExpr || kind == CXCursor_UnexposedExpr) && wrapped.size() == 1 &&
            floating_type(clang_getCursorType(cursor)) &&
            same_modeled_value(convert_type(clang_getCursorType(cursor)),
                               convert_type(clang_getCursorType(wrapped.front())))) {
            return operand_value(wrapped.front(), signature, locals, depth + 1);
        }
        if (std::optional<Expr> read = read_floating(cursor, signature, locals, depth)) {
            return std::move(*read);
        }
    }
    return build_expression(cursor, signature, locals, depth);
}

// The conversion of the value `operand` denotes from `from` to `to`, at least
// one of them floating, as Clang resolved it at `at`.
Expr conversion(CXCursor at, CXCursor operand, const Type& from, const Type& to, const Signature& signature,
                const Locals& locals, unsigned depth) {
    if (!floating_pair(from, to)) {
        return unmodeled_conversion(at, from, to);
    }
    Expr value = operand_value(operand, signature, locals, depth + 1);
    if (std::holds_alternative<Unsupported>(value.node)) {
        return value;
    }
    return floating_conversion(std::move(value), to, at);
}

} // namespace

bool floating_pair(const Type& from, const Type& to) {
    const auto arithmetic = [](const Type& type) {
        return type.kind == TypeKind::Float || type.kind == TypeKind::Bool || integral(type);
    };
    return (from.kind == TypeKind::Float || to.kind == TypeKind::Float) && arithmetic(from) && arithmetic(to);
}

Expr floating_conversion(Expr operand, const Type& to, CXCursor at) {
    if (std::holds_alternative<Unsupported>(operand.node)) {
        return operand;
    }
    if (!floating_pair(operand.type, to)) {
        return unmodeled_conversion(at, operand.type, to);
    }
    Type target = to;
    target.refinements.clear();
    if (to.kind == TypeKind::Float && operand.type.kind == TypeKind::Float && to.width == operand.type.width) {
        return operand;
    }
    if (to.kind == TypeKind::Bool) {
        // Whether the value is other than a zero, +0 or -0, which a NaN and an
        // infinity are ([conv.bool]): `!=` with +0 holds of exactly those.
        Expr zero = scalar_constant(operand.type, 0, at);
        return operation(at, target, FloatOperation::NotEqual, {std::move(operand), std::move(zero)});
    }
    // An integer of at most 64 bits, or a `bool`, converts to a value in either
    // format's range, rounded where it is not exact ([conv.fpint]).
    const FloatOperation op = to.kind != TypeKind::Float             ? FloatOperation::Truncate
                              : operand.type.kind == TypeKind::Float ? FloatOperation::Convert
                                                                     : FloatOperation::FromInteger;
    return operation(at, target, op, {std::move(operand)});
}

std::expected<std::uint64_t, std::string> floating_constant(CXCursor expression, const Type& type) {
    if (writes_out_of_range(expression)) {
        return std::unexpected("it writes a literal not in the range of its type, which makes the program ill-formed "
                               "([lex.fcon])");
    }
    std::expected<std::uint64_t, std::string> encoded = evaluated_encoding(expression, type);
    if (encoded && not_finite(*encoded, type)) {
        return std::unexpected("its value is an infinity or a NaN, which a conversion that overflows gives as well "
                               "(SPEC.md FLOAT-003)");
    }
    return encoded;
}

bool literal_floating_value(CXCursor expression) {
    CXCursor value = expression;
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(value);
        if (kind == CXCursor_FloatingLiteral || kind == CXCursor_IntegerLiteral) {
            return true;
        }
        if (kind == CXCursor_DeclRefExpr) {
            const CXCursor named = clang_getCursorReferenced(value);
            const CXType declared = clang_getCursorType(named);
            return clang_getCursorKind(named) == CXCursor_VarDecl && clang_Cursor_hasVarDeclGlobalStorage(named) != 0 &&
                   clang_isConstQualifiedType(declared) != 0 && clang_isVolatileQualifiedType(declared) == 0 &&
                   initializer_is_checked(named);
        }
        const std::vector<CXCursor> inner = children_of(value);
        if (kind == CXCursor_InitListExpr && inner.empty()) {
            return true;
        }
        const bool sign =
            kind == CXCursor_UnaryOperator && (clang_getCursorUnaryOperatorKind(value) == CXUnaryOperator_Minus ||
                                               clang_getCursorUnaryOperatorKind(value) == CXUnaryOperator_Plus);
        if ((kind != CXCursor_UnexposedExpr && kind != CXCursor_ParenExpr && kind != CXCursor_InitListExpr && !sign) ||
            inner.size() != 1) {
            return false;
        }
        value = inner.front();
    }
    return false;
}

namespace {

std::optional<Expr> read_floating(CXCursor cursor, const Signature& signature, const Locals& locals, unsigned depth) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    const CXType written = clang_getCursorType(cursor);

    if (const std::optional<std::pair<CXCursor, bool>> found = written_literal(cursor);
        found.has_value() && floating_type(written)) {
        const Type type = convert_type(written);
        if (type.kind != TypeKind::Float) {
            return unsupported_expression(cursor, unmodeled(type));
        }
        return literal(cursor, found->first, type, found->second);
    }

    if (kind == CXCursor_DeclRefExpr && floating_type(written)) {
        const Type type = convert_type(written);
        return type.kind == TypeKind::Float ? named_constant(cursor, type) : std::nullopt;
    }

    // A braced floating value is its one element converted as an initializer is,
    // or, empty, +0 ([dcl.init.list]); Clang refuses a narrowing one of anything
    // but a constant the type holds.
    if (kind == CXCursor_InitListExpr && floating_type(written)) {
        const Type type = convert_type(written);
        const std::vector<CXCursor> elements = children_of(cursor);
        if (type.kind != TypeKind::Float) {
            return unsupported_expression(cursor, unmodeled(type));
        }
        if (elements.empty()) {
            return scalar_constant(type, 0, cursor);
        }
        if (elements.size() != 1) {
            return unsupported_expression(cursor, "a braced list of '" + type.spelling + "' has more than one element");
        }
        Expr value = operand_value(elements.front(), signature, locals, depth + 1);
        const Type given = value.type;
        std::optional<Expr> converted = scalar_conversion(std::move(value), type, cursor);
        return converted ? std::move(*converted) : unmodeled_conversion(cursor, given, type);
    }

    if (kind == CXCursor_UnaryOperator && floating_type(written)) {
        const Type type = convert_type(written);
        const std::vector<CXCursor> inner = children_of(cursor);
        if (type.kind != TypeKind::Float) {
            return std::nullopt;
        }
        if (inner.size() != 1) {
            return unsupported_expression(cursor, "malformed floating operation");
        }
        const CXUnaryOperatorKind op = clang_getCursorUnaryOperatorKind(cursor);
        if (op == CXUnaryOperator_Plus) {
            return operand_value(inner[0], signature, locals, depth + 1);
        }
        if (op != CXUnaryOperator_Minus) {
            return unsupported_expression(cursor, "operator '" + take(clang_getUnaryOperatorKindSpelling(op)) +
                                                      "' on '" + type.spelling + "' is not modeled");
        }
        Expr operand = operand_value(inner[0], signature, locals, depth + 1);
        if (std::holds_alternative<Unsupported>(operand.node)) {
            return operand;
        }
        return operation(cursor, type, FloatOperation::Neg, {std::move(operand)});
    }

    if (kind == CXCursor_BinaryOperator || kind == CXCursor_CompoundAssignOperator) {
        const std::vector<CXCursor> inner = children_of(cursor);
        if (inner.size() != 2 ||
            (!floating_type(clang_getCursorType(inner[0])) && !floating_type(clang_getCursorType(inner[1])))) {
            return std::nullopt;
        }
        if (kind == CXCursor_CompoundAssignOperator) {
            return std::nullopt;
        }
        const CXBinaryOperatorKind op = clang_getCursorBinaryOperatorKind(cursor);
        const std::optional<FloatOperation> named = binary_operation(op);
        const Type left = convert_type(clang_getCursorType(inner[0]));
        const Type right = convert_type(clang_getCursorType(inner[1]));
        if (left.kind != TypeKind::Float || right.kind != TypeKind::Float) {
            return std::nullopt;
        }
        if (!named.has_value()) {
            return op == CXBinaryOperator_Assign
                       ? std::nullopt
                       : std::optional<Expr>{unsupported_expression(
                             cursor, "operator '" + take(clang_getBinaryOperatorKindSpelling(op)) + "' on '" +
                                         left.spelling + "' is not modeled")};
        }
        if (left.width != right.width) {
            return unsupported_expression(cursor, "malformed floating operation: its operands have two types");
        }
        const Type type = convert_type(written);
        const bool comparison = *named >= FloatOperation::Equal && *named <= FloatOperation::GreaterEqual;
        if (comparison ? type.kind != TypeKind::Bool : (type.kind != TypeKind::Float || type.width != left.width)) {
            return unsupported_expression(cursor, "malformed floating operation: its type is not its operands'");
        }
        std::vector<Expr> operands;
        for (const CXCursor& child : inner) {
            Expr operand = operand_value(child, signature, locals, depth + 1);
            if (std::holds_alternative<Unsupported>(operand.node)) {
                return operand;
            }
            operands.push_back(std::move(operand));
        }
        return operation(cursor, type, *named, std::move(operands));
    }

    // The selection C++ makes of two floating values, which the operation
    // reading it is taken on each arm of.
    if (kind == CXCursor_ConditionalOperator && convert_type(written).kind == TypeKind::Float) {
        const std::vector<CXCursor> parts = children_of(cursor);
        if (parts.size() != 3) {
            return unsupported_expression(cursor, "malformed conditional expression");
        }
        Expr condition = build_expression(parts[0], signature, locals, depth + 1);
        Expr first = operand_value(parts[1], signature, locals, depth + 1);
        Expr second = operand_value(parts[2], signature, locals, depth + 1);
        for (Expr* part : {&condition, &first, &second}) {
            if (std::holds_alternative<Unsupported>(part->node)) {
                return std::move(*part);
            }
        }
        Expr chosen;
        chosen.type = convert_type(written);
        chosen.location = presumed_location(clang_getCursorLocation(cursor));
        chosen.node = Conditional{{std::move(condition), std::move(first), std::move(second)}};
        return chosen;
    }

    // An implicit conversion Clang put in the program: an integer or `bool`
    // to a floating type, one floating type to another, or a floating value
    // to an integer type.
    if (kind == CXCursor_UnexposedExpr) {
        const std::vector<CXCursor> inner = children_of(cursor);
        if (inner.size() != 1) {
            return std::nullopt;
        }
        const CXType outer = clang_getCanonicalType(written);
        const CXType nested = clang_getCanonicalType(clang_getCursorType(inner[0]));
        if (clang_equalTypes(outer, nested) != 0 || !modeled_pair(outer, nested)) {
            return std::nullopt;
        }
        return conversion(cursor, inner[0], convert_type(nested), convert_type(outer), signature, locals, depth);
    }

    // A cast written to or from a floating type is the conversion it names,
    // which Clang records on the cast or on an implicit node beneath it.
    if (kind == CXCursor_CXXStaticCastExpr || kind == CXCursor_CStyleCastExpr ||
        kind == CXCursor_CXXFunctionalCastExpr) {
        const std::vector<CXCursor> children = children_of(cursor);
        const CXCursor* operand = nullptr;
        for (const CXCursor& child : children) {
            if (clang_isExpression(clang_getCursorKind(child)) != 0) {
                operand = &child;
                break;
            }
        }
        if (operand == nullptr) {
            return std::nullopt;
        }
        const CXType outer = clang_getCanonicalType(written);
        const CXType nested = clang_getCanonicalType(clang_getCursorType(*operand));
        if (!modeled_pair(outer, nested)) {
            return std::nullopt;
        }
        if (clang_equalTypes(outer, nested) != 0) {
            return operand_value(*operand, signature, locals, depth + 1);
        }
        return conversion(cursor, *operand, convert_type(nested), convert_type(outer), signature, locals, depth);
    }
    return std::nullopt;
}

} // namespace

std::optional<Expr> floating_expression(CXCursor cursor, const Signature& signature, const Locals& locals,
                                        unsigned depth) {
    std::optional<Expr> read = read_floating(cursor, signature, locals, depth);
    // A statement that computes one is lowered once per arm before it is read
    // (statements.hpp `selected_reading`); anywhere else no term states which of
    // its two values it is.
    if (read.has_value() && selection(*read) != nullptr) {
        return unsupported_expression(cursor, "a '?:' whose value is a floating value is modeled only where a "
                                              "floating operation reads it, or in a declaration of one local, an "
                                              "assignment, a call or a return");
    }
    return read;
}

} // namespace cppl::clangbridge::detail
