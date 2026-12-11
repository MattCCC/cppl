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
#include "expressions.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <bit>
#include <clang-c/Index.h>
#include <cstdint>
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

// The encoding of the literal `cursor` denotes, its sign flipped where
// `negated`, at the modeled floating type `type`. Clang evaluates the literal
// in its type and gives the value as a binary64, which holds a binary32 value
// exactly; its encoding is read as it is.
Expr literal(CXCursor at, CXCursor cursor, const Type& type, bool negated) {
    CXEvalResult evaluated = clang_Cursor_Evaluate(cursor);
    if (evaluated == nullptr) {
        return unsupported_expression(at, "Clang could not evaluate this floating literal");
    }
    const bool is_float = clang_EvalResult_getKind(evaluated) == CXEval_Float;
    const auto value = std::bit_cast<std::uint64_t>(is_float ? clang_EvalResult_getAsDouble(evaluated) : 0.0);
    clang_EvalResult_dispose(evaluated);
    if (!is_float) {
        return unsupported_expression(at, "this floating literal does not evaluate to a floating value");
    }
    // A literal whose value is outside its type's range is ill-formed
    // ([lex.fcon]); Clang gives it an infinity and only warns.
    if (((value >> 52U) & 0x7FFU) == 0x7FFU) {
        return unsupported_expression(at, "the value of this floating literal is not in the range of '" +
                                              type.spelling + "', which makes the program ill-formed ([lex.fcon])");
    }
    std::uint64_t bits = value;
    if (type.width == 32) {
        const std::optional<std::uint32_t> narrowed = exact_binary32(value);
        if (!narrowed.has_value()) {
            return unsupported_expression(at, "Clang's value of this 'float' literal is not a 'float' value");
        }
        bits = *narrowed;
    }
    if (negated) {
        bits ^= std::uint64_t{1} << (type.width == 32 ? 31U : 63U);
    }
    return floating(at, type, Floating{FloatOperation::Literal, bits, {}});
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

// The conversion of the value `operand` denotes from `from` to `to`, at least
// one of them floating, as Clang resolved it at `at`.
Expr conversion(CXCursor at, CXCursor operand, const Type& from, const Type& to, const Signature& signature,
                const Locals& locals, unsigned depth) {
    if (from.kind != TypeKind::Float && from.kind != TypeKind::Int && from.kind != TypeKind::Bool) {
        return unsupported_expression(at, "a conversion from '" + from.spelling + "' to '" + to.spelling +
                                              "' is not modeled");
    }
    if (to.kind == TypeKind::Unsupported) {
        return unsupported_expression(at, "a conversion from '" + from.spelling + "' to '" + to.spelling +
                                              "' is not modeled");
    }
    FloatOperation op = FloatOperation::Convert;
    if (to.kind == TypeKind::Float && from.kind == TypeKind::Float) {
        if (to.width == from.width) {
            return build_expression(operand, signature, locals, depth + 1);
        }
    } else if (to.kind == TypeKind::Float) {
        // An integer of at most 64 bits, or a `bool`, converts to a value
        // in either format's range, rounded where it is not exact
        // ([conv.fpint]).
        if (from.kind == TypeKind::Int && !integral(from)) {
            return unsupported_expression(at, "a conversion from '" + from.spelling + "' to '" + to.spelling +
                                                  "' is not modeled: only a built-in integer type or 'bool' converts "
                                                  "to a floating type here");
        }
        op = FloatOperation::FromInteger;
    } else if (to.kind == TypeKind::Bool) {
        return unsupported_expression(at, "a conversion from '" + from.spelling +
                                              "' to 'bool' is not modeled: a floating value's truth is not read here");
    } else if (integral(to)) {
        op = FloatOperation::Truncate;
    } else {
        return unsupported_expression(at, "a conversion from '" + from.spelling + "' to '" + to.spelling +
                                              "' is not modeled: a floating value converts only to a built-in integer "
                                              "type or another floating type here");
    }
    Expr value = build_expression(operand, signature, locals, depth + 1);
    if (std::holds_alternative<Unsupported>(value.node)) {
        return value;
    }
    std::vector<Expr> operands;
    operands.push_back(std::move(value));
    return floating(at, to, Floating{op, 0, std::move(operands)});
}

} // namespace

std::optional<Expr> floating_expression(CXCursor cursor, const Signature& signature, const Locals& locals,
                                        unsigned depth) {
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
            return build_expression(inner[0], signature, locals, depth + 1);
        }
        if (op != CXUnaryOperator_Minus) {
            return unsupported_expression(cursor, "operator '" + take(clang_getUnaryOperatorKindSpelling(op)) +
                                                      "' on '" + type.spelling + "' is not modeled");
        }
        Expr operand = build_expression(inner[0], signature, locals, depth + 1);
        if (std::holds_alternative<Unsupported>(operand.node)) {
            return operand;
        }
        std::vector<Expr> operands;
        operands.push_back(std::move(operand));
        return floating(cursor, type, Floating{FloatOperation::Neg, 0, std::move(operands)});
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
        const std::optional<FloatOperation> operation = binary_operation(op);
        const Type left = convert_type(clang_getCursorType(inner[0]));
        const Type right = convert_type(clang_getCursorType(inner[1]));
        if (left.kind != TypeKind::Float || right.kind != TypeKind::Float) {
            return std::nullopt;
        }
        if (!operation.has_value()) {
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
        const bool comparison = *operation >= FloatOperation::Equal && *operation <= FloatOperation::GreaterEqual;
        if (comparison ? type.kind != TypeKind::Bool : (type.kind != TypeKind::Float || type.width != left.width)) {
            return unsupported_expression(cursor, "malformed floating operation: its type is not its operands'");
        }
        std::vector<Expr> operands;
        for (const CXCursor& child : inner) {
            Expr operand = build_expression(child, signature, locals, depth + 1);
            if (std::holds_alternative<Unsupported>(operand.node)) {
                return operand;
            }
            operands.push_back(std::move(operand));
        }
        return floating(cursor, type, Floating{*operation, 0, std::move(operands)});
    }

    // The selection C++ makes of two floating values is not one the core
    // states: its `select` is over integers.
    if (kind == CXCursor_ConditionalOperator && convert_type(written).kind == TypeKind::Float) {
        return unsupported_expression(cursor, "a '?:' whose value is a floating value is not modeled");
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
            return build_expression(*operand, signature, locals, depth + 1);
        }
        return conversion(cursor, *operand, convert_type(nested), convert_type(outer), signature, locals, depth);
    }
    return std::nullopt;
}

} // namespace cppl::clangbridge::detail
