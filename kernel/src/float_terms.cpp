#include "cppl/kernel/arithmetic.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <compare>
#include <cstdint>
#include <expected>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// Typing and normalization of `flit` and `fprim` (RFC 0030, "The term
// formers", "Normalization"). The values are formal/rocq/FloatKernel.v's,
// computed in floating.cpp.
namespace cppl::kernel {

namespace {

std::unexpected<CoreError> fail(CoreErrorKind kind, std::string detail) {
    return std::unexpected(CoreError{kind, std::move(detail)});
}

bool is_format(FloatFormat format) {
    return format == FloatFormat::Binary32 || format == FloatFormat::Binary64;
}

// The literal operand of format `format`, or nothing when the operand is not a
// literal. A literal of another format, or a non-canonical one, is malformed:
// the evaluation is proven only of canonical encodings of its own format.
std::expected<std::optional<std::uint64_t>, CoreError> literal_operand(const Term& operand, FloatFormat format) {
    const auto* literal = std::get_if<FloatLiteral>(&operand.node);
    if (literal == nullptr) {
        return std::optional<std::uint64_t>{};
    }
    if (literal->format != format || !floating::canonicalb(format, literal->bits)) {
        return fail(CoreErrorKind::MalformedLiteral,
                    "float literal " + describe(operand) + " is not a canonical " + describe(format) + " value");
    }
    return std::optional<std::uint64_t>{literal->bits};
}

std::unexpected<CoreError> beyond_bound(FloatOp op) {
    return fail(CoreErrorKind::NormalizationBudgetExhausted,
                describe(op) + " left the 128-bit bound its evaluation is proven to keep");
}

Term boolean(bool value) {
    return Term::literal(kBoolean, value ? 1 : 0);
}

// The value of a primitive on literal operands, all of its arguments given.
std::expected<Term, CoreError> fold(FloatOp op, const Type& annotation, const std::vector<std::uint64_t>& bits,
                                    FloatFormat format) {
    std::optional<std::uint64_t> value;
    switch (op) {
        case FloatOp::FAdd:
            value = floating::kadd(format, bits[0], bits[1]);
            break;
        case FloatOp::FSub:
            value = floating::ksub(format, bits[0], bits[1]);
            break;
        case FloatOp::FMul:
            value = floating::kmul(format, bits[0], bits[1]);
            break;
        case FloatOp::FDiv:
            value = floating::kdiv(format, bits[0], bits[1]);
            break;
        case FloatOp::FNeg:
            value = floating::kneg(format, bits[0]);
            break;
        case FloatOp::FEq:
        case FloatOp::FLt:
        case FloatOp::FLe:
        case FloatOp::FUnord: {
            const std::optional<std::strong_ordering> order = floating::kcompare(format, bits[0], bits[1]);
            if (op == FloatOp::FUnord) {
                return boolean(!order.has_value());
            }
            if (!order.has_value()) {
                return boolean(false);
            }
            if (op == FloatOp::FEq) {
                return boolean(std::is_eq(*order));
            }
            return boolean(op == FloatOp::FLt ? std::is_lt(*order) : std::is_lteq(*order));
        }
        case FloatOp::IsNan:
            return boolean(floating::classify(format, bits[0]) == floating::KClass::CNaN);
        case FloatOp::IsInf:
            return boolean(floating::classify(format, bits[0]) == floating::KClass::CInf);
        case FloatOp::IsFinite: {
            const floating::KClass kind = floating::classify(format, bits[0]);
            return boolean(kind == floating::KClass::CZero || kind == floating::KClass::CFin);
        }
        case FloatOp::Signbit:
            return boolean(floating::ksignbit(format, bits[0]));
        case FloatOp::FTrunc: {
            const std::optional<Wide> truncated = floating::ktrunc_wrap(format, bits[0], annotation.integer_type());
            if (!truncated.has_value()) {
                return beyond_bound(op);
            }
            return Term::literal(annotation.integer_type(), *truncated);
        }
        case FloatOp::FConvert:
            value = floating::kconvert(format, std::get<FloatType>(annotation.node).format, bits[0]);
            if (!value.has_value()) {
                return beyond_bound(op);
            }
            return Term::float_literal(std::get<FloatType>(annotation.node).format, *value);
        case FloatOp::FOfInt:
            break;
    }
    if (!value.has_value()) {
        return beyond_bound(op);
    }
    return Term::float_literal(format, *value);
}

} // namespace

std::expected<Type, CoreError> float_literal_type(const FloatLiteral& literal) {
    if (!is_format(literal.format)) {
        return fail(CoreErrorKind::MalformedType, "float literal of an unsupported format");
    }
    // A NaN only as the one NaN, and nothing past the format's width
    // (`canonicalb`): canonical encodings and values correspond one to one.
    if (!floating::canonicalb(literal.format, literal.bits)) {
        return fail(CoreErrorKind::MalformedLiteral, "float literal " + describe_float_bits(literal.bits) +
                                                         " is not a canonical " + describe(literal.format) +
                                                         " encoding");
    }
    return Type::floating(literal.format);
}

std::expected<Type, CoreError> float_primitive_type(FloatOp op, const Type& annotation,
                                                    std::span<const Type> arguments) {
    if (!is_supported(annotation)) {
        return fail(CoreErrorKind::MalformedType, describe(op) + " is annotated with an unsupported type");
    }
    if (arity(op) == 0) {
        return fail(CoreErrorKind::MalformedPrimitive, "unrecognized float primitive");
    }
    if (arguments.size() != arity(op)) {
        return fail(CoreErrorKind::ArityMismatch, describe(op) + " expects " + std::to_string(arity(op)) +
                                                      " arguments but received " + std::to_string(arguments.size()));
    }
    switch (op) {
        // A conversion's source type is its operand's own; the annotation is
        // the target.
        case FloatOp::FOfInt:
            if (!annotation.is_float() || !arguments[0].is_integer()) {
                return fail(CoreErrorKind::TypeMismatch, "fof_int converts an integer into a float type, not " +
                                                             describe(arguments[0]) + " into " + describe(annotation));
            }
            return annotation;
        case FloatOp::FTrunc:
            // A machine integer type, 1 <= w <= 64: the truncation of a float
            // may be past every bound `@Z` holds.
            if (!annotation.is_integer() || !is_machine(annotation.integer_type()) || !arguments[0].is_float()) {
                return fail(CoreErrorKind::TypeMismatch, "ftrunc converts a float into a machine integer type, not " +
                                                             describe(arguments[0]) + " into " + describe(annotation));
            }
            return annotation;
        case FloatOp::FConvert:
            if (!annotation.is_float() || !arguments[0].is_float()) {
                return fail(CoreErrorKind::TypeMismatch, "fconvert converts between float types, not " +
                                                             describe(arguments[0]) + " into " + describe(annotation));
            }
            return annotation;
        default:
            break;
    }
    // The arithmetic, the comparisons and the classification are stated at
    // their operands' type.
    if (!annotation.is_float()) {
        return fail(CoreErrorKind::TypeMismatch,
                    describe(op) + " is stated at a float type, not " + describe(annotation));
    }
    for (const Type& argument : arguments) {
        if (!(argument == annotation)) {
            return fail(CoreErrorKind::TypeMismatch,
                        describe(op) + " operates on " + describe(annotation) + " but received " + describe(argument));
        }
    }
    return yields_boolean(op) ? Type{kBoolean} : annotation;
}

std::expected<Term, CoreError> normalize_float_primitive(FloatOp op, const Type& annotation,
                                                         std::vector<Term> operands) {
    if (!is_supported(annotation) || arity(op) == 0 || operands.size() != arity(op)) {
        return fail(CoreErrorKind::MalformedPrimitive, "malformed float primitive " + describe(op));
    }
    // FOfInt folds an integer literal of any type, read at its own type.
    if (op == FloatOp::FOfInt) {
        const auto* integer = std::get_if<Literal>(&operands[0].node);
        if (integer != nullptr) {
            if (!annotation.is_float() || !is_supported(integer->type) ||
                !is_representable(integer->type, integer->value)) {
                return fail(CoreErrorKind::MalformedPrimitive, "malformed fof_int");
            }
            const FloatFormat format = std::get<FloatType>(annotation.node).format;
            const std::optional<std::uint64_t> value = floating::kof_int(format, literal_integer(*integer));
            if (!value.has_value()) {
                return beyond_bound(op);
            }
            return Term::float_literal(format, *value);
        }
        return Term::float_primitive(op, annotation, std::move(operands));
    }
    // The format the operands are read in: the annotation's for an operation
    // on float(F), the operand's own for a conversion from it.
    const bool from_operand = op == FloatOp::FTrunc || op == FloatOp::FConvert;
    std::optional<FloatFormat> format;
    if (from_operand) {
        if (const auto* literal = std::get_if<FloatLiteral>(&operands[0].node)) {
            format = literal->format;
        }
        if ((op == FloatOp::FTrunc && (!annotation.is_integer() || !is_machine(annotation.integer_type()))) ||
            (op == FloatOp::FConvert && !annotation.is_float())) {
            return fail(CoreErrorKind::MalformedPrimitive, "malformed " + describe(op));
        }
    } else {
        if (!annotation.is_float()) {
            return fail(CoreErrorKind::MalformedPrimitive, describe(op) + " is stated at a non-float type");
        }
        format = std::get<FloatType>(annotation.node).format;
    }
    std::vector<std::uint64_t> bits;
    bool literal = format.has_value();
    for (const Term& operand : operands) {
        if (!literal) {
            break;
        }
        auto read = literal_operand(operand, *format);
        if (!read) {
            return std::unexpected(read.error());
        }
        if (!read->has_value()) {
            literal = false;
            break;
        }
        bits.push_back(**read);
    }
    if (literal) {
        return fold(op, annotation, bits, *format);
    }
    // fadd and fmul are commutative in the model (`fadd_comm`, `fmul_comm`):
    // their operands are put in term order. Nothing else is rearranged.
    if ((op == FloatOp::FAdd || op == FloatOp::FMul) && std::is_gt(compare(operands[0], operands[1]))) {
        std::swap(operands[0], operands[1]);
    }
    return Term::float_primitive(op, annotation, std::move(operands));
}

} // namespace cppl::kernel
