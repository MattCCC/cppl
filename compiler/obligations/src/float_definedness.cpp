// What C++ leaves undefined of a floating operation, owed on every path that
// evaluates it (SPEC.md FLOAT-003), read as the standard's text states it and
// never discharged by appeal to what IEC 559 defines there:
//
// - a division owes a divisor that is not a zero, +0 or -0 ([expr.mul]/4);
// - an arithmetic operation, and a conversion to a narrower format, owe that
//   the result is an infinity only if an operand is one and a NaN only if an
//   operand is one: neither an overflow nor an invalid operation
//   ([expr.pre]/4, [conv.double]);
// - a conversion to an integer type owes a finite value whose truncation the
//   type holds ([conv.fpint]).
//
// An inexact or underflowing result owes nothing: it is in the type's range.
// A conversion from an integer of at most 64 bits owes nothing either: every
// such value is within binary32's range, and one between two of its values
// is rounded ([conv.fpint]/2), as the core's `fof_int` states it.
//
// Each condition is one boolean term stated with the core's float
// classification and comparisons, so a condition on literals is decided by
// the kernel's own evaluation, and on anything else it is owed as stated.

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"
#include "definedness.hpp"
#include "lowering.hpp"

#include <cstdint>
#include <expected>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

namespace {

using Op = vir::Floating::Op;

kernel::Term bit(std::int64_t value) {
    return kernel::Term::literal(kernel::kBoolean, value);
}

// `if c then a else b` at the boolean type.
kernel::Term select(kernel::Term condition, kernel::Term when_true, kernel::Term when_false) {
    return kernel::Term::primitive(kernel::PrimOp::Select, kernel::kBoolean,
                                   {std::move(condition), std::move(when_true), std::move(when_false)});
}

kernel::Term classify(kernel::FloatOp op, const kernel::Type& type, kernel::Term value) {
    return kernel::Term::float_primitive(op, type, {std::move(value)});
}

kernel::Term compare(kernel::FloatOp op, const kernel::Type& type, kernel::Term lhs, kernel::Term rhs) {
    return kernel::Term::float_primitive(op, type, {std::move(lhs), std::move(rhs)});
}

// `p(result) -> p(a) || p(b)` for the classification `p`, at the boolean
// type: true wherever the result has it only where an operand does.
kernel::Term only_from(kernel::FloatOp op, const kernel::Type& result_type, const kernel::Term& result,
                       const std::vector<std::pair<kernel::Type, kernel::Term>>& operands) {
    kernel::Term inherited = bit(0);
    for (const auto& [type, operand] : operands | std::views::reverse) {
        inherited = select(classify(op, type, operand), bit(1), std::move(inherited));
    }
    return select(classify(op, result_type, result), std::move(inherited), bit(1));
}

kernel::FloatFormat format_of(const kernel::Type& type) {
    return std::get<kernel::FloatType>(type.node).format;
}

// The encoding of `sign * (2^exponent + 2^(exponent - offset))` in `format`,
// a normal value, or of `sign * 2^exponent` where `offset` is 0.
std::uint64_t encoding(kernel::FloatFormat format, bool negative, unsigned exponent, unsigned offset) {
    const bool single = format == kernel::FloatFormat::Binary32;
    const unsigned fraction_bits = single ? 23 : 52;
    const std::uint64_t bias = single ? 127 : 1023;
    std::uint64_t bits = (bias + exponent) << fraction_bits;
    if (offset != 0) {
        bits |= std::uint64_t{1} << (fraction_bits - offset);
    }
    if (negative) {
        bits |= std::uint64_t{1} << (single ? 31U : 63U);
    }
    return bits;
}

std::unexpected<Failure> malformed(const vir::Expr& operation) {
    return std::unexpected(Failure{
        "malformed floating operation '" + vir::describe(operation) + "'", operation.provenance.range.begin, {}});
}

} // namespace

bool is_floating(Definedness kind) {
    return kind == Definedness::FloatDivisor || kind == Definedness::FloatRange || kind == Definedness::FloatTruncation;
}

std::vector<Definedness> floating_definedness(const vir::Expr& expression) {
    const auto* floating = std::get_if<vir::Floating>(&expression.node);
    if (floating == nullptr) {
        return {};
    }
    switch (floating->op) {
        case Op::Div:
            return {Definedness::FloatDivisor, Definedness::FloatRange};
        case Op::Add:
        case Op::Sub:
        case Op::Mul:
        case Op::Neg:
            return {Definedness::FloatRange};
        case Op::Convert: {
            // Widening is exact; narrowing rounds and may overflow.
            const auto* to = std::get_if<vir::FloatType>(&expression.type.node);
            const auto* from = floating->operands.size() == 1
                                   ? std::get_if<vir::FloatType>(&floating->operands[0].type.node)
                                   : nullptr;
            if (to == nullptr || from == nullptr || to->width < from->width) {
                return {Definedness::FloatRange};
            }
            return {};
        }
        case Op::Truncate:
            return {Definedness::FloatTruncation};
        case Op::Literal:
        case Op::Equal:
        case Op::NotEqual:
        case Op::Less:
        case Op::LessEqual:
        case Op::Greater:
        case Op::GreaterEqual:
        case Op::FromInteger:
            return {};
    }
    return {};
}

std::expected<kernel::Proposition, Failure> floating_condition(const DefinednessSite& site, const TermLowerer& lower) {
    const vir::Expr& operation = *site.operation;
    const auto* floating = std::get_if<vir::Floating>(&operation.node);
    if (floating == nullptr || floating->operands.empty()) {
        return malformed(operation);
    }
    std::vector<std::pair<kernel::Type, kernel::Term>> operands;
    for (const vir::Expr& operand : floating->operands) {
        const std::optional<kernel::Type> type = core_type(operand.type);
        std::expected<kernel::Term, Failure> term = lower(operand);
        if (!term) {
            return std::unexpected(term.error());
        }
        if (!type.has_value() || !type->is_float()) {
            return malformed(operation);
        }
        operands.emplace_back(*type, std::move(*term));
    }
    const kernel::Type& operand_type = operands.front().first;

    switch (site.kind) {
        case Definedness::FloatDivisor: {
            if (operands.size() != 2) {
                return malformed(operation);
            }
            // `==` with +0 holds of +0 and -0 alike, and of nothing else.
            const kernel::Term zero = kernel::Term::float_literal(format_of(operand_type), 0);
            return kernel::predicate(compare(kernel::FloatOp::FEq, operand_type, operands[1].second, zero), false);
        }
        case Definedness::FloatRange: {
            const std::optional<kernel::Type> result_type = core_type(operation.type);
            std::expected<kernel::Term, Failure> result = lower(operation);
            if (!result) {
                return std::unexpected(result.error());
            }
            if (!result_type.has_value() || !result_type->is_float()) {
                return malformed(operation);
            }
            kernel::Term infinite = only_from(kernel::FloatOp::IsInf, *result_type, *result, operands);
            kernel::Term invalid = only_from(kernel::FloatOp::IsNan, *result_type, *result, operands);
            return kernel::predicate(select(std::move(infinite), std::move(invalid), bit(0)), true);
        }
        case Definedness::FloatTruncation: {
            const std::optional<kernel::Type> target = core_type(operation.type);
            if (!target.has_value() || !target->is_integer() || !operation.type.is_integer() ||
                operation.type.is_domain()) {
                return malformed(operation);
            }
            const vir::IntType& integer = operation.type.integer_type();
            const kernel::FloatFormat format = format_of(operand_type);
            const unsigned precision = format == kernel::FloatFormat::Binary32 ? 24 : 53;
            const kernel::Term& value = operands.front().second;
            // The truncation is at most the greatest value exactly where the
            // value is below one past it, a power of two each format holds.
            const unsigned top = integer.is_signed ? integer.width - 1U : integer.width;
            kernel::Term upper = compare(kernel::FloatOp::FLt, operand_type, value,
                                         kernel::Term::float_literal(format, encoding(format, false, top, 0)));
            // It is at least the least value exactly where the value is above
            // one less than it. Where one less is no value of the format, no
            // value of the format lies between the two, and the least value,
            // a power of two, is one: the value is at least it.
            kernel::Term lower_bound = bit(1);
            if (!integer.is_signed) {
                lower_bound = compare(kernel::FloatOp::FLt, operand_type,
                                      kernel::Term::float_literal(format, encoding(format, true, 0, 0)), value);
            } else if (integer.width <= precision) {
                lower_bound = compare(kernel::FloatOp::FLt, operand_type,
                                      kernel::Term::float_literal(format, encoding(format, true, top, top)), value);
            } else {
                lower_bound = compare(kernel::FloatOp::FLe, operand_type,
                                      kernel::Term::float_literal(format, encoding(format, true, top, 0)), value);
            }
            kernel::Term finite = classify(kernel::FloatOp::IsFinite, operand_type, value);
            return kernel::predicate(
                select(std::move(finite), select(std::move(upper), std::move(lower_bound), bit(0)), bit(0)), true);
        }
        default:
            return malformed(operation);
    }
}

std::vector<std::string> explain_floating(const DefinednessSite& site) {
    const vir::Expr& operation = *site.operation;
    const auto* floating = std::get_if<vir::Floating>(&operation.node);
    const std::string type = vir::spelled(operation.type);
    const std::string written = vir::describe(operation);
    switch (site.kind) {
        case Definedness::FloatDivisor: {
            const std::string divisor = floating != nullptr && floating->operands.size() == 2
                                            ? vir::describe(floating->operands[1])
                                            : std::string("the divisor");
            return {"floating division by zero: the divisor '" + divisor + "' of '" + written + "' ('" + type +
                        "') is not shown to be other than +0 and -0",
                    "C++ leaves '/' by a zero undefined, whatever IEC 559 defines for it, so every evaluation owes a "
                    "divisor that is not a zero (SPEC.md FLOAT-003, [expr.mul])"};
        }
        case Definedness::FloatRange:
            return {"floating overflow or invalid operation: '" + written + "' ('" + type +
                        "') is not shown to give an infinity only from an infinite operand and a NaN only from a NaN "
                        "operand",
                    "C++ leaves an operation whose result is not in the range of its type, or not mathematically "
                    "defined, undefined, whatever IEC 559 defines for it, so every evaluation owes that it neither "
                    "overflows nor is invalid (SPEC.md FLOAT-003, [expr.pre])"};
        case Definedness::FloatTruncation: {
            const vir::Expr* operand =
                floating != nullptr && floating->operands.size() == 1 ? &floating->operands[0] : nullptr;
            return {"unrepresentable floating conversion: '" +
                        (operand != nullptr ? vir::describe(*operand) : written) + "' of type '" +
                        (operand != nullptr ? vir::spelled(operand->type) : std::string("its type")) +
                        "' is not shown to be finite with a truncation that is a value of '" + type + "'",
                    "C++ leaves converting a floating value to an integer type that cannot hold its truncation "
                    "undefined, so every evaluation owes that it can (SPEC.md FLOAT-003, [conv.fpint])"};
        }
        default:
            return {"malformed floating operation '" + written + "'"};
    }
}

} // namespace cppl::obligations::detail
