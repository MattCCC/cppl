// Lowering a floating operation into the core's float primitives (RFC 0030,
// SPEC.md FLOAT-001).
//
// Each C++ operation is the primitive that denotes it on the format's values:
// `+`, `-`, `*` and `/` round to nearest, ties to even; `==`, `<` and `<=` are
// C++'s comparisons, NaN unordered with everything, and `!=`, `>` and `>=`
// are those negated or with their operands swapped, which is what C++ defines
// them as on IEC 559 values; a conversion from an integer rounds it into the
// format, one between formats rounds the value, and one to an integer
// truncates it. What C++ leaves undefined of each is owed apart where it is
// evaluated (definedness.cpp), never by stating a term.

#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"
#include "generate_detail.hpp"
#include "library.hpp"

#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail::generation {

namespace {

// A magnitude of a floating value, `std::abs(x)` or `std::fabs(x)`.
const vir::Call* magnitude_of(const vir::Expr& expr) {
    const auto* call = std::get_if<vir::Call>(&expr.node);
    return call != nullptr && call->library.has_value() &&
                   call->library->operation == source::LibraryOperation::Magnitude && call->arguments.size() == 1 &&
                   std::holds_alternative<vir::FloatType>(expr.type.node)
               ? call
               : nullptr;
}

struct FloatingFallback {
    const source::LibraryCall& library;
    const vir::Expr& subject;
    const vir::Expr& other;
};

std::optional<FloatingFallback> fallback_of(const vir::Expr& expr) {
    const auto* call = std::get_if<vir::Call>(&expr.node);
    if (!call || !call->library || call->library->operation != source::LibraryOperation::ValueOr ||
        call->arguments.size() != 2 || !std::holds_alternative<vir::FloatType>(expr.type.node))
        return std::nullopt;
    return FloatingFallback{*call->library, call->arguments.front(), call->arguments.back()};
}

// Each choice expands the continuation two or three times. Bound all
// choices together, including a fallback that itself computes a magnitude.
std::size_t choices_in(const vir::Expr& expr) {
    if (const auto fallback = fallback_of(expr))
        return 1 + choices_in(fallback->other);
    if (const vir::Call* magnitude = magnitude_of(expr)) {
        return 1 + choices_in(magnitude->arguments.front());
    }
    std::size_t found = 0;
    if (const auto* floating = std::get_if<vir::Floating>(&expr.node)) {
        for (const vir::Expr& operand : floating->operands) {
            found += choices_in(operand);
        }
    }
    return found;
}

constexpr std::size_t kMaxChoices = 3;

} // namespace

// A specification's classification of a floating value is the core's own. A
// magnitude is a selection between floating values, which the core has none of:
// it is stated by the comparison that reads it, below, and nowhere else.
std::optional<std::expected<kernel::Term, Failure>> TermLowering::lower_classification(const vir::Expr& expr,
                                                                                       const vir::Call& call) {
    using Library = source::LibraryOperation;
    const source::SourceLocation& location = expr.provenance.range.begin;
    if (magnitude_of(expr) != nullptr) {
        return fail("'" + call.callee_name +
                        "' of a floating value is modeled in a specification only where a comparison reads it",
                    location);
    }
    const Library operation = call.library.has_value() ? call.library->operation : Library::Construct;
    if (operation != Library::IsNan && operation != Library::IsInf && operation != Library::IsFinite) {
        return std::nullopt;
    }
    const std::optional<kernel::Type> type =
        call.arguments.size() == 1 ? lower_type(call.arguments.front().type) : std::nullopt;
    if (!type.has_value() || !type->is_float() || !expr.type.is_boolean()) {
        return fail("malformed classification of a floating value", location);
    }
    if (choices_in(call.arguments.front()) > kMaxChoices)
        return fail("a floating classification exceeds the conditional expansion limit", location);
    const kernel::FloatOp classified = operation == Library::IsNan   ? kernel::FloatOp::IsNan
                                       : operation == Library::IsInf ? kernel::FloatOp::IsInf
                                                                     : kernel::FloatOp::IsFinite;
    return with_floating(call.arguments.front(), [&](const kernel::Term& value) {
        return kernel::Term::float_primitive(classified, *type, {value});
    });
}

// What `next` states of the floating value `expr`, on each side a magnitude in it
// may take: of `-x` where `x < 0`, of +0 where `x` is a zero, and of `x` itself
// otherwise, a NaN included (TRUST.md TCB-LIB-015).
std::expected<kernel::Term, Failure> TermLowering::with_floating(const vir::Expr& expr, const FloatReader& next) {
    if (const auto fallback = fallback_of(expr)) {
        const auto& [library, subject, other] = *fallback;
        const auto domain = lower_type(subject.type);
        const auto result = lower_type(expr.type);
        if (!domain || !result || result != lower_type(other.type))
            return fail("a floating fallback has inconsistent operand types", expr.provenance.range.begin);
        const auto object = lower(subject);
        if (!object)
            return object;
        const auto guard = detail::fallback_guard(library, *domain, *result, *object);
        if (!guard)
            return fail("a floating fallback has no matching payload", expr.provenance.range.begin);
        auto held = next(kernel::Term::project(*domain, library.projection, *object));
        if (!held)
            return held;
        // The fallback argument is evaluated even in the engaged state.
        // Its definedness sites remain in the original call's argument list.
        auto given = with_floating(other, next);
        if (!given)
            return given;
        return kernel::Term::primitive(kernel::PrimOp::Select, kernel::kBoolean,
                                       {*guard, std::move(*held), std::move(*given)});
    }
    if (const vir::Call* magnitude = magnitude_of(expr)) {
        return with_floating(
            magnitude->arguments.front(), [&](const kernel::Term& value) -> std::expected<kernel::Term, Failure> {
                const std::optional<kernel::Type> type = lower_type(expr.type);
                if (!type.has_value() || !type->is_float()) {
                    return fail("malformed magnitude of a floating value", expr.provenance.range.begin);
                }
                const kernel::Term zero =
                    kernel::Term::float_literal(std::get<kernel::FloatType>(type->node).format, 0);
                std::expected<kernel::Term, Failure> below =
                    next(kernel::Term::float_primitive(kernel::FloatOp::FNeg, *type, {value}));
                std::expected<kernel::Term, Failure> none = below ? next(zero) : below;
                std::expected<kernel::Term, Failure> above = none ? next(value) : none;
                if (!above) {
                    return above;
                }
                const auto select = [](kernel::Term condition, kernel::Term then, kernel::Term other) {
                    return kernel::Term::primitive(kernel::PrimOp::Select, kernel::kBoolean,
                                                   {std::move(condition), std::move(then), std::move(other)});
                };
                return select(kernel::Term::float_primitive(kernel::FloatOp::FLt, *type, {value, zero}),
                              std::move(*below),
                              select(kernel::Term::float_primitive(kernel::FloatOp::FEq, *type, {value, zero}),
                                     std::move(*none), std::move(*above)));
            });
    }
    const auto* floating = std::get_if<vir::Floating>(&expr.node);
    if (floating == nullptr || choices_in(expr) == 0) {
        std::expected<kernel::Term, Failure> value = lower(expr);
        return value ? next(*value) : value;
    }
    return with_operands(expr, *floating, {}, next);
}

// The same of the operation `expr` whose first operands are `operands`.
std::expected<kernel::Term, Failure> TermLowering::with_operands(const vir::Expr& expr, const vir::Floating& floating,
                                                                 const std::vector<kernel::Term>& operands,
                                                                 const FloatReader& next) {
    if (operands.size() == floating.operands.size()) {
        std::expected<kernel::Term, Failure> value = operation(expr, floating, operands);
        return value ? next(*value) : value;
    }
    return with_floating(floating.operands[operands.size()],
                         [&](const kernel::Term& operand) -> std::expected<kernel::Term, Failure> {
                             std::vector<kernel::Term> read = operands;
                             read.push_back(operand);
                             return with_operands(expr, floating, read, next);
                         });
}

std::expected<kernel::Term, Failure> TermLowering::lower_floating(const vir::Expr& expr,
                                                                  const vir::Floating& floating) {
    using Op = vir::Floating::Op;
    const source::SourceLocation& location = expr.provenance.range.begin;
    if (payloads_ && expr.type.is_boolean()) {
        const std::size_t choices = choices_in(expr);
        if (choices > kMaxChoices) {
            return fail("a comparison in a specification reads more than " + std::to_string(kMaxChoices) +
                            " magnitudes of floating values or floating fallbacks",
                        location);
        }
        if (choices > 0) {
            return with_operands(expr, floating, {}, [](const kernel::Term& compared) { return compared; });
        }
    }
    std::vector<kernel::Term> operands;
    if (floating.op != Op::Literal) {
        for (const vir::Expr& operand : floating.operands) {
            std::expected<kernel::Term, Failure> lowered = lower(operand);
            if (!lowered) {
                return lowered;
            }
            operands.push_back(std::move(*lowered));
        }
    }
    return operation(expr, floating, std::move(operands));
}

// The term of the operation `floating`, which `expr` is, on `operands`.
std::expected<kernel::Term, Failure> TermLowering::operation(const vir::Expr& expr, const vir::Floating& floating,
                                                             std::vector<kernel::Term> operands) {
    using Op = vir::Floating::Op;
    const source::SourceLocation& location = expr.provenance.range.begin;
    const std::optional<kernel::Type> type = lower_type(expr.type);
    if (!type.has_value()) {
        return fail("a floating operation of type '" + vir::describe(expr.type) + "' has no core representation",
                    location);
    }
    if (floating.op == Op::Literal) {
        if (!type->is_float() || !floating.operands.empty()) {
            return fail("malformed floating literal", location);
        }
        return kernel::Term::float_literal(std::get<kernel::FloatType>(type->node).format, floating.bits);
    }
    std::vector<kernel::Type> operand_types;
    for (const vir::Expr& operand : floating.operands) {
        const std::optional<kernel::Type> operand_type = lower_type(operand.type);
        if (!operand_type.has_value()) {
            return fail("an operand of type '" + vir::describe(operand.type) + "' has no core representation",
                        location);
        }
        operand_types.push_back(*operand_type);
    }
    const auto binary = [&](kernel::FloatOp op, bool swapped) -> std::expected<kernel::Term, Failure> {
        if (operands.size() != 2 || !operand_types[0].is_float() || !(operand_types[0] == operand_types[1])) {
            return fail("a floating operation requires two operands of one floating type", location);
        }
        if (swapped) {
            std::swap(operands[0], operands[1]);
        }
        return kernel::Term::float_primitive(op, operand_types[0], std::move(operands));
    };
    const auto comparison = [&](kernel::FloatOp op, bool swapped) -> std::expected<kernel::Term, Failure> {
        if (!expr.type.is_boolean()) {
            return fail("a floating comparison has the type 'bool'", location);
        }
        return binary(op, swapped);
    };
    const auto arithmetic = [&](kernel::FloatOp op) -> std::expected<kernel::Term, Failure> {
        if (!type->is_float() || operand_types.empty() || !(operand_types[0] == *type)) {
            return fail("floating arithmetic requires operands of its own type", location);
        }
        return binary(op, false);
    };
    switch (floating.op) {
        case Op::Literal:
            break;
        case Op::Add:
            return arithmetic(kernel::FloatOp::FAdd);
        case Op::Sub:
            return arithmetic(kernel::FloatOp::FSub);
        case Op::Mul:
            return arithmetic(kernel::FloatOp::FMul);
        case Op::Div:
            return arithmetic(kernel::FloatOp::FDiv);
        case Op::Neg:
            if (operands.size() != 1 || !type->is_float() || !(operand_types[0] == *type)) {
                return fail("floating negation requires an operand of its own type", location);
            }
            return kernel::Term::float_primitive(kernel::FloatOp::FNeg, *type, std::move(operands));
        case Op::Equal:
            return comparison(kernel::FloatOp::FEq, false);
        case Op::NotEqual: {
            std::expected<kernel::Term, Failure> equal = comparison(kernel::FloatOp::FEq, false);
            if (!equal) {
                return equal;
            }
            return kernel::Term::primitive(kernel::PrimOp::Not, kernel::kBoolean, {std::move(*equal)});
        }
        case Op::Less:
            return comparison(kernel::FloatOp::FLt, false);
        case Op::LessEqual:
            return comparison(kernel::FloatOp::FLe, false);
        case Op::Greater:
            return comparison(kernel::FloatOp::FLt, true);
        case Op::GreaterEqual:
            return comparison(kernel::FloatOp::FLe, true);
        case Op::FromInteger:
            if (operands.size() != 1 || !type->is_float() || !operand_types[0].is_integer() ||
                !kernel::is_machine(operand_types[0].integer_type())) {
                return fail("a conversion to a floating type requires a machine integer operand", location);
            }
            return kernel::Term::float_primitive(kernel::FloatOp::FOfInt, *type, std::move(operands));
        case Op::Truncate:
            if (operands.size() != 1 || !operand_types[0].is_float() || !type->is_integer() ||
                !kernel::is_machine(type->integer_type()) || expr.type.is_boolean()) {
                return fail("a conversion from a floating type requires a machine integer result", location);
            }
            return kernel::Term::float_primitive(kernel::FloatOp::FTrunc, *type, std::move(operands));
        case Op::Convert:
            if (operands.size() != 1 || !operand_types[0].is_float() || !type->is_float() ||
                operand_types[0] == *type) {
                return fail("a conversion between floating types requires two formats", location);
            }
            return kernel::Term::float_primitive(kernel::FloatOp::FConvert, *type, std::move(operands));
    }
    return fail("malformed floating operation", location);
}

} // namespace cppl::obligations::detail::generation
