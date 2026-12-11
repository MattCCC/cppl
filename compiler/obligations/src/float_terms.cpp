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
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"
#include "generate_detail.hpp"

#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::obligations::detail::generation {

std::expected<kernel::Term, Failure> TermLowering::lower_floating(const vir::Expr& expr,
                                                                  const vir::Floating& floating) {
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
    std::vector<kernel::Term> operands;
    std::vector<kernel::Type> operand_types;
    for (const vir::Expr& operand : floating.operands) {
        const std::optional<kernel::Type> operand_type = lower_type(operand.type);
        if (!operand_type.has_value()) {
            return fail("an operand of type '" + vir::describe(operand.type) + "' has no core representation",
                        location);
        }
        std::expected<kernel::Term, Failure> lowered = lower(operand);
        if (!lowered) {
            return lowered;
        }
        operands.push_back(std::move(*lowered));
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
