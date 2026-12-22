#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// The definedness of the values a body computes (SPEC.md MEM-063). Before an
// operation whose behavior C++ defines only under a condition on its operands,
// the program requires that condition, over the operands' terms at the types
// Clang resolved after the promotions and the usual arithmetic conversions;
// the checker owes it there, and the kernel proves it or the function is not
// covered. Nothing here rests on the function's ordinary verification.
//
// The conditions are C++'s, in every language mode: a signed `+`, `-`, `*` and
// unary `-` whose exact result is a value of the type ([expr.pre]), a divisor
// other than zero and no quotient of the least signed value by -1
// ([expr.mul]), and an integral conversion to a signed type that holds the
// value ([conv.integral], owed in every mode as ARITH-008 owes it). Unsigned
// arithmetic is reduced modulo 2^w, which the wrapping primitives are
// exactly, and owes nothing. The ordinary verification states the same
// conditions over its own expressions in compiler/obligations/src/definedness.cpp
// (`definedness_condition`), keyed by that frontend's expressions, which this
// bridge does not link.
namespace cppl::clangbridge::detail {

using bridge::take;

namespace {

constexpr std::string_view kDefinedness = "MEM-063";
constexpr std::string_view kUnmodeled = "MEM-052";

bool is_signed(const kernel::IntType& type) {
    return type.signedness == kernel::Signedness::Signed;
}

// `op` of `type` on two terms is true, stated as a branch states its
// condition (MEM-050).
kernel::Proposition holds(kernel::PrimOp op, const kernel::IntType& type, kernel::Term left, kernel::Term right) {
    return kernel::Proposition::equality(kernel::Type{kernel::kBoolean},
                                         kernel::Term::primitive(op, type, {std::move(left), std::move(right)}),
                                         kernel::Term::literal(kernel::kBoolean, 1));
}

std::string spelled(CXType type) {
    return "'" + take(clang_getTypeSpelling(type)) + "'";
}

// The kind of an integer type the integral promotions leave as it is, and
// whose usual arithmetic conversion with `int` is itself: an increment or a
// decrement of it adds or subtracts 1 at its own type ([conv.prom],
// [expr.arith.conv]).
bool unpromoted(CXType type) {
    switch (clang_getCanonicalType(type).kind) {
        case CXType_Int:
        case CXType_UInt:
        case CXType_Long:
        case CXType_ULong:
        case CXType_LongLong:
        case CXType_ULongLong:
            return true;
        default:
            return false;
    }
}

std::optional<CXBinaryOperatorKind> computed_by(CXBinaryOperatorKind op) {
    switch (op) {
        case CXBinaryOperator_AddAssign:
            return CXBinaryOperator_Add;
        case CXBinaryOperator_SubAssign:
            return CXBinaryOperator_Sub;
        case CXBinaryOperator_MulAssign:
            return CXBinaryOperator_Mul;
        case CXBinaryOperator_DivAssign:
            return CXBinaryOperator_Div;
        case CXBinaryOperator_RemAssign:
            return CXBinaryOperator_Rem;
        default:
            return std::nullopt;
    }
}

} // namespace

void ResourceLowering::require(kernel::Proposition proposition, CXCursor at, const std::string& what) {
    const std::uint32_t node = emit(resource::Require{std::move(proposition)}, at);
    requirements_.emplace_back(node, what);
}

ResourceLowering::Lowered<ResourceLowering::Value> ResourceLowering::arithmetic(CXBinaryOperatorKind op, Value left,
                                                                                Value right, const std::string& what,
                                                                                CXCursor at) {
    const kernel::IntType type = left.type;
    if (!(right.type == type) || type == kernel::kBoolean || !kernel::is_machine(type)) {
        return std::unexpected(resource_refusal(at, std::string(kDefinedness),
                                                "the operands of " + what + " are not of one integer type"));
    }
    kernel::PrimOp primitive = kernel::PrimOp::AddWrap;
    std::optional<kernel::PrimOp> fits;
    switch (op) {
        case CXBinaryOperator_Add:
            fits = kernel::PrimOp::AddFits;
            break;
        case CXBinaryOperator_Sub:
            primitive = kernel::PrimOp::SubWrap;
            fits = kernel::PrimOp::SubFits;
            break;
        case CXBinaryOperator_Mul:
            primitive = kernel::PrimOp::MulWrap;
            fits = kernel::PrimOp::MulFits;
            break;
        case CXBinaryOperator_Div:
        case CXBinaryOperator_Rem:
            primitive = op == CXBinaryOperator_Div ? kernel::PrimOp::Quotient : kernel::PrimOp::Remainder;
            // [expr.mul]: no division by zero, and no quotient the type
            // cannot hold, for `/` and `%` alike.
            require(holds(kernel::PrimOp::NotEqual, type, right.term, kernel::Term::literal(type, 0)), at, what);
            if (is_signed(type)) {
                require(kernel::Proposition::implication(
                            holds(kernel::PrimOp::Equal, type, left.term,
                                  kernel::Term::literal(type, kernel::minimum_value(type))),
                            holds(kernel::PrimOp::NotEqual, type, right.term, kernel::Term::literal(type, -1))),
                        at, what);
            }
            break;
        default:
            return std::unexpected(
                resource_refusal(at, std::string(kUnmodeled), what + " is not modeled by the resource program yet"));
    }
    // [expr.pre]: a signed result is the exact one, which the type holds.
    if (fits && is_signed(type)) {
        require(holds(*fits, type, left.term, right.term), at, what);
    }
    return Value{kernel::Term::primitive(primitive, type, {std::move(left.term), std::move(right.term)}), type};
}

ResourceLowering::Lowered<ResourceLowering::Value> ResourceLowering::negation(Value operand, CXCursor at) {
    const kernel::IntType type = operand.type;
    kernel::Term zero = kernel::Term::literal(type, 0);
    if (is_signed(type)) {
        require(holds(kernel::PrimOp::SubFits, type, zero, operand.term), at,
                "unary '-' of " + spelled(clang_getCursorType(at)));
    }
    return Value{kernel::Term::primitive(kernel::PrimOp::SubWrap, type, {std::move(zero), std::move(operand.term)}),
                 type};
}

// `value`, of C++ type `from`, as a value of `to`: itself where the kernel
// types agree, `!= 0` for `bool`, and otherwise reduced into `to`, which is
// its value unchanged where `to` holds it, and owed to be so where `to` is
// signed and may not ([conv.integral], [conv.bool]).
ResourceLowering::Lowered<ResourceLowering::Value> ResourceLowering::convert_value(Value value, CXType from, CXType to,
                                                                                   CXCursor at) {
    const CXType target = clang_getCanonicalType(to);
    const auto scalar = resource_scalar(target);
    if (!scalar) {
        return std::unexpected(
            resource_refusal(at, std::string(kUnmodeled),
                             "a conversion to " + scalar.error() + " is not modeled by the resource program"));
    }
    // An enumeration without a fixed underlying type holds fewer values than
    // any integer type that holds its enumerators may: a conversion to one is
    // not stated (C++ [expr.static.cast], [dcl.enum]).
    if (target.kind == CXType_Enum && clang_equalCursors(clang_getTypeDeclaration(target),
                                                         clang_getTypeDeclaration(clang_getCanonicalType(from))) == 0) {
        return std::unexpected(resource_refusal(at, std::string(kDefinedness),
                                                "a conversion to the enumeration type " + spelled(to) +
                                                    " is not modeled by the resource program yet"));
    }
    const kernel::IntType wanted = *scalar;
    if (value.type == wanted) {
        return value;
    }
    if (wanted == kernel::kBoolean) {
        kernel::Term zero = kernel::Term::literal(value.type, 0);
        return Value{
            kernel::Term::primitive(kernel::PrimOp::NotEqual, value.type, {std::move(value.term), std::move(zero)}),
            kernel::kBoolean};
    }
    const kernel::IntType source = value.type;
    if (is_signed(wanted) && kernel::is_machine(source) && kernel::is_machine(wanted)) {
        const std::string what = "the conversion of " + spelled(from) + " to " + spelled(to);
        // Each bound is a value of the source type: one is owed only where
        // the source reaches past it, which puts it within the source's range.
        if (kernel::minimum_value(source) < kernel::minimum_value(wanted)) {
            require(holds(kernel::PrimOp::LessEqual, source,
                          kernel::Term::literal(source, kernel::minimum_value(wanted)), value.term),
                    at, what);
        }
        if (kernel::maximum_value(source) > kernel::maximum_value(wanted)) {
            require(holds(kernel::PrimOp::LessEqual, source, value.term,
                          kernel::Term::literal(source, kernel::maximum_value(wanted))),
                    at, what);
        }
    }
    return Value{kernel::Term::primitive(kernel::PrimOp::Convert, wanted, {std::move(value.term)}), wanted};
}

// `E1 op= E2` is `E1 = E1 op E2` with `E1` evaluated once ([expr.ass]):
// the right operand first (C++17 [expr.ass]; before C++17 nothing in it
// writes, so the order of the reads is immaterial), then the object read,
// converted to the computation type Clang converted the right operand to,
// the operation there, and its result converted back and stored. `++` and
// `--` are `+= 1` and `-= 1` ([expr.pre.incr], [expr.post.incr]), admitted
// where no promotion changes the operand. The value stored names the
// contents it gives the object (MEM-062).
ResourceLowering::Done ResourceLowering::lower_update(CXCursor top, const std::vector<CXCursor>& operands) {
    const CXType target_type = clang_getCursorType(operands.front());
    const CXTypeKind target_kind = clang_getCanonicalType(target_type).kind;
    if (clang_getCursorKind(top) == CXCursor_CompoundAssignOperator) {
        const CXBinaryOperatorKind compound = clang_getCursorBinaryOperatorKind(top);
        const std::string spelling = take(clang_getBinaryOperatorKindSpelling(compound));
        const std::optional<CXBinaryOperatorKind> op = computed_by(compound);
        if (!op) {
            return std::unexpected(resource_refusal(top, std::string(kUnmodeled),
                                                    "the compound assignment '" + spelling +
                                                        "' is not modeled by the resource program yet"));
        }
        if (target_kind == CXType_Bool || target_kind == CXType_Enum) {
            return std::unexpected(resource_refusal(top, std::string(kDefinedness),
                                                    "a compound assignment to " + spelled(target_type) +
                                                        " is not modeled by the resource program yet"));
        }
        const CXType computed = clang_getCursorType(operands[1]);
        auto right = value_of(operands[1], 0);
        if (!right) {
            return std::unexpected(right.error());
        }
        auto place = place_of(operands[0], 0);
        if (!place) {
            return std::unexpected(place.error());
        }
        auto old = read_place(*place, top);
        if (!old) {
            return std::unexpected(old.error());
        }
        auto left = convert_value(std::move(*old), target_type, computed, top);
        if (!left) {
            return std::unexpected(left.error());
        }
        auto result =
            arithmetic(*op, std::move(*left), std::move(*right), "'" + spelling + "' of " + spelled(computed), top);
        if (!result) {
            return std::unexpected(result.error());
        }
        auto stored = convert_value(std::move(*result), computed, target_type, top);
        if (!stored) {
            return std::unexpected(stored.error());
        }
        return write_place(*place, top, std::move(*stored));
    }
    const CXUnaryOperatorKind unary = clang_getCursorUnaryOperatorKind(top);
    const std::string spelling = take(clang_getUnaryOperatorKindSpelling(unary));
    if (!unpromoted(target_type)) {
        return std::unexpected(resource_refusal(top, std::string(kDefinedness),
                                                "'" + spelling + "' of " + spelled(target_type) +
                                                    ", which C++ promotes before it adds, is not modeled by the "
                                                    "resource program yet"));
    }
    auto place = place_of(operands.front(), 0);
    if (!place) {
        return std::unexpected(place.error());
    }
    auto old = read_place(*place, top);
    if (!old) {
        return std::unexpected(old.error());
    }
    const bool decrements = unary == CXUnaryOperator_PreDec || unary == CXUnaryOperator_PostDec;
    Value one{kernel::Term::literal(old->type, 1), old->type};
    auto result = arithmetic(decrements ? CXBinaryOperator_Sub : CXBinaryOperator_Add, std::move(*old), std::move(one),
                             "'" + spelling + "' of " + spelled(target_type), top);
    if (!result) {
        return std::unexpected(result.error());
    }
    return write_place(*place, top, std::move(*result));
}

} // namespace cppl::clangbridge::detail
