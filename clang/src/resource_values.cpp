#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "places.hpp"
#include "refused_constructs.hpp"
#include "resource_lowering.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// Expressions of the resource program: the reads and writes of the objects
// they designate and the values they compute (SPEC.md 32.10, MEM-049, MEM-051).
//
// A value is a term over the values reads gave, built with the primitives the
// formal core gives C++'s operators (SPEC.md 29): wrapping arithmetic, the
// total quotient and remainder, the comparisons, `convert` for an integral
// conversion and `!= 0` for a conversion to `bool`. Whether an operation is
// defined -- no overflow, no division by zero, a converted value in range --
// is required by the program before it (resource_definedness.cpp, MEM-063);
// a defined operation's value is the term's. An operator outside these is
// refused.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

// Deeper nesting than this is refused rather than followed.
constexpr unsigned kMaxNesting = 256;

constexpr std::string_view kCorrespondence = "MEM-047";
constexpr std::string_view kValues = "MEM-049";
constexpr std::string_view kSequencing = "MEM-051";
constexpr std::string_view kUnmodeled = "MEM-052";
constexpr std::string_view kPointers = "MEM-055";
constexpr std::string_view kArrays = "MEM-057";

std::vector<CXCursor> operands_of(CXCursor expression) {
    std::vector<CXCursor> found;
    for (const CXCursor child : children_of(expression)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            found.push_back(child);
        }
    }
    return found;
}

// `value` as a value of `to`: itself, `value != 0` for `bool`, or reduced
// into `to` (C++ [conv.integral], [conv.bool]).
ResourceLowering::Value converted(ResourceLowering::Value value, const kernel::IntType& to) {
    if (value.type == to) {
        return value;
    }
    if (to == kernel::kBoolean) {
        kernel::Term zero = kernel::Term::literal(value.type, 0);
        return {kernel::Term::primitive(kernel::PrimOp::NotEqual, value.type, {std::move(value.term), std::move(zero)}),
                kernel::kBoolean};
    }
    return {kernel::Term::primitive(kernel::PrimOp::Convert, to, {std::move(value.term)}), to};
}

ResourceRefusal modifies_inside(CXCursor at, std::string_view what) {
    return resource_refusal(at, std::string(kSequencing),
                            std::string(what) +
                                " inside an expression is not modeled by the resource program: a full-expression "
                                "may modify one object, at its top");
}

// The value of a construct libclang does not expose: `T()` of a scalar type is
// its zero, as `T{}` is (C++ [dcl.init]), and no other is modeled. What such a
// construct holds is not its value (SPEC.md EXPR-031).
ResourceLowering::Lowered<ResourceLowering::Value> unexposed_value(CXCursor expression) {
    const auto scalar = resource_scalar(clang_getCursorType(expression));
    if (scalar && bridge::value_initialization(expression)) {
        return ResourceLowering::Value{kernel::Term::literal(*scalar, 0), *scalar};
    }
    return std::unexpected(
        resource_refusal(expression, std::string(kUnmodeled),
                         unexposed_construct(expression) + " is not modeled by the resource program"));
}

} // namespace

// An expression evaluated as a statement or a loop's step: one modification
// at its top, or none, after the reads its operands make (MEM-049, MEM-051).
ResourceLowering::Done ResourceLowering::lower_effect(CXCursor expression) {
    CXCursor top = expression;
    while (clang_getCursorKind(top) == CXCursor_ParenExpr && operands_of(top).size() == 1) {
        top = operands_of(top).front();
    }
    const CXCursorKind kind = clang_getCursorKind(top);
    const std::vector<CXCursor> operands = operands_of(top);
    const bool assigns =
        kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(top) == CXBinaryOperator_Assign;
    if ((assigns || kind == CXCursor_CompoundAssignOperator) && operands.size() == 2) {
        // A pointer is assigned a pointer; any other modification of one is
        // arithmetic, refused where its place is resolved (MEM-055).
        if (assigns && clang_getCanonicalType(clang_getCursorType(operands[0])).kind == CXType_Pointer) {
            return assign_pointer(operands[0], operands[1], top);
        }
        // `p += i` and `p -= i` offset a local pointer (MEM-057).
        if (!assigns && clang_getCanonicalType(clang_getCursorType(operands[0])).kind == CXType_Pointer &&
            (clang_getCursorBinaryOperatorKind(top) == CXBinaryOperator_AddAssign ||
             clang_getCursorBinaryOperatorKind(top) == CXBinaryOperator_SubAssign)) {
            return step_pointer(top, operands[0], operands[1],
                                clang_getCursorBinaryOperatorKind(top) == CXBinaryOperator_SubAssign);
        }
        // Any other compound assignment computes and stores its value, its
        // definedness owed first (MEM-063).
        if (!assigns) {
            return lower_update(top, operands);
        }
        // The right operand is sequenced before the left one and the
        // assignment (C++17 [expr.ass]); before C++17 nothing in the right
        // operand writes, so the order of its reads is immaterial.
        // A call stands only as the whole right operand of `=` (MEM-058).
        auto value = assigns ? top_value(operands[1]) : value_of(operands[1], 0);
        if (!value) {
            return std::unexpected(value.error());
        }
        auto target = place_of(operands[0], 0);
        if (!target) {
            return std::unexpected(target.error());
        }
        if (!assigns) {
            if (auto old = read_place(*target, top); !old) {
                return std::unexpected(old.error());
            }
        }
        // What `=` stores is its right operand's value (MEM-062).
        std::optional<Value> stored;
        if (assigns) {
            stored = std::move(*value);
        }
        return write_place(*target, top, stored);
    }
    if (kind == CXCursor_UnaryOperator && operands.size() == 1) {
        const CXUnaryOperatorKind op = clang_getCursorUnaryOperatorKind(top);
        if (op == CXUnaryOperator_PreInc || op == CXUnaryOperator_PreDec || op == CXUnaryOperator_PostInc ||
            op == CXUnaryOperator_PostDec) {
            if (clang_getCanonicalType(clang_getCursorType(operands[0])).kind == CXType_Pointer) {
                return step_pointer(top, operands[0], std::nullopt,
                                    op == CXUnaryOperator_PreDec || op == CXUnaryOperator_PostDec);
            }
            // Its value is computed and stored, its definedness owed first
            // (MEM-063).
            return lower_update(top, operands);
        }
    }
    // A call as an expression statement, its value discarded (MEM-058), or
    // the trivial assignment of a class object (MEM-066).
    if (kind == CXCursor_CallExpr) {
        auto assigned = assign_object(top);
        if (!assigned) {
            return std::unexpected(std::move(assigned.error()));
        }
        if (*assigned) {
            return {};
        }
        if (auto called = lower_call(top); !called) {
            return std::unexpected(called.error());
        }
        return {};
    }
    // A discarded value: its reads are made, which asks no less than C++ does
    // (C++ [expr.context]).
    if (auto value = value_of(top, 0); !value) {
        return std::unexpected(value.error());
    }
    return {};
}

ResourceLowering::Lowered<ResourceLowering::Value> ResourceLowering::value_of(CXCursor expression, unsigned depth) {
    if (depth > kMaxNesting) {
        return std::unexpected(resource_refusal(expression, std::string(kUnmodeled),
                                                "an expression nested more deeply than the lowering follows"));
    }
    const CXCursorKind kind = clang_getCursorKind(expression);
    const std::vector<CXCursor> operands = operands_of(expression);
    switch (kind) {
        case CXCursor_ParenExpr:
            if (operands.size() == 1) {
                return value_of(operands.front(), depth + 1);
            }
            break;
        case CXCursor_IntegerLiteral:
        case CXCursor_CharacterLiteral:
        case CXCursor_CXXBoolLiteralExpr:
            return literal_value(expression);
        case CXCursor_DeclRefExpr: {
            if (clang_getCursorKind(clang_getCursorReferenced(expression)) == CXCursor_EnumConstantDecl) {
                if (auto reserved = resource_reserved_name(clang_getCursorReferenced(expression))) { // MEM-052
                    return std::unexpected(resource_refusal(expression, std::string(kUnmodeled),
                                                            "an enumerator reserved to the implementation is not "
                                                            "modeled by the resource program: " +
                                                                *reserved));
                }
                return literal_value(expression);
            }
            auto place = place_of(expression, depth + 1);
            if (!place) {
                return std::unexpected(place.error());
            }
            return read_place(*place, expression);
        }
        // An implicit conversion libclang does not name: a read of the object its
        // operand designates, or a conversion of its value, and either is the
        // operand's value as a value of the conversion's type. Only between
        // scalars the resource program models; any other implicit operation is
        // refused where it stands.
        case CXCursor_UnexposedExpr:
            if (!bridge::implicit_operand(expression).has_value()) {
                return unexposed_value(expression);
            }
            [[fallthrough]];
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CXXFunctionalCastExpr: {
            const auto to = resource_scalar(clang_getCursorType(expression));
            if (operands.size() != 1 || !to) {
                return std::unexpected(resource_refusal(
                    expression, std::string(kUnmodeled),
                    (kind == CXCursor_UnexposedExpr ? "an implicit operation" : "a cast") + std::string(" to ") +
                        (to ? "'" + take(clang_getTypeSpelling(clang_getCursorType(expression))) + "'" : to.error()) +
                        " that is not a conversion between scalars is not modeled by the resource program"));
            }
            if (auto from = resource_scalar(clang_getCursorType(operands.front())); !from) {
                return std::unexpected(
                    resource_refusal(expression, std::string(kUnmodeled),
                                     "a conversion from " + from.error() + " is not modeled by the resource program"));
            }
            auto value = value_of(operands.front(), depth + 1);
            if (!value) {
                return value;
            }
            // Its definedness owed first (MEM-063).
            return convert_value(std::move(*value), clang_getCursorType(operands.front()),
                                 clang_getCursorType(expression), expression);
        }
        case CXCursor_BinaryOperator:
            return binary_value(expression, depth);
        case CXCursor_CallExpr:
            return std::unexpected(resource_call_inside(expression));
        case CXCursor_CompoundAssignOperator:
            return std::unexpected(modifies_inside(expression, "a compound assignment"));
        case CXCursor_UnaryOperator:
            if (clang_getCursorUnaryOperatorKind(expression) == CXUnaryOperator_Deref) {
                auto place = place_of(expression, depth + 1);
                if (!place) {
                    return std::unexpected(place.error());
                }
                return read_place(*place, expression);
            }
            return unary_value(expression, depth);
        case CXCursor_ArraySubscriptExpr:
        case CXCursor_MemberRefExpr: { // MEM-057, MEM-066
            auto place = place_of(expression, depth + 1);
            if (!place) {
                return std::unexpected(place.error());
            }
            return read_place(*place, expression);
        }
        default:
            break;
    }
    return std::unexpected(resource_unmodeled(expression, "expression"));
}

ResourceLowering::Lowered<ResourceLowering::Value> ResourceLowering::binary_value(CXCursor expression, unsigned depth) {
    const std::vector<CXCursor> operands = operands_of(expression);
    if (operands.size() != 2) {
        return std::unexpected(resource_refusal(expression, std::string(kCorrespondence),
                                                "the operands of this operator could not be resolved"));
    }
    const CXBinaryOperatorKind op = clang_getCursorBinaryOperatorKind(expression);
    for (const CXCursor operand : operands) {
        if (clang_getCanonicalType(clang_getCursorType(operand)).kind == CXType_Pointer) {
            // The difference of two pointers is pointer arithmetic (MEM-057);
            // a comparison is a use of a pointer's value (MEM-055).
            const std::string_view rule = op == CXBinaryOperator_Sub ? kArrays : kPointers;
            return std::unexpected(resource_refusal(expression, std::string(rule),
                                                    "the operator '" + take(clang_getBinaryOperatorKindSpelling(op)) +
                                                        "' on a pointer is not modeled by the resource program yet"));
        }
    }
    kernel::PrimOp primitive = kernel::PrimOp::AddWrap;
    bool compares = false;
    switch (op) {
        case CXBinaryOperator_Add:
            primitive = kernel::PrimOp::AddWrap;
            break;
        case CXBinaryOperator_Sub:
            primitive = kernel::PrimOp::SubWrap;
            break;
        case CXBinaryOperator_Mul:
            primitive = kernel::PrimOp::MulWrap;
            break;
        case CXBinaryOperator_Div:
            primitive = kernel::PrimOp::Quotient;
            break;
        case CXBinaryOperator_Rem:
            primitive = kernel::PrimOp::Remainder;
            break;
        case CXBinaryOperator_LT:
            primitive = kernel::PrimOp::Less;
            compares = true;
            break;
        case CXBinaryOperator_GT:
            primitive = kernel::PrimOp::Greater;
            compares = true;
            break;
        case CXBinaryOperator_LE:
            primitive = kernel::PrimOp::LessEqual;
            compares = true;
            break;
        case CXBinaryOperator_GE:
            primitive = kernel::PrimOp::GreaterEqual;
            compares = true;
            break;
        case CXBinaryOperator_EQ:
            primitive = kernel::PrimOp::Equal;
            compares = true;
            break;
        case CXBinaryOperator_NE:
            primitive = kernel::PrimOp::NotEqual;
            compares = true;
            break;
        case CXBinaryOperator_Assign:
        case CXBinaryOperator_MulAssign:
        case CXBinaryOperator_DivAssign:
        case CXBinaryOperator_RemAssign:
        case CXBinaryOperator_AddAssign:
        case CXBinaryOperator_SubAssign:
        case CXBinaryOperator_ShlAssign:
        case CXBinaryOperator_ShrAssign:
        case CXBinaryOperator_AndAssign:
        case CXBinaryOperator_XorAssign:
        case CXBinaryOperator_OrAssign:
            return std::unexpected(modifies_inside(expression, "an assignment"));
        case CXBinaryOperator_LAnd:
        case CXBinaryOperator_LOr:
            return std::unexpected(resource_refusal(expression, std::string(kUnmodeled),
                                                    "'&&' and '||' are modeled by the resource program only as a "
                                                    "condition, not yet as a value"));
        default:
            return std::unexpected(resource_refusal(expression, std::string(kUnmodeled),
                                                    "the operator '" + take(clang_getBinaryOperatorKindSpelling(op)) +
                                                        "' is not modeled by the resource program yet"));
    }
    auto left = value_of(operands[0], depth + 1);
    if (!left) {
        return left;
    }
    auto right = value_of(operands[1], depth + 1);
    if (!right) {
        return right;
    }
    const auto type = resource_scalar(clang_getCursorType(expression));
    // Clang has converted both operands to one type, the result's for
    // arithmetic (C++ [expr.arith.conv]); a comparison's result is `bool`.
    if (!type || !(left->type == right->type) || (!compares && !(left->type == *type)) ||
        (compares && !(*type == kernel::kBoolean))) {
        return std::unexpected(resource_refusal(expression, std::string(kValues),
                                                "the operands of '" + take(clang_getBinaryOperatorKindSpelling(op)) +
                                                    "' are not of one modeled type"));
    }
    const kernel::IntType operand_type = left->type;
    // Arithmetic owes its definedness first (MEM-063).
    if (!compares) {
        return arithmetic(op, std::move(*left), std::move(*right),
                          "'" + take(clang_getBinaryOperatorKindSpelling(op)) + "' of '" +
                              take(clang_getTypeSpelling(clang_getCursorType(expression))) + "'",
                          expression);
    }
    return Value{kernel::Term::primitive(primitive, operand_type, {std::move(left->term), std::move(right->term)}),
                 compares ? kernel::kBoolean : operand_type};
}

ResourceLowering::Lowered<ResourceLowering::Value> ResourceLowering::unary_value(CXCursor expression, unsigned depth) {
    const std::vector<CXCursor> operands = operands_of(expression);
    if (operands.size() != 1) {
        return std::unexpected(resource_refusal(expression, std::string(kCorrespondence),
                                                "the operand of this operator could not be resolved"));
    }
    const CXUnaryOperatorKind op = clang_getCursorUnaryOperatorKind(expression);
    switch (op) {
        case CXUnaryOperator_PreInc:
        case CXUnaryOperator_PreDec:
        case CXUnaryOperator_PostInc:
        case CXUnaryOperator_PostDec:
            return std::unexpected(modifies_inside(expression, "an increment or a decrement"));
        case CXUnaryOperator_Plus:
        case CXUnaryOperator_Minus:
        case CXUnaryOperator_LNot:
            break;
        default:
            return std::unexpected(resource_refusal(expression, std::string(kUnmodeled),
                                                    "the operator '" + take(clang_getUnaryOperatorKindSpelling(op)) +
                                                        "' is not modeled by the resource program yet"));
    }
    auto operand = value_of(operands.front(), depth + 1);
    if (!operand) {
        return operand;
    }
    const auto type = resource_scalar(clang_getCursorType(expression));
    if (!type || !(operand->type == *type)) {
        return std::unexpected(resource_refusal(expression, std::string(kValues),
                                                "the operand of '" + take(clang_getUnaryOperatorKindSpelling(op)) +
                                                    "' is not of its modeled type"));
    }
    if (op == CXUnaryOperator_Plus) {
        return operand;
    }
    if (op == CXUnaryOperator_LNot) {
        if (!(operand->type == kernel::kBoolean)) {
            return std::unexpected(
                resource_refusal(expression, std::string(kValues), "the operand of '!' is not a 'bool'"));
        }
        return Value{kernel::Term::primitive(kernel::PrimOp::Not, kernel::kBoolean, {std::move(operand->term)}),
                     kernel::kBoolean};
    }
    // Its definedness owed first (MEM-063).
    return negation(std::move(*operand), expression);
}

// A literal, or an enumerator, as the value Clang evaluates it to.
ResourceLowering::Lowered<ResourceLowering::Value> ResourceLowering::literal_value(CXCursor expression) {
    const auto type = resource_scalar(clang_getCursorType(expression));
    if (!type) {
        return std::unexpected(
            resource_refusal(expression, std::string(kUnmodeled),
                             "a literal of " + type.error() + " is not modeled by the resource program"));
    }
    CXEvalResult evaluated = clang_Cursor_Evaluate(expression);
    if (evaluated == nullptr || clang_EvalResult_getKind(evaluated) != CXEval_Int) {
        if (evaluated != nullptr) {
            clang_EvalResult_dispose(evaluated);
        }
        return std::unexpected(resource_refusal(expression, std::string(kCorrespondence),
                                                "the value of this literal could not be resolved"));
    }
    const bool is_unsigned = clang_EvalResult_isUnsignedInt(evaluated) != 0;
    const kernel::Wide value = is_unsigned ? static_cast<kernel::Wide>(clang_EvalResult_getAsUnsigned(evaluated))
                                           : static_cast<kernel::Wide>(clang_EvalResult_getAsLongLong(evaluated));
    clang_EvalResult_dispose(evaluated);
    return Value{kernel::Term::literal(*type, kernel::wrap_into(*type, value)), *type};
}

// Where a condition sends control: `&&`, `||` and `!` as the routes C++
// evaluates them by, each operand evaluated only on the routes that reach it,
// and any other condition a branch on its value as `bool` (MEM-050;
// C++ [expr.log.and], [expr.log.or]).
ResourceLowering::Lowered<ResourceLowering::Routes> ResourceLowering::condition(CXCursor expression, unsigned depth) {
    if (depth > kMaxNesting) {
        return std::unexpected(resource_refusal(expression, std::string(kUnmodeled),
                                                "a condition nested more deeply than the lowering follows"));
    }
    CXCursor tested = expression;
    // Parentheses, and an implicit operation from `bool` to `bool`, keep the
    // value and leave the routes as they are.
    for (std::optional<CXCursor> inner = bridge::enclosed_operand(tested);
         inner.has_value() && (clang_getCursorKind(tested) == CXCursor_ParenExpr ||
                               (resource_scalar(clang_getCursorType(tested)) == kernel::kBoolean &&
                                resource_scalar(clang_getCursorType(*inner)) == kernel::kBoolean));
         inner = bridge::enclosed_operand(tested)) {
        tested = *inner;
    }
    const CXCursorKind kind = clang_getCursorKind(tested);
    const std::vector<CXCursor> operands = operands_of(tested);
    if (kind == CXCursor_BinaryOperator && operands.size() == 2) {
        const CXBinaryOperatorKind op = clang_getCursorBinaryOperatorKind(tested);
        if (op == CXBinaryOperator_LAnd || op == CXBinaryOperator_LOr) {
            const PathState entry = state_;
            auto first = condition(operands[0], depth + 1);
            if (!first) {
                return first;
            }
            const bool both = op == CXBinaryOperator_LAnd;
            open_ = both ? first->when_true : first->when_false;
            // The second operand is lowered on the route the first sends to
            // it, in the state that route is in (MEM-056).
            if (const auto& side = both ? first->true_state : first->false_state; side.has_value()) {
                state_ = *side;
            }
            auto second = condition(operands[1], depth + 1);
            if (!second) {
                return second;
            }
            return meet_routes(std::move(*first), std::move(*second), both, entry, tested);
        }
    }
    if (kind == CXCursor_UnaryOperator && operands.size() == 1 &&
        clang_getCursorUnaryOperatorKind(tested) == CXUnaryOperator_LNot) {
        auto negated = condition(operands[0], depth + 1);
        if (!negated) {
            return negated;
        }
        return Routes{std::move(negated->when_false), std::move(negated->when_true), std::move(negated->false_state),
                      std::move(negated->true_state)};
    }
    // A test of a pointer against the null pointer (MEM-056).
    auto null = null_test(tested, depth + 1);
    if (!null) {
        return std::unexpected(std::move(null.error()));
    }
    if (null->has_value()) {
        return std::move(**null);
    }
    auto value = value_of(tested, depth + 1);
    if (!value) {
        return std::unexpected(value.error());
    }
    Value tested_value = converted(std::move(*value), kernel::kBoolean);
    const std::uint32_t branch = emit(
        resource::Branch{kernel::Proposition::equality(kernel::Type{kernel::kBoolean}, std::move(tested_value.term),
                                                       kernel::Term::literal(kernel::kBoolean, 1))},
        tested);
    open_.clear();
    return Routes{{OpenEnd{branch, resource::EdgeKind::True}}, {OpenEnd{branch, resource::EdgeKind::False}}};
}

} // namespace cppl::clangbridge::detail
