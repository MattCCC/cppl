#include "three_way.hpp"

#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "expressions.hpp"
#include "implementation_entities.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <algorithm>
#include <array>
#include <clang-c/Index.h>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// A three-way comparison (C++ [expr.spaceship], SPEC.md CONSTRUCT-044,
// COVERAGE-017). The result of a built-in `<=>` on two integers, `bool`
// values or enumerations is a `std::strong_ordering`, and of two floating
// values a `std::partial_ordering`; a program observes it by comparing it with
// literal 0, through the comparison operators the library declares for the
// category, or by `std::is_lt` and its kin. Each such test holds exactly when
// the same relation holds between the operands as Clang converted them, so it
// is lowered to that comparison: `(a <=> b) < 0` to `a < b`, and with the 0 on
// the left, `0 < (a <=> b)` to `b < a`. So it is for floating values too: with
// a NaN the ordering is `unordered`, of which only `!= 0` holds, as only `a !=
// b` holds of the operands ([cmp.partialord]).
// Nothing about the ordering's representation is modeled, so any other use of
// one -- stored, passed, returned, compared with anything but literal 0, or
// produced by a class's `operator<=>` -- is refused.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

namespace {

// Whether `declaration` is one of the comparison category classes of
// <compare>.
bool ordering_class(CXCursor declaration) {
    const std::string name = take(clang_getCursorSpelling(declaration));
    return (name == "strong_ordering" || name == "weak_ordering" || name == "partial_ordering") &&
           library_entity(declaration);
}

bool is_ordering(CXType type) {
    const CXType canonical = clang_getCanonicalType(type);
    return canonical.kind == CXType_Record && ordering_class(clang_getTypeDeclaration(canonical));
}

// The relation a comparison operator of a category with literal 0 tests.
std::optional<BinaryOp> relation(const std::string& name) {
    static constexpr std::array<std::pair<const char*, BinaryOp>, 6> kRelations{{
        {"operator<", BinaryOp::Less},
        {"operator<=", BinaryOp::LessEqual},
        {"operator>", BinaryOp::Greater},
        {"operator>=", BinaryOp::GreaterEqual},
        {"operator==", BinaryOp::Equal},
        {"operator!=", BinaryOp::NotEqual},
    }};
    const auto found = std::ranges::find_if(kRelations, [&](const auto& entry) { return name == entry.first; });
    return found == kRelations.end() ? std::nullopt : std::optional<BinaryOp>{found->second};
}

// The relation each named comparison function of <compare> tests.
std::optional<BinaryOp> named_test(const std::string& name) {
    static constexpr std::array<std::pair<const char*, BinaryOp>, 6> kTests{{
        {"is_lt", BinaryOp::Less},
        {"is_lteq", BinaryOp::LessEqual},
        {"is_gt", BinaryOp::Greater},
        {"is_gteq", BinaryOp::GreaterEqual},
        {"is_eq", BinaryOp::Equal},
        {"is_neq", BinaryOp::NotEqual},
    }};
    const auto found = std::ranges::find_if(kTests, [&](const auto& entry) { return name == entry.first; });
    return found == kTests.end() ? std::nullopt : std::optional<BinaryOp>{found->second};
}

// Whether `argument` is the literal 0 a category is compared with: the
// integer literal 0, through the conversions and the construction of the
// library's parameter type Clang wraps it in.
bool literal_zero(CXCursor argument) {
    CXCursor at = argument;
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(at);
        if (kind == CXCursor_IntegerLiteral) {
            CXEvalResult evaluated = clang_Cursor_Evaluate(at);
            const bool zero = evaluated != nullptr && clang_EvalResult_getKind(evaluated) == CXEval_Int &&
                              clang_EvalResult_getAsLongLong(evaluated) == 0;
            if (evaluated != nullptr) {
                clang_EvalResult_dispose(evaluated);
            }
            return zero;
        }
        if (const std::optional<CXCursor> operand = bridge::enclosed_operand(at)) {
            at = *operand;
            continue;
        }
        const std::vector<CXCursor> inner = children_of(at);
        if (kind != CXCursor_CallExpr || clang_getCursorKind(clang_getCursorReferenced(at)) != CXCursor_Constructor ||
            inner.size() != 1) {
            return false;
        }
        at = inner.front();
    }
    return false;
}

// The built-in `<=>` an argument of a category type is: through the nodes
// Clang wraps it in, and through the conversion of a stronger category to a
// weaker one the library declares (`std::is_lt` takes a `partial_ordering`).
std::optional<CXCursor> spaceship(CXCursor argument) {
    CXCursor at = argument;
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(at);
        if (kind == CXCursor_BinaryOperator) {
            if (clang_getCursorBinaryOperatorKind(at) != CXBinaryOperator_Cmp) {
                return std::nullopt;
            }
            return at;
        }
        if (const std::optional<CXCursor> operand = bridge::enclosed_operand(at)) {
            at = *operand;
            continue;
        }
        std::vector<CXCursor> inner = children_of(at);
        if (kind == CXCursor_CallExpr) {
            const CXCursor conversion = clang_getCursorReferenced(at);
            if (clang_getCursorKind(conversion) != CXCursor_ConversionFunction ||
                !ordering_class(clang_getCursorSemanticParent(conversion))) {
                return std::nullopt;
            }
        } else if (kind == CXCursor_MemberRefExpr) {
            std::erase_if(inner, [](CXCursor child) { return clang_isExpression(clang_getCursorKind(child)) == 0; });
        } else {
            return std::nullopt;
        }
        if (inner.size() != 1) {
            return std::nullopt;
        }
        at = inner.front();
    }
    return std::nullopt;
}

// The two operands of the `<=>` an ordering argument is, as Clang converted
// them, or why they are not compared here.
std::expected<std::pair<CXCursor, CXCursor>, std::string> compared(CXCursor ordering) {
    const std::optional<CXCursor> comparison = spaceship(ordering);
    if (!comparison) {
        return std::unexpected("a three-way comparison is modeled only where a built-in '<=>' is itself tested "
                               "against literal 0: an ordering a class's 'operator<=>' produces, or one stored, "
                               "passed or returned first, is not modeled (SPEC.md CONSTRUCT-044)");
    }
    std::vector<CXCursor> operands = children_of(*comparison);
    std::erase_if(operands, [](CXCursor child) { return clang_isExpression(clang_getCursorKind(child)) == 0; });
    if (operands.size() != 2) {
        return std::unexpected("the operands of this three-way comparison could not be resolved");
    }
    const bool floating = convert_type(clang_getCursorType(operands[0])).kind == TypeKind::Float &&
                          convert_type(clang_getCursorType(operands[1])).kind == TypeKind::Float;
    for (const CXCursor operand : operands) {
        if (!floating && !integral(convert_type(clang_getCursorType(operand)))) {
            return std::unexpected("a three-way comparison of '" +
                                   take(clang_getTypeSpelling(clang_getCursorType(operand))) +
                                   "' values is not modeled: only integers, 'bool' values, enumerations and modeled "
                                   "floating values are (SPEC.md CONSTRUCT-044)");
        }
    }
    return std::pair{operands[0], operands[1]};
}

// An operand of a built-in `<=>`. Operands of one enumeration type are
// compared as values of its underlying type (C++ [expr.spaceship]), and Clang
// writes that conversion for a scoped enumeration too, which converts
// implicitly nowhere else: its value is a value of the underlying type, read
// as the conversion of an unscoped one is.
Expr compared_value(CXCursor operand, const Signature& signature, const Locals& locals, unsigned depth) {
    if (const std::optional<CXCursor> inner = bridge::implicit_operand(operand)) {
        const CXType nested = clang_getCanonicalType(clang_getCursorType(*inner));
        if (nested.kind == CXType_Enum && clang_EnumDecl_isScoped(clang_getTypeDeclaration(nested)) != 0) {
            Expr value = build_expression(*inner, signature, locals, depth + 1);
            if (std::holds_alternative<Unsupported>(value.node)) {
                return value;
            }
            const Type underlying = convert_type(clang_getEnumDeclIntegerType(clang_getTypeDeclaration(nested)));
            const Type converted = convert_type(clang_getCursorType(operand));
            if (!integral(underlying)) {
                return unsupported_expression(operand, "the underlying type of '" +
                                                           take(clang_getTypeSpelling(nested)) + "' is not modeled");
            }
            value.type = underlying;
            if (same_modeled_value(converted, underlying)) {
                value.type = converted;
                return value;
            }
            return integral_conversion(std::move(value), converted, operand, false);
        }
    }
    return build_expression(operand, signature, locals, depth + 1);
}

// The comparison of two floating values `op` names.
FloatOperation floating_relation(BinaryOp op) {
    switch (op) {
        case BinaryOp::Less:
            return FloatOperation::Less;
        case BinaryOp::LessEqual:
            return FloatOperation::LessEqual;
        case BinaryOp::Greater:
            return FloatOperation::Greater;
        case BinaryOp::GreaterEqual:
            return FloatOperation::GreaterEqual;
        case BinaryOp::NotEqual:
            return FloatOperation::NotEqual;
        default:
            return FloatOperation::Equal;
    }
}

} // namespace

std::optional<ThreeWayTest> library_order(CXCursor call) {
    const auto binary = [](CXCursor cursor) {
        const auto callee = clang_getCursorReferenced(cursor);
        return clang_getCursorKind(cursor) == CXCursor_CallExpr && clang_Cursor_getNumArguments(cursor) == 2 &&
               clang_getCursorKind(callee) == CXCursor_FunctionDecl && clang_Cursor_getNumArguments(callee) == 2 &&
               library_entity(callee);
    };
    const auto op = relation(take(clang_getCursorSpelling(clang_getCursorReferenced(call))));
    if (!op || *op == BinaryOp::Equal || *op == BinaryOp::NotEqual || !binary(call))
        return std::nullopt;
    const CXCursor first = clang_Cursor_getArgument(call, 0);
    const CXCursor second = clang_Cursor_getArgument(call, 1);
    const bool left = is_ordering(clang_getCursorType(first));
    const bool right = is_ordering(clang_getCursorType(second));
    if (!left && !right)
        return ThreeWayTest{*op, first, second};
    if (left == right || !literal_zero(left ? second : first))
        return std::nullopt;
    const auto order = bridge::strip_parens(left ? first : second);
    if (!binary(order) || take(clang_getCursorSpelling(clang_getCursorReferenced(order))) != "operator<=>")
        return std::nullopt;
    return ThreeWayTest{*op, clang_Cursor_getArgument(order, left ? 0 : 1),
                        clang_Cursor_getArgument(order, left ? 1 : 0)};
}

// A call that tests a category's value: a comparison operator the library
// declares for it, with literal 0 on either side, or one of the named
// comparison functions. Nothing else is a test of an ordering, and a call that
// is one but not of a built-in `<=>`'s result, or not against literal 0, is
// refused.
std::optional<std::expected<ThreeWayTest, std::string>> three_way_test(CXCursor call) {
    const CXCursor callee = clang_getCursorReferenced(call);
    if (clang_Cursor_isNull(callee) != 0 || clang_getCursorKind(callee) != CXCursor_FunctionDecl ||
        !library_entity(callee)) {
        return std::nullopt;
    }
    const std::string name = take(clang_getCursorSpelling(callee));
    const int count = clang_Cursor_getNumArguments(call);
    if (const std::optional<BinaryOp> op = relation(name); op && count == 2) {
        const CXCursor first = clang_Cursor_getArgument(call, 0);
        const CXCursor second = clang_Cursor_getArgument(call, 1);
        const bool first_ordering = is_ordering(clang_getCursorType(first));
        const bool second_ordering = is_ordering(clang_getCursorType(second));
        if (!first_ordering && !second_ordering) {
            return std::nullopt;
        }
        if (first_ordering && second_ordering) {
            return std::unexpected("two orderings compared with each other are not modeled: a three-way "
                                   "comparison's result is tested only against literal 0 (SPEC.md CONSTRUCT-044)");
        }
        if (!literal_zero(first_ordering ? second : first)) {
            return std::unexpected("a three-way comparison's result is tested only against literal 0 (SPEC.md "
                                   "CONSTRUCT-044)");
        }
        const auto operands = compared(first_ordering ? first : second);
        if (!operands) {
            return std::unexpected(operands.error());
        }
        // `0 < (a <=> b)` holds when `a > b`, that is when `b < a`.
        return first_ordering ? ThreeWayTest{*op, operands->first, operands->second}
                              : ThreeWayTest{*op, operands->second, operands->first};
    }
    if (const std::optional<BinaryOp> op = named_test(name); op && count == 1) {
        const CXCursor argument = clang_Cursor_getArgument(call, 0);
        if (!is_ordering(clang_getCursorType(argument))) {
            return std::nullopt;
        }
        const auto operands = compared(argument);
        if (!operands) {
            return std::unexpected(operands.error());
        }
        return ThreeWayTest{*op, operands->first, operands->second};
    }
    return std::nullopt;
}

// The test, as the comparison of the two operands it holds exactly when.
Expr build_three_way_test(const ThreeWayTest& test, CXCursor call, const Signature& signature, const Locals& locals,
                          unsigned depth) {
    Expr left = compared_value(test.left, signature, locals, depth);
    Expr right = compared_value(test.right, signature, locals, depth);
    Expr expr;
    expr.type = convert_type(clang_getCursorType(call));
    expr.location = presumed_location(clang_getCursorLocation(call));
    // The operands have one type, the one Clang converted both to.
    if (left.type.kind == TypeKind::Float || right.type.kind == TypeKind::Float) {
        for (Expr* operand : {&left, &right}) {
            if (std::holds_alternative<Unsupported>(operand->node)) {
                return std::move(*operand);
            }
        }
        if (!same_modeled_value(left.type, right.type)) {
            return unsupported_expression(call, "malformed three-way comparison: its operands have two types");
        }
        expr.node = Floating{floating_relation(test.op), 0, {std::move(left), std::move(right)}};
        return expr;
    }
    expr.node = Binary{test.op, {std::move(left), std::move(right)}};
    return expr;
}

} // namespace cppl::clangbridge::detail
