#include "conversions.hpp"

#include "access.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "floating.hpp"
#include "places.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

// The conversions C++ performs between the types this implementation models,
// and whether a value of a type carries a refinement (SPEC.md ARITH-008,
// 17.2.1).
namespace cppl::clangbridge::detail {

using bridge::presumed_location;

// Whether two Clang types denote the same modeled value. Qualifiers are not
// part of a value, so a read of a `const` local is the value it holds; two
// spellings that Clang laid out identically are the same machine integer. A
// type CPPL does not model is never "the same" as anything.
// Whether a value of `type` carries a refinement anywhere in it: its own, or
// one of a member or an element it is made of (SPEC.md 17.2.1). Past the depth
// places are tracked to, the answer is yes, which only costs an obligation.
bool carries_refinement(const Type& type, unsigned depth) {
    if (!type.refinements.empty() || depth > kMaxPlaceDepth) {
        return true;
    }
    return std::ranges::any_of(type.projections,
                               [depth](const Type& component) { return carries_refinement(component, depth + 1); });
}

bool same_modeled_value(const Type& outer, const Type& inner) {
    return outer.kind != TypeKind::Unsupported && outer.kind == inner.kind && outer.width == inner.width &&
           outer.is_signed == inner.is_signed && outer.representation == inner.representation;
}

namespace {

// Why nothing is read from a volatile object: what a read yields need be
// neither what this body wrote there last nor what a read before it yielded.
constexpr std::string_view kVolatileObject =
    "the object is volatile, so its value may change by means no statement of the program shows (SPEC.md E.21)";

} // namespace

// Whether the node Clang wraps around an operand of type `inner` to give it
// type `outer` leaves its value as it is: the same type, or the same type but
// for the top-level `const` a read drops, `const T* const` read as `const T*`
// included (C++ [conv.lval], [expr.type]). A read of a volatile object is no
// such node.
bool same_read_type(CXType outer, CXType inner) {
    return clang_equalTypes(outer, inner) != 0 ||
           (clang_isVolatileQualifiedType(inner) == 0 &&
            clang_equalTypes(clang_getUnqualifiedType(outer), clang_getUnqualifiedType(inner)) != 0);
}

// Why the conversion of an operand of type `inner` to `outer` is refused, where
// it is none of those modeled. One that drops `volatile` is a read: a reference
// keeps the qualifier of what it is bound to (C++ [dcl.init.ref]).
std::string implicit_conversion_refusal(CXType outer, CXType inner) {
    std::string reason = "implicit conversion from '" + bridge::take(clang_getTypeSpelling(inner)) + "' to '" +
                         bridge::take(clang_getTypeSpelling(outer)) + "' is not modeled";
    if (clang_isVolatileQualifiedType(inner) != 0 && clang_isVolatileQualifiedType(outer) == 0) {
        reason.append(": ").append(kVolatileObject);
    }
    return reason;
}

// Why the value `expression` has is not modeled, where it is one read from a
// volatile object. A prvalue of a scalar type is never volatile (C++
// [expr.type]), so an expression of a volatile type designates the object. This
// is asked of the expression itself where no node of a conversion shows the
// read: of what an update changes, and of an initializer in braces, which
// libclang gives as it is written. A member or an element of a volatile object
// is volatile (C++ [expr.ref]), which its declaration does not show.
std::optional<std::string> volatile_read_refusal(CXCursor expression) {
    const CXType type = clang_getCanonicalType(clang_getCursorType(expression));
    if (clang_isVolatileQualifiedType(type) == 0) {
        return std::nullopt;
    }
    return ("a read of an object of type '" + bridge::take(clang_getTypeSpelling(type)) + "' is not modeled: ")
        .append(kVolatileObject);
}

// Whether a type is a built-in integer type this implementation models, as
// the operand or the result of an integral conversion. A scoped enum carries
// its underlying type but is not one: converting it is a cast of its own, and
// `bool` converts by truth, not by reduction (SPEC.md ARITH-008).
bool integral(const Type& type) {
    return type.kind == TypeKind::Int && type.representation.identity.empty() && type.width >= 1 && type.width <= 64;
}

// The conversion of `operand` to `type`, where Clang converts one modeled
// integer type to another. Nothing is decided here about which conversion C++
// performs: `type` is the one Clang recorded.
Expr integral_conversion(Expr operand, Type type, CXCursor at, bool written) {
    Expr converted;
    converted.type = std::move(type);
    converted.location = presumed_location(clang_getCursorLocation(at));
    converted.node = Conversion{{std::move(operand)}, written};
    return converted;
}

// The conversion of `operand` to `type` where exactly one of the two is `bool`
// and the other a modeled integer type (SPEC.md ARITH-008): an integer converts
// to `bool` as whether it is nonzero, and `bool` to an integer type as 1 when
// true and 0 when false, which is what C++ defines each to be. The second is the
// core's conversion of its one-bit value; the first is never stated with it.
Expr boolean_conversion(Expr operand, Type type, CXCursor at) {
    if (type.kind == TypeKind::Bool) {
        Expr zero;
        zero.type = operand.type;
        zero.location = operand.location;
        zero.node = IntLiteral{0};
        Expr nonzero;
        nonzero.type = std::move(type);
        nonzero.location = presumed_location(clang_getCursorLocation(at));
        nonzero.node = Binary{BinaryOp::NotEqual, {std::move(operand), std::move(zero)}};
        return nonzero;
    }
    return integral_conversion(std::move(operand), std::move(type), at, false);
}

// Whether `from` and `to` are a modeled integer type and `bool`, in either order.
bool boolean_pair(const Type& from, const Type& to) {
    return (from.kind == TypeKind::Bool && integral(to)) || (integral(from) && to.kind == TypeKind::Bool);
}

bool scalar_type(const Type& type) {
    return type.kind == TypeKind::Int || type.kind == TypeKind::Bool || type.kind == TypeKind::Float;
}

Expr scalar_constant(const Type& type, std::int64_t value, CXCursor at) {
    if (!scalar_type(type)) {
        return bridge::unsupported_expression(at, "a constant of type '" + type.spelling + "' is not modeled");
    }
    Expr constant;
    constant.type = type;
    constant.type.refinements.clear(); // a value is not the storage's type
    constant.type.bit_width = 0;       // nor its width: it is stored into it
    constant.location = presumed_location(clang_getCursorLocation(at));
    if (type.kind == TypeKind::Float) {
        constant.node = Floating{FloatOperation::Literal, static_cast<std::uint64_t>(value), {}};
    } else {
        constant.node = IntLiteral{value};
    }
    return constant;
}

std::optional<Expr> scalar_conversion(Expr value, const Type& type, CXCursor at) {
    Type target = type;
    target.refinements.clear();
    target.bit_width = 0;
    if (std::holds_alternative<Unsupported>(value.node) || same_modeled_value(target, value.type)) {
        return value;
    }
    if (integral(target) && integral(value.type)) {
        return integral_conversion(std::move(value), std::move(target), at, false);
    }
    if (boolean_pair(value.type, target)) {
        return boolean_conversion(std::move(value), std::move(target), at);
    }
    if (floating_pair(value.type, target)) {
        return floating_conversion(std::move(value), target, at);
    }
    return std::nullopt;
}

// Whether C++ may perform arithmetic on this type only after an integral
// promotion: to `int` where `int` holds every value, otherwise to `unsigned
// int`. This errs toward yes: every type but those of `int`'s rank or above
// counts as promoted, and an update whose promoted type `promoted_type` does
// not establish is refused.
bool promoted_before_arithmetic(CXType type) {
    const auto canonical = clang_getCanonicalType(type);
    if (canonical.kind == CXType_LValueReference || canonical.kind == CXType_RValueReference)
        type = reference_value_type(type);
    switch (clang_getCanonicalType(type).kind) {
        case CXType_Int:
        case CXType_UInt:
        case CXType_Long:
        case CXType_ULong:
        case CXType_LongLong:
        case CXType_ULongLong:
            return false;
        default:
            return true;
    }
}

// C++ promotes a bit-field by its width, whatever its declared type, and one
// wider than `int` not at all; any other type of lower rank than `int`, the
// character types included, by the values it holds ([conv.prom]). A type of
// lower rank that `int` and `unsigned int` both cannot hold promotes to a wider
// one, which the target's width of `int` does not name.
std::optional<Type> promoted_type(const Type& place, CXType written, std::uint16_t int_width) {
    const bool lower_rank = promoted_before_arithmetic(written);
    const bool narrow = place.bit_width != 0;
    Type own = place;
    own.refinements.clear();
    if (narrow) {
        own.bit_width = 0;
        own.spelling = bridge::take(clang_getTypeSpelling(clang_getUnqualifiedType(clang_getCanonicalType(written))));
    }
    if (!lower_rank && !narrow) {
        return own;
    }
    if (int_width == 0) {
        return std::nullopt;
    }
    const std::uint16_t bits = place.kind == TypeKind::Bool ? 1 : narrow ? place.bit_width : place.width;
    if (bits > int_width) {
        return lower_rank ? std::nullopt : std::optional{std::move(own)};
    }
    Type promoted;
    promoted.kind = TypeKind::Int;
    promoted.width = int_width;
    promoted.is_signed = bits < int_width || place.is_signed;
    promoted.spelling = promoted.is_signed ? "int" : "unsigned int";
    return promoted;
}

} // namespace cppl::clangbridge::detail
