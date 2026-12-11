#include "enumerations.hpp"

#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "domains.hpp"
#include "expressions.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <algorithm>
#include <bit>
#include <cctype>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <variant>

// The values of an enumeration and the conversions to and from one.
//
// An enumeration whose underlying type is fixed -- every scoped one, and an
// unscoped one that writes `: T` -- holds every value of that type, and an
// integer cast to it is the integral conversion to that type ([dcl.enum]/5,
// [expr.static.cast]/10). An unscoped enumeration without a fixed type holds
// only the values of the narrowest integer type, signed where an enumerator is
// negative, that holds every enumerator ([dcl.enum]/8), and is modeled as that
// type: a value of it is one of those, and a cast of any other value to it is
// undefined from C++17, so the cast owes that its value is one of them
// (SPEC.md ARITH-008, DECLCOVER-007). Its value converts to an integer type as
// that value ([conv.prom], [conv.integral]) and to `bool` as whether it is
// nonzero ([conv.bool]).
//
// libclang does not say whether an underlying type is fixed. Clang prints the
// declaration with `: T` exactly when it is, so that is what is read; a
// declaration printed in any other shape, such as with an attribute, is read
// as holding its whole underlying type, which supposes less, and a cast to it
// is refused.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

// `type` without the enumeration it denotes: the integer it is modeled as.
Type plain(Type type) {
    type.representation = Representation{};
    return type;
}

} // namespace

std::optional<bool> fixed_underlying_type(CXCursor declaration) {
    if (clang_EnumDecl_isScoped(declaration) != 0) {
        return true;
    }
    const CXCursor definition = clang_getCursorDefinition(declaration);
    const CXCursor printed = clang_Cursor_isNull(definition) != 0 ? declaration : definition;
    CXPrintingPolicy policy = clang_getCursorPrintingPolicy(printed);
    clang_PrintingPolicy_setProperty(policy, CXPrintingPolicy_TerseOutput, 1);
    std::string text = take(clang_getCursorPrettyPrinted(printed, policy));
    clang_PrintingPolicy_dispose(policy);
    if (const std::size_t body = text.find('{'); body != std::string::npos) {
        text.erase(body);
    }
    while (!text.empty() && std::isspace(static_cast<unsigned char>(text.back())) != 0) {
        text.pop_back();
    }
    // `enum`, then the name unless it has none, then ` : T` where T is fixed.
    for (const std::string& head : {std::string{"enum"}, "enum " + take(clang_getCursorSpelling(printed))}) {
        if (text == head) {
            return false;
        }
        if (text.starts_with(head + " : ")) {
            return true;
        }
    }
    return std::nullopt;
}

UnfixedValues unfixed_values(CXCursor definition, bool underlying_is_signed) {
    std::uint64_t greatest = 0;
    std::uint64_t most_negative = 0; // -(least + 1) for the least negative enumerator
    bool negative = false;
    for (const CXCursor child : children_of(definition)) {
        if (clang_getCursorKind(child) != CXCursor_EnumConstantDecl) {
            continue;
        }
        const std::int64_t value = enumerator_value(child, underlying_is_signed);
        if (underlying_is_signed && value < 0) {
            negative = true;
            most_negative = std::max(most_negative, static_cast<std::uint64_t>(-(value + 1)));
        } else {
            greatest = std::max(greatest, static_cast<std::uint64_t>(value));
        }
    }
    UnfixedValues values;
    if (negative) {
        // Two's complement of M bits holds -2^(M-1) to 2^(M-1) - 1.
        values.is_signed = true;
        values.width =
            static_cast<std::uint16_t>(1 + std::max(std::bit_width(greatest), std::bit_width(most_negative)));
        return values;
    }
    values.only_zero = greatest == 0;
    values.width = static_cast<std::uint16_t>(std::max<int>(1, std::bit_width(greatest)));
    return values;
}

std::optional<Expr> enumeration_cast(CXCursor cursor, CXCursor operand, const Type& source, const Type& destination,
                                     const Signature& signature, const Locals& locals, unsigned depth) {
    const CXType from = clang_getCanonicalType(clang_getCursorType(operand));
    const CXType to = clang_getCanonicalType(clang_getCursorType(cursor));
    // An enumeration's value cast to an integer type is that value converted
    // ([expr.static.cast]/9: as from the underlying type, which holds it).
    if (from.kind == CXType_Enum && !mathematical_domain(from).has_value() && source.kind == TypeKind::Int &&
        !source.representation.identity.empty() && integral(destination)) {
        Expr value = build_expression(operand, signature, locals, depth + 1);
        if (std::holds_alternative<Unsupported>(value.node)) {
            return value;
        }
        value.type = plain(std::move(value.type));
        if (same_modeled_value(destination, value.type)) {
            if (auto* conversion = std::get_if<Conversion>(&value.node)) {
                conversion->written = true;
            }
            value.type = destination;
            return value;
        }
        return integral_conversion(std::move(value), destination, cursor, true);
    }
    if (to.kind != CXType_Enum || !integral(source) || destination.kind != TypeKind::Int ||
        destination.representation.identity.empty()) {
        return std::nullopt;
    }
    const CXCursor declaration = clang_getTypeDeclaration(to);
    const Type underlying = convert_type(clang_getEnumDeclIntegerType(declaration));
    const std::optional<bool> fixed = fixed_underlying_type(declaration);
    if (!fixed) {
        return unsupported_expression(cursor, "a cast to '" + destination.spelling +
                                                  "' is not modeled: whether its underlying type is fixed, which "
                                                  "decides its values, is not read from its declaration");
    }
    if (*fixed) {
        // An integer cast to an enumeration whose underlying type is fixed is
        // the integral conversion to that type, whose value the enumeration
        // then holds: a signed one owes the value fits, as every conversion
        // to it does (SPEC.md ARITH-008).
        if (!integral(underlying) || underlying.width != destination.width ||
            underlying.is_signed != destination.is_signed) {
            return std::nullopt;
        }
        Expr expression = build_expression(operand, signature, locals, depth + 1);
        if (std::holds_alternative<Unsupported>(expression.node)) {
            return expression;
        }
        if (!same_modeled_value(underlying, source)) {
            expression = integral_conversion(std::move(expression), underlying, cursor, true);
        } else if (auto* conversion = std::get_if<Conversion>(&expression.node)) {
            conversion->written = true;
        }
        expression.type = destination;
        return expression;
    }
    if (unfixed_values(clang_getCursorDefinition(declaration), underlying.is_signed).only_zero) {
        return unsupported_expression(cursor, "a cast to '" + destination.spelling +
                                                  "' is not modeled: every enumerator of it is 0, and C++17 gives "
                                                  "such an enumeration the value 0 alone, which no integer type "
                                                  "this implementation models holds alone");
    }
    // Without a fixed type the value is kept where the enumeration holds it
    // and the cast is undefined otherwise, so each evaluation owes that it
    // does, whatever the signedness ([expr.static.cast]/10).
    Expr expression = build_expression(operand, signature, locals, depth + 1);
    if (std::holds_alternative<Unsupported>(expression.node)) {
        return expression;
    }
    Expr converted = integral_conversion(std::move(expression), plain(destination), cursor, true);
    std::get<Conversion>(converted.node).enumerated = true;
    converted.type = destination;
    return converted;
}

std::optional<Expr> enumeration_promotion(CXCursor cursor, CXCursor inner, CXType nested, const Type& converted,
                                          const Signature& signature, const Locals& locals, unsigned depth) {
    if (nested.kind != CXType_Enum || clang_EnumDecl_isScoped(clang_getTypeDeclaration(nested)) != 0 ||
        mathematical_domain(nested).has_value() || (!integral(converted) && converted.kind != TypeKind::Bool)) {
        return std::nullopt;
    }
    Expr value = build_expression(inner, signature, locals, depth + 1);
    if (std::holds_alternative<Unsupported>(value.node)) {
        return value;
    }
    if (value.type.kind != TypeKind::Int || value.type.width == 0) {
        return unsupported_expression(cursor, "the underlying type of '" + take(clang_getTypeSpelling(nested)) +
                                                  "' is not modeled");
    }
    value.type = plain(std::move(value.type));
    if (converted.kind == TypeKind::Bool) {
        return boolean_conversion(std::move(value), converted, cursor);
    }
    if (same_modeled_value(converted, value.type)) {
        value.type = converted;
        return value;
    }
    return integral_conversion(std::move(value), converted, cursor, false);
}

} // namespace cppl::clangbridge::detail
