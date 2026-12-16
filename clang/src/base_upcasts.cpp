#include "base_upcasts.hpp"

#include "call_objects.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "expressions.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::take;

// `cursor`, the conversion of the derived object `derived_cursor` to a base of
// its class whose members the class holds, is that object's base subobject
// (`base_positions`, C++ [conv.ptr], [class.derived]): its value is assembled
// from the object's members the base's are, each where the derived class
// lists it (TRUST.md TCB-AGGREGATE-001, TCB-OBJ-013).
Expr upcast_value(CXCursor cursor, CXCursor derived_cursor, const Signature& signature, const Locals& locals,
                  unsigned depth) {
    const CXCursor object = designated_object(derived_cursor);
    const CXType outer = clang_getCanonicalType(clang_getCursorType(cursor));
    const CXType nested = clang_getCanonicalType(clang_getCursorType(object));
    const Type converted = convert_type(outer);
    Expr derived = build_expression(object, signature, locals, depth + 1);
    if (std::holds_alternative<Unsupported>(derived.node)) {
        return derived;
    }
    const std::size_t count = converted.projections.size();
    const std::optional<std::vector<std::size_t>> positions = bridge::base_positions(outer, nested);
    if (converted.kind != TypeKind::Value || derived.type.kind != TypeKind::Value ||
        converted.representation.components.size() != count || !positions.has_value() || positions->size() != count ||
        std::ranges::any_of(*positions,
                            [&](std::size_t position) { return position >= derived.type.projections.size(); })) {
        return unsupported_expression(cursor, "the conversion from '" + take(clang_getTypeSpelling(nested)) +
                                                  "' to its base '" + take(clang_getTypeSpelling(outer)) +
                                                  "' is not between modeled values");
    }
    // An object the body tracks member by member is already assembled, its
    // operands the derived class's members.
    const auto* assembled = std::get_if<Aggregate>(&derived.node);
    if (assembled != nullptr && assembled->operands.size() != derived.type.projections.size()) {
        return unsupported_expression(cursor, "the derived object converted to its base '" +
                                                  take(clang_getTypeSpelling(outer)) +
                                                  "' is not assembled from every member of the base");
    }
    Aggregate base;
    for (std::size_t member = 0; member < count; ++member) {
        const std::size_t position = (*positions)[member];
        if (!same_modeled_value(converted.projections[member], derived.type.projections[position])) {
            return unsupported_expression(cursor, "member '" + converted.representation.components[member].name +
                                                      "' of base '" + take(clang_getTypeSpelling(outer)) +
                                                      "' is not the derived object's member at its position");
        }
        if (assembled != nullptr) {
            base.operands.push_back(assembled->operands[position]);
            continue;
        }
        Expr member_value;
        member_value.type = derived.type.projections[position];
        member_value.location = presumed_location(clang_getCursorLocation(cursor));
        member_value.node = Projection{static_cast<std::uint32_t>(position), {derived}};
        base.operands.push_back(std::move(member_value));
    }
    Expr value;
    value.type = converted;
    value.location = presumed_location(clang_getCursorLocation(cursor));
    value.node = std::move(base);
    return value;
}

// A downcast whose object's dynamic type is known to be its target class, or
// one deriving from it, designates that object or the subobject of it of the
// target class (`downcast_origin`, C++ [expr.static.cast]/2,
// [expr.dynamic.cast]/9); a dynamic_cast to a reference to a base of its
// operand's class tests nothing and is the conversion to the base
// ([expr.dynamic.cast]/5). Nothing for any other cast; any other downcast or
// dynamic_cast is refused by name before this (refused_casts.cpp).
std::optional<Expr> class_cast_value(CXCursor cursor, const Signature& signature, const Locals& locals,
                                     unsigned depth) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind != CXCursor_CXXStaticCastExpr && kind != CXCursor_CStyleCastExpr && kind != CXCursor_CXXDynamicCastExpr) {
        return std::nullopt;
    }
    if (const std::optional<CXCursor> origin = bridge::downcast_origin(cursor)) {
        const CXType object = clang_getCanonicalType(clang_getCursorType(*origin));
        const CXType target = clang_getCanonicalType(clang_getCursorType(cursor));
        if (clang_equalCursors(clang_getCanonicalCursor(clang_getTypeDeclaration(object)),
                               clang_getCanonicalCursor(clang_getTypeDeclaration(target))) != 0) {
            return build_expression(*origin, signature, locals, depth + 1);
        }
        return upcast_value(cursor, *origin, signature, locals, depth);
    }
    if (kind != CXCursor_CXXDynamicCastExpr) {
        return std::nullopt;
    }
    const std::vector<CXCursor> inner = bridge::children_of(cursor);
    const auto operand =
        std::ranges::find_if(inner, [](CXCursor child) { return clang_isExpression(clang_getCursorKind(child)) != 0; });
    if (operand != inner.end() && bridge::base_upcast(clang_getCursorType(cursor), clang_getCursorType(*operand))) {
        return upcast_value(cursor, *operand, signature, locals, depth);
    }
    if (operand != inner.end()) {
        return undecomposed_upcast(cursor, *operand);
    }
    return std::nullopt;
}

// The implicit conversion `cursor` of the object `derived_cursor` to a base
// of its class: its base subobject, whose members are the object's where
// `base_positions` lists them (`upcast_value`), or refused naming why the
// class's bases are not decomposed. Nothing for any other conversion.
std::optional<Expr> implicit_upcast_value(CXCursor cursor, CXCursor derived_cursor, const Signature& signature,
                                          const Locals& locals, unsigned depth) {
    if (clang_getCursorKind(cursor) != CXCursor_UnexposedExpr) {
        return std::nullopt;
    }
    if (bridge::base_upcast(clang_getCursorType(cursor), clang_getCursorType(derived_cursor))) {
        return upcast_value(cursor, derived_cursor, signature, locals, depth);
    }
    return undecomposed_upcast(cursor, derived_cursor);
}

// The conversion `cursor` of the object `derived_cursor` to a base of its
// class whose bases are not decomposed, refused naming why they are not.
std::optional<Expr> undecomposed_upcast(CXCursor cursor, CXCursor derived_cursor) {
    const CXType outer = clang_getCanonicalType(clang_getCursorType(cursor));
    const CXType nested = clang_getCanonicalType(clang_getCursorType(derived_cursor));
    if (!bridge::derives_from_class(nested, outer)) {
        return std::nullopt;
    }
    const std::expected<std::vector<CXType>, std::string> decomposed = bridge::base_decomposition(nested);
    if (decomposed.has_value()) {
        return std::nullopt;
    }
    return unsupported_expression(cursor, "'" + take(clang_getTypeSpelling(nested)) +
                                              "' is not decomposed: its base subobject is not modeled: " +
                                              decomposed.error() + " (SPEC.md CLASS-015)");
}

} // namespace cppl::clangbridge::detail
