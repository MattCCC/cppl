#include "base_upcasts.hpp"

#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "expressions.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <utility>
#include <variant>

namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::take;

// `cursor`, the conversion of the derived object `derived_cursor` to a prefix
// base of its class, is that object's base subobject, whose members are the
// object's first ones (`record_fields`, C++ [conv.ptr], [class.derived]): its
// value is assembled from them (TRUST.md TCB-AGGREGATE-001, TCB-OBJ-013).
Expr upcast_value(CXCursor cursor, CXCursor derived_cursor, const Signature& signature, const Locals& locals,
                  unsigned depth) {
    const CXType outer = clang_getCanonicalType(clang_getCursorType(cursor));
    const CXType nested = clang_getCanonicalType(clang_getCursorType(derived_cursor));
    const Type converted = convert_type(outer);
    Expr derived = build_expression(derived_cursor, signature, locals, depth + 1);
    if (std::holds_alternative<Unsupported>(derived.node)) {
        return derived;
    }
    const std::size_t count = converted.projections.size();
    if (converted.kind != TypeKind::Value || derived.type.kind != TypeKind::Value ||
        converted.representation.components.size() != count || derived.type.projections.size() < count) {
        return unsupported_expression(cursor, "the conversion from '" + take(clang_getTypeSpelling(nested)) +
                                                  "' to its base '" + take(clang_getTypeSpelling(outer)) +
                                                  "' is not between modeled values");
    }
    // An object the body tracks member by member is already assembled, and its
    // first operands are the base's members.
    const auto* assembled = std::get_if<Aggregate>(&derived.node);
    if (assembled != nullptr && assembled->operands.size() < count) {
        return unsupported_expression(cursor, "the derived object converted to its base '" +
                                                  take(clang_getTypeSpelling(outer)) +
                                                  "' is not assembled from every member of the base");
    }
    Aggregate base;
    for (std::size_t member = 0; member < count; ++member) {
        if (!same_modeled_value(converted.projections[member], derived.type.projections[member])) {
            return unsupported_expression(cursor, "member '" + converted.representation.components[member].name +
                                                      "' of base '" + take(clang_getTypeSpelling(outer)) +
                                                      "' is not the derived object's member at its position");
        }
        if (assembled != nullptr) {
            base.operands.push_back(assembled->operands[member]);
            continue;
        }
        Expr member_value;
        member_value.type = derived.type.projections[member];
        member_value.location = presumed_location(clang_getCursorLocation(cursor));
        member_value.node = Projection{static_cast<std::uint32_t>(member), {derived}};
        base.operands.push_back(std::move(member_value));
    }
    Expr value;
    value.type = converted;
    value.location = presumed_location(clang_getCursorLocation(cursor));
    value.node = std::move(base);
    return value;
}

} // namespace cppl::clangbridge::detail
