#include "bit_fields.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "decompositions.hpp"
#include "enumerations.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "types.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// A bit-field of the program's own class (SPEC.md DECLCOVER-011, CONSTRUCT-122).
//
// A bit-field of width `w` holds the values of a `w`-bit integer of its declared
// type's signedness, so where `w` is below that type's width its storage is
// verified as that integer type, which the core has at every width from 1 to 64:
// the storage needs no fact beside its type to bound it. Here it keeps its
// declared type with that width recorded (`Type::bit_width`), so the bridge
// compares it with the declared type's values as Clang does, and elaboration
// states it at its width. It is a place of its own, as any scalar member is: a
// store to it leaves every other member's value, a bit-field beside it
// included, as it was (C++ [intro.memory], [expr.ass]). Sharing a memory
// location with its neighbours matters only to concurrent access, which a
// verified body does not perform (SPEC.md CONCUR-003).
//
// The value C++ reads from a bit-field has its declared type, and C++ promotes
// it by its width from there, as Clang records; a read is therefore the storage
// widened to the declared type, which keeps every value. A store converts the
// value to the declared type, as Clang records, and then into the bit-field,
// which C++ defines only where the bit-field can represent the value: otherwise
// the bit-field holds a value the implementation chooses, signed or unsigned
// alike (C++20 [expr.ass], [dcl.init]). Every write of a place reaches it
// through `BodyLowering::bind`, which converts the value into the storage, and
// that conversion owes the value fits, in every mode, as a conversion to a
// signed type does (SPEC.md ARITH-008).
//
// An unnamed bit-field is not a member and holds no value, so it is left out
// of the members (`record_fields`). What is refused: a bit-field wider than its
// declared type, whose extra bits are padding; one whose declared type is a
// refinement, whose predicate is stated of the declared type rather than of
// the storage; one whose type is not an integer type, an enumeration or
// `bool`; one of a union, whose members share one storage, which is also
// refused whole (`convert_type`); and a bit-field's default member initializer,
// which libclang does not expose (`left_out`). A compound assignment, an
// increment or a decrement of a narrow bit-field computes in the type its
// width promotes it to, which libclang does not expose; the arithmetic it
// would be lowered to, at the storage's type, is refused where it is
// elaborated, as such an update of any promoted type is (ARITH-013). Taking a
// bit-field's address, or binding a non-const reference to one, is ill-formed
// C++ that Clang refuses first; a `const` reference binds a temporary holding
// its value (`is_prvalue`).
namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

namespace {

std::string named(CXCursor field) {
    return "bit-field '" + take(clang_getCursorSpelling(field)) + "'";
}

// The storage of the bit-field `field` a read names, from its declared type with
// the refinement that type names, which Clang canonicalizes away: a route that
// typed the object without the unit's refinements would otherwise read a
// refined bit-field at its width.
std::expected<Type, std::string> read_storage(CXCursor field, const std::vector<Selection::Refinement>& known) {
    const CXType written = clang_getCursorType(field);
    Type declared = convert_type(written);
    auto refinements = refinements_of(field, written, known);
    if (!refinements) {
        return std::unexpected(named(field) + " has " + refinements.error().message);
    }
    declared.refinements = std::move(*refinements);
    std::expected<Type, std::string> storage = bit_field_type(field, declared);
    if (!storage) {
        return std::unexpected(storage.error() + " (SPEC.md DECLCOVER-011)");
    }
    return storage;
}

} // namespace

std::expected<Type, std::string> bit_field_type(CXCursor field, const Type& declared) {
    const int width = clang_getFieldDeclBitWidth(field);
    if (width < 0) {
        return declared;
    }
    const std::string bits = std::to_string(width) + (width == 1 ? " bit" : " bits");
    // Never one of the members `record_fields` reports, and refused should
    // one be asked of anyway.
    if (take(clang_getCursorSpelling(field)).empty()) {
        return std::unexpected("it has an unnamed bit-field of " + bits +
                               ", which C++ does not count among its members and this implementation does not model");
    }
    const std::string name = named(field);
    if (clang_getCursorKind(clang_getCursorSemanticParent(field)) == CXCursor_UnionDecl) {
        return std::unexpected(name + " is a member of a union, whose members share one storage");
    }
    if (!declared.refinements.empty()) {
        return std::unexpected(name + " is declared with the refinement '" + declared.refinements.front().name +
                               "', whose predicate is stated of its declared type rather than of its width");
    }
    if (declared.kind == TypeKind::Bool) {
        if (width != 1) {
            return std::unexpected(name + " is " + bits + " wide, wider than its type 'bool', which holds one bit");
        }
        return declared;
    }
    if (declared.kind != TypeKind::Int || declared.width == 0) {
        return std::unexpected(name + " has type '" + declared.spelling + "', which is not modeled as a bit-field");
    }
    // An unscoped enumeration without a fixed underlying type is modeled as
    // the narrowest type holding its values, and a bit-field of it at least
    // that wide holds every one of them ([class.bit]).
    if (const CXType enumeration = clang_getCanonicalType(clang_getCursorType(field));
        width > declared.width && enumeration.kind == CXType_Enum &&
        fixed_underlying_type(clang_getTypeDeclaration(enumeration)) == std::optional<bool>{false}) {
        return declared;
    }
    if (width > declared.width) {
        return std::unexpected(name + " is " + bits + " wide, wider than its type '" + declared.spelling + "' of " +
                               std::to_string(declared.width) + " bits, whose extra bits are padding");
    }
    if (width == declared.width) {
        return declared;
    }
    Type storage = declared;
    storage.bit_width = static_cast<std::uint16_t>(width);
    storage.spelling = declared.spelling + " : " + std::to_string(width);
    return storage;
}

// A member access names its member; a name a structured binding declares
// designates the member its position selects, a bit-field included (C++
// [dcl.struct.bind]), so it is that member's access.
std::optional<CXCursor> accessed_bit_field(CXCursor access) {
    const CXCursor stripped = strip_parens(access);
    std::optional<CXCursor> field;
    if (clang_getCursorKind(stripped) == CXCursor_MemberRefExpr) {
        field = clang_getCursorReferenced(stripped);
    } else if (clang_getCursorKind(stripped) == CXCursor_DeclRefExpr) {
        field = bound_member(clang_getCursorReferenced(stripped));
    }
    if (!field || clang_getCursorKind(*field) != CXCursor_FieldDecl || clang_Cursor_isBitField(*field) == 0) {
        return std::nullopt;
    }
    return field;
}

std::optional<std::string> unmodeled_bit_field_member(CXCursor field, const std::vector<Selection::Refinement>& known) {
    if (clang_Cursor_isBitField(field) == 0) {
        return std::nullopt;
    }
    if (std::expected<Type, std::string> storage = read_storage(field, known); !storage) {
        return std::move(storage.error());
    }
    return std::nullopt;
}

std::optional<std::string> unmodeled_bit_field(CXCursor access, const std::vector<Selection::Refinement>& known) {
    const std::optional<CXCursor> field = accessed_bit_field(access);
    if (!field) {
        return std::nullopt;
    }
    return unmodeled_bit_field_member(*field, known);
}

Expr widened_bit_field(Expr value, CXCursor cursor, const std::vector<Selection::Refinement>& known) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    const std::optional<CXCursor> accessed =
        kind == CXCursor_MemberRefExpr || kind == CXCursor_DeclRefExpr ? accessed_bit_field(cursor) : std::nullopt;
    if (!accessed) {
        return value;
    }
    const CXCursor field = *accessed;
    // A bit-field not modeled is named as the reason even where the route
    // refused the read for one of its own.
    const std::expected<Type, std::string> storage = read_storage(field, known);
    if (!storage) {
        return unsupported_expression(cursor, storage.error());
    }
    if (std::holds_alternative<Unsupported>(value.node)) {
        return value;
    }
    // Whatever route read it, the value must be the storage's: one at the
    // declared type would claim every value of that type.
    if (value.type.bit_width != storage->bit_width) {
        return unsupported_expression(cursor, named(field) +
                                                  " is read through storage this implementation does not model at "
                                                  "its width (SPEC.md DECLCOVER-011)");
    }
    if (storage->bit_width == 0) {
        return value;
    }
    Expr read;
    read.type = convert_type(clang_getCursorType(cursor));
    read.location = presumed_location(clang_getCursorLocation(cursor));
    read.node = Conversion{{std::move(value)}, false, false};
    return read;
}

Expr stored_in_bit_field(Expr value, const Type& place, CXCursor at) {
    if (place.bit_width == 0 || value.type.bit_width != 0 || std::holds_alternative<Unsupported>(value.node)) {
        return value;
    }
    Expr stored;
    stored.type = place;
    stored.type.refinements.clear();
    stored.location = presumed_location(clang_getCursorLocation(at));
    stored.node = Conversion{{std::move(value)}, false, true};
    return stored;
}

} // namespace cppl::clangbridge::detail
