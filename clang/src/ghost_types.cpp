#include "aggregate_values.hpp"
#include "constructors.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "defaulted_members.hpp"
#include "domains.hpp"
#include "ghost.hpp"
#include "library_functions.hpp"
#include "numeric_functions.hpp"
#include "places.hpp"
#include "sequences.hpp"
#include "sum_types.hpp"
#include "three_way.hpp"
#include "types.hpp"

#include <algorithm>
#include <array>
#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

// What a ghost may be, and what initializing one evaluates that its declaration
// does not write (SPEC.md GHOST-001). A ghost of a class is a record of values:
// it is copied and destroyed by what C++ defines member by member, and none of
// its members designates an object of the program.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::record_fields;
using bridge::take;

namespace {

// The canonical type of the object, or of each element of the array, `type` is.
CXType element_of(CXType type) {
    type = clang_getCanonicalType(type);
    for (unsigned depth = 0; type.kind == CXType_ConstantArray && depth < kMaxPlaceDepth; ++depth) {
        type = clang_getCanonicalType(clang_getArrayElementType(type));
    }
    return type;
}

// Every default member initializer an object of `type` may be initialized by,
// its members' and their members' included. What C++ leaves unused is listed as
// well, which only refuses more.
void member_initializers(CXType type, std::vector<ImpliedInitializer>& found, unsigned depth) {
    const CXType record = element_of(type);
    if (record.kind != CXType_Record || depth > kMaxPlaceDepth) {
        return;
    }
    for (const CXCursor field : record_fields(record)) {
        if (!has_default_member_initializer(field)) {
            member_initializers(clang_getCursorType(field), found, depth + 1);
            continue;
        }
        for (const CXCursor child : children_of(field)) {
            if (clang_isExpression(clang_getCursorKind(child)) != 0) {
                found.push_back(ImpliedInitializer{child, take(clang_getCursorSpelling(field))});
            }
        }
    }
}

// Whether `call` runs a constructor C++ defines member by member, so that it
// runs no code but its members' initializers.
bool constructs_memberwise(CXCursor call) {
    const CXCursor constructor = clang_getCursorReferenced(call);
    const CXType record = element_of(clang_getCursorType(call));
    if (clang_getCursorKind(constructor) != CXCursor_Constructor || record.kind != CXType_Record) {
        return false;
    }
    if (clang_CXXConstructor_isCopyConstructor(constructor) != 0 ||
        clang_CXXConstructor_isMoveConstructor(constructor) != 0) {
        return !aggregates::user_provided_copy(record).has_value();
    }
    return clang_CXXConstructor_isDefaultConstructor(constructor) != 0 && memberwise_default(record) &&
           !effectful_base_construction(record);
}

// Whether `call` observes a modeled container or a `std::array` without
// changing it or handing out what does.
bool observes_sequence(const SequenceCall& call) {
    static constexpr auto kObservers =
        std::to_array<std::string_view>({"size", "max_size", "length", "empty", "operator[]"});
    return !call.constructor && std::ranges::contains(kObservers, std::string_view(call.name));
}

} // namespace

std::optional<std::string> ghost_type_refusal(CXType type) {
    const CXType canonical = clang_getCanonicalType(type);
    if (clang_isVolatileQualifiedType(canonical) != 0) {
        return "a volatile object is read by an effect, which would not happen";
    }
    if (canonical.kind == CXType_LValueReference || canonical.kind == CXType_RValueReference) {
        return "a reference would alias an object of the program";
    }
    if (canonical.kind == CXType_Pointer) {
        return "a pointer would designate an object of the program; record the value it points to instead";
    }
    if (const auto collection = collection_type(type, 0, nullptr)) {
        return collection->kind == TypeKind::Value ? std::nullopt
                                                   : std::optional<std::string>{"its elements are not modeled values"};
    }
    const Type modeled = convert_type(type);
    if (scalar_type(modeled)) {
        return std::nullopt;
    }
    if (destroys_program_object(canonical)) {
        return "destroying it runs a destructor the program provides, whose effects would not happen (SPEC.md "
               "INTERACT-016)";
    }
    const source::RepresentationKind kind = modeled.representation.kind;
    if (source::is_sequence(kind)) {
        return kind == source::RepresentationKind::Span
                   ? "a view designates storage of the program; record its length or an element instead"
                   : "a container allocates and releases storage, which are effects; record its length or an element "
                     "instead";
    }
    if (!modeled.representation.rejection.empty()) {
        return "it is not modeled: " + modeled.representation.rejection;
    }
    if (modeled.kind != TypeKind::Value) {
        return "it is not a modeled value";
    }
    if (const std::optional<std::string> copied = aggregates::user_provided_copy(canonical)) {
        return *copied;
    }
    if (source::is_sum(kind) ||
        (kind == source::RepresentationKind::Record && modeled.representation.components.empty())) {
        return std::nullopt;
    }
    std::vector<std::vector<PlaceStep>> leaves;
    if (!aggregates::leaf_paths(modeled, {}, leaves)) {
        return "some member of it is a pointer, a container or another value that is not tracked member by member";
    }
    return std::nullopt;
}

std::vector<ImpliedInitializer> default_initializers(CXType type) {
    std::vector<ImpliedInitializer> found;
    member_initializers(type, found, 0);
    return found;
}

std::vector<ImpliedInitializer> implied_initializers(CXCursor expression) {
    const CXCursorKind kind = clang_getCursorKind(expression);
    const CXType type = clang_getCursorType(expression);
    if (kind == CXCursor_InitListExpr) {
        // A list giving every member one leaves none to its default.
        const CXType record = element_of(type);
        if (clang_getCanonicalType(type).kind == CXType_Record && !bridge::record_has_base(record) &&
            children_of(expression).size() >= record_fields(record).size()) {
            return {};
        }
        return default_initializers(type);
    }
    if (kind == CXCursor_CallExpr && constructs_memberwise(expression) &&
        clang_CXXConstructor_isDefaultConstructor(clang_getCursorReferenced(expression)) != 0) {
        return default_initializers(type);
    }
    return {};
}

bool destroys_temporary(CXCursor expression) {
    const CXCursorKind kind = clang_getCursorKind(expression);
    CXType made = clang_getCursorType(expression);
    if (kind == CXCursor_CallExpr) {
        const CXCursor callee = clang_getCursorReferenced(expression);
        if (clang_getCursorKind(callee) != CXCursor_Constructor) {
            made = clang_getCursorResultType(callee);
        }
    } else if (kind != CXCursor_InitListExpr) {
        return false;
    }
    made = clang_getCanonicalType(made);
    return made.kind == CXType_Record && destroys_program_object(made);
}

bool evaluates_silently(CXCursor call) {
    if (mathematical_intrinsic_call(call) || constructs_memberwise(call)) {
        return true;
    }
    if (const std::optional<SequenceCall> sequence = sequence_call(call)) {
        return observes_sequence(*sequence);
    }
    if (const std::optional<SumCall> sum = sum_call(call)) {
        return !is_sum_write(*sum) && !aggregates::user_provided_copy(sum->written).has_value();
    }
    const auto three_way = three_way_test(call);
    return value_call(call).has_value() || numeric_constant(call).has_value() ||
           (three_way.has_value() && three_way->has_value());
}

} // namespace cppl::clangbridge::detail
