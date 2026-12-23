#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// The places a body reads and writes, and the local references and pointers
// that designate them (SPEC.md 32.10, MEM-049, MEM-055).
//
// A local reference or pointer is a pointer of the program, not an object: it
// has no storage the program acquires, because nothing the lowering admits
// takes its address. Binding a reference, or initializing or assigning a
// pointer, copies the pointer of what it designates, or makes it null. The
// lowering follows which object each one designates, so an access through it
// is made at the version that object's contents hold; where it designates no
// live object the access is made all the same, and the certificate checker
// refuses it. Where routes meet, a pointer designates one object, or is null,
// on every route, or the body is refused.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

constexpr unsigned kMaxNesting = 256;

constexpr std::string_view kCorrespondence = "MEM-047";
constexpr std::string_view kUnmodeled = "MEM-052";
constexpr std::string_view kPointers = "MEM-055";

std::vector<CXCursor> operands_of(CXCursor expression) {
    std::vector<CXCursor> found;
    for (const CXCursor child : children_of(expression)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            found.push_back(child);
        }
    }
    return found;
}

CXCursor without_parentheses(CXCursor expression) {
    CXCursor inner = expression;
    while (clang_getCursorKind(inner) == CXCursor_ParenExpr && operands_of(inner).size() == 1) {
        inner = operands_of(inner).front();
    }
    return inner;
}

CXType unqualified(CXType type) {
    return clang_getUnqualifiedType(clang_getCanonicalType(type));
}

// Whether `added` is `type` with qualifiers added, and not `type` itself: a
// qualification adjustment, which no read and no temporary makes.
bool adds_qualifiers(CXType added, CXType type) {
    const CXType to = clang_getCanonicalType(added);
    const CXType from = clang_getCanonicalType(type);
    return clang_equalTypes(unqualified(to), unqualified(from)) != 0 && clang_equalTypes(to, from) == 0 &&
           (clang_isConstQualifiedType(from) == 0 || clang_isConstQualifiedType(to) != 0);
}

// The scalar a pointer type points to, where the program models it.
std::expected<kernel::IntType, std::string> pointee_scalar(CXType type) {
    const CXType canonical = clang_getCanonicalType(type);
    if (canonical.kind != CXType_Pointer) {
        return std::unexpected("a value of type '" + take(clang_getTypeSpelling(type)) + "'");
    }
    return resource_scalar(clang_getPointeeType(canonical));
}

} // namespace

// The place an lvalue designates: a named object of this function, the
// referent of a local reference, or `*p` for a local pointer `p`
// (MEM-049, MEM-055).
ResourceLowering::Lowered<ResourceLowering::Place> ResourceLowering::place_of(CXCursor expression, unsigned depth) {
    if (depth > kMaxNesting) {
        return std::unexpected(resource_refusal(expression, std::string(kUnmodeled),
                                                "an expression nested more deeply than the lowering follows"));
    }
    const CXCursor designated = without_parentheses(expression);
    const CXCursorKind kind = clang_getCursorKind(designated);
    if (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(designated) == CXUnaryOperator_Deref) {
        const std::vector<CXCursor> operands = operands_of(designated);
        if (operands.size() != 1) {
            return std::unexpected(resource_refusal(designated, std::string(kCorrespondence),
                                                    "the operand of this '*' could not be resolved"));
        }
        auto pointer = pointer_value(operands.front(), depth + 1);
        if (!pointer) {
            return std::unexpected(pointer.error());
        }
        if (!pointer->pointer.has_value()) {
            return std::unexpected(resource_refusal(designated, std::string(kPointers),
                                                    "'*' of a null pointer constant is not modeled by the resource "
                                                    "program"));
        }
        if (pointer->layout.has_value()) {
            return std::unexpected(resource_class_unmodeled(
                designated, "a class object used other than by a member access, a reference, '&', a copy or an "
                            "assignment is not modeled by the resource program"));
        }
        return place_through(*pointer->pointer, pointer->region, pointer->type, pointer->element);
    }
    if (kind == CXCursor_ArraySubscriptExpr) {
        return subscript_place(designated, depth + 1);
    }
    if (kind == CXCursor_MemberRefExpr) {
        return member_place(designated, depth + 1); // MEM-066
    }
    if (kind != CXCursor_DeclRefExpr) {
        return std::unexpected(resource_refusal(designated, std::string(kUnmodeled),
                                                "an object designated by a " + resource_kind_name(designated) +
                                                    " is not modeled by the resource program yet"));
    }
    Live* live = find_live(clang_getCursorReferenced(designated));
    if (live == nullptr) {
        return std::unexpected(resource_refusal(designated, std::string(kUnmodeled),
                                                "'" + take(clang_getCursorSpelling(designated)) +
                                                    "' is not an automatic object of this function, which the "
                                                    "resource program does not model yet"));
    }
    if (live->layout.has_value()) {
        return std::unexpected(resource_class_unmodeled(
            designated, "class object '" + live->object.name +
                            "' used other than by a member access, a reference, '&', a copy or an assignment is not "
                            "modeled by the resource program"));
    }
    switch (live->naming) {
        case Naming::Object:
            if (!live->object.runs.empty()) {
                return std::unexpected(resource_refusal(designated, "MEM-057",
                                                        "array '" + live->object.name +
                                                            "' is used other than by its conversion to a pointer, "
                                                            "which the resource program does not model"));
            }
            return Place{live->object.pointer, live->object.region, live, live->type};
        case Naming::Reference:
            return place_through(live->alias, live->designates, live->type, live->element);
        case Naming::Pointer:
            break;
    }
    return std::unexpected(resource_refusal(designated, std::string(kPointers),
                                            "pointer '" + live->object.name +
                                                "' is used other than by '*', '&' of what it designates, or being "
                                                "assigned a pointer, which the resource program does not model yet"));
}

// The place reached through `pointer`: the live object of `region`, if one
// is live on this path.
ResourceLowering::Place ResourceLowering::place_through(resource::PointerVar pointer,
                                                        std::optional<resource::RegionVar> region,
                                                        const kernel::IntType& type,
                                                        std::optional<kernel::Term> element) {
    Place place{pointer, region, nullptr, type, std::move(element)};
    if (!region.has_value()) {
        return place;
    }
    for (Live& live : state_.live) {
        if (live.naming == Naming::Object && live.object.region == *region) {
            place.object = &live;
        }
    }
    if (Live* dynamic = find_dynamic(*region); dynamic != nullptr) {
        place.object = dynamic;
    }
    return place;
}

// `&` of, or a reference bound to, an lvalue designated through a pointer or
// a reference -- `*p`, `E1[E2]`, a reference's name -- makes no access, yet
// C++ gives it a result only where the pointer designates an object
// ([expr.unary.op], [basic.compound]; CWG 232 is unresolved), not where it is
// null, invalid or one past the end. A `Member` of the whole element owes
// that: a chunk the function holds of the pointer's region and generation,
// and a whole element at its offset within its object (MEM-055). A named
// object of the function, or a member `Member` already reached, owes nothing
// more.
void ResourceLowering::owe_designated(const Place& place, CXCursor designated, CXCursor at) {
    const CXCursor named = without_parentheses(designated);
    const CXCursorKind kind = clang_getCursorKind(named);
    if (place.member || kind == CXCursor_MemberRefExpr) {
        return;
    }
    if (kind == CXCursor_DeclRefExpr) {
        const Live* live = find_live(clang_getCursorReferenced(named));
        if (live != nullptr && live->naming == Naming::Object) {
            return;
        }
    }
    emit(resource::Member{resource::PointerVar{program_.pointers++}, place.pointer, 0, 1, 1}, at);
}

// A read of a place's whole value: a fresh value, named nowhere else, of the
// version its object's contents hold. Through a pointer that designates no
// live object the read is made at a version nothing holds, and the checker
// refuses it (MEM-049, MEM-055; MEM-013).
ResourceLowering::Lowered<ResourceLowering::Value> ResourceLowering::read_place(const Place& place, CXCursor at) {
    if (place.object != nullptr && !place.object->object.runs.empty()) {
        return read_element(place, at);
    }
    const kernel::IntType type = place.type;
    const resource::LogicalVar target = fresh_logical(type);
    const resource::LogicalVar saved = fresh_logical(type);
    const resource::Version version = place.object != nullptr ? place.object->object.version : fresh_version();
    const std::uint32_t leaves = place.object != nullptr ? place.object->object.leaves : 1;
    emit(resource::Read{target, saved, place.pointer, leaves, version}, at);
    return Value{kernel::Term::variable(kernel::VarIndex{target.value}), type};
}

// A write of a place's whole value: its object's contents get a fresh
// version, and its object is initialized (MEM-049, MEM-055). The value
// written, where given, names the contents of a scalar automatic object, and
// of a scalar member of an automatic class object (MEM-062).
ResourceLowering::Done ResourceLowering::write_place(const Place& place, CXCursor at,
                                                     const std::optional<Value>& value) {
    if (place.object != nullptr && !place.object->object.runs.empty()) {
        return write_element(place, at, value);
    }
    const resource::Version written = fresh_version();
    const std::uint32_t leaves = place.object != nullptr ? place.object->object.leaves : 1;
    if (value.has_value() && place.object != nullptr && leaves == 1 &&
        place.object->storage == resource::StorageKind::Automatic) {
        name_contents(written, place.type, value, at);
    }
    emit(resource::Write{place.pointer, leaves, written}, at);
    if (place.object != nullptr) {
        place.object->object.version = written;
        place.object->object.state = resource::ObjectState::Initialized;
    }
    return {};
}

// A pointer's value: a local pointer's, `&` of a place, `nullptr`, or one of
// them with qualifiers added to what it points to (MEM-055).
ResourceLowering::Lowered<ResourceLowering::PointerValue> ResourceLowering::pointer_value(CXCursor expression,
                                                                                          unsigned depth) {
    if (depth > kMaxNesting) {
        return std::unexpected(resource_refusal(expression, std::string(kUnmodeled),
                                                "an expression nested more deeply than the lowering follows"));
    }
    const CXCursor value = without_parentheses(expression);
    const CXCursorKind kind = clang_getCursorKind(value);
    if (kind == CXCursor_CXXNewExpr) {
        return std::unexpected(resource_misplaced_new(value));
    }
    if (resource_names_class(clang_getCursorType(value))) {
        return object_pointer(value, depth + 1); // MEM-066
    }
    const std::vector<CXCursor> operands = operands_of(value);
    const auto pointee = pointee_scalar(clang_getCursorType(value));
    if (!pointee) {
        return std::unexpected(
            resource_refusal(value, std::string(kPointers),
                             "a pointer to " + pointee.error() + " is not modeled by the resource program yet"));
    }
    if (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(value) == CXUnaryOperator_AddrOf &&
        operands.size() == 1) {
        auto place = place_of(operands.front(), depth + 1);
        if (!place) {
            return std::unexpected(place.error());
        }
        if (!(place->type == *pointee)) {
            return std::unexpected(resource_refusal(value, std::string(kCorrespondence),
                                                    "the object '&' designates here is not of the type it points to"));
        }
        owe_designated(*place, operands.front(), value);
        return PointerValue{place->pointer, place->region, *pointee, place->element};
    }
    if (kind == CXCursor_DeclRefExpr) {
        const Live* live = find_live(clang_getCursorReferenced(value));
        if (live == nullptr || live->naming != Naming::Pointer) {
            return std::unexpected(resource_refusal(value, std::string(kUnmodeled),
                                                    "'" + take(clang_getCursorSpelling(value)) +
                                                        "' is not a local pointer of this function, which the "
                                                        "resource program does not model yet"));
        }
        return PointerValue{live->alias, live->designates, live->type, live->element};
    }
    // An implicit operation libclang does not name: the read of a local
    // pointer, a conversion adding qualifiers to what a pointer points to, or
    // `nullptr` converted to a pointer. Any other is refused where it stands.
    if (const std::optional<CXCursor> converted = bridge::implicit_operand(value)) {
        const CXCursor operand = without_parentheses(*converted);
        if (clang_getCursorKind(operand) == CXCursor_CXXNullPtrLiteralExpr) {
            return PointerValue{std::nullopt, std::nullopt, *pointee};
        }
        const CXType from = clang_getCanonicalType(clang_getCursorType(operand));
        const CXType to = clang_getCanonicalType(clang_getCursorType(value));
        if (from.kind == CXType_ConstantArray || from.kind == CXType_IncompleteArray ||
            from.kind == CXType_VariableArray) {
            if (clang_getCursorKind(operand) == CXCursor_MemberRefExpr) {
                return member_array(operand, depth + 1); // MEM-066
            }
            return decayed_pointer(operand);
        }
        if (from.kind == CXType_Pointer) {
            const CXType from_pointee = clang_getPointeeType(from);
            const CXType to_pointee = clang_getPointeeType(to);
            if (clang_equalTypes(from_pointee, to_pointee) != 0 || adds_qualifiers(to_pointee, from_pointee)) {
                return pointer_value(operand, depth + 1);
            }
        }
        if (from.kind == CXType_Int || from.kind == CXType_Long || from.kind == CXType_LongLong ||
            from.kind == CXType_NullPtr || clang_getCursorKind(operand) == CXCursor_GNUNullExpr) {
            return std::unexpected(resource_refusal(value, std::string(kPointers),
                                                    "a null pointer constant other than 'nullptr' is not modeled by "
                                                    "the resource program yet"));
        }
        return std::unexpected(resource_refusal(value, std::string(kPointers),
                                                "an implicit conversion to a pointer from a value of type '" +
                                                    take(clang_getTypeSpelling(from)) +
                                                    "' is not modeled by the resource program yet"));
    }
    if (kind == CXCursor_BinaryOperator && (clang_getCursorBinaryOperatorKind(value) == CXBinaryOperator_Add ||
                                            clang_getCursorBinaryOperatorKind(value) == CXBinaryOperator_Sub)) {
        return offset_pointer(value, depth + 1);
    }
    if (kind == CXCursor_BinaryOperator || kind == CXCursor_CompoundAssignOperator ||
        (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(value) != CXUnaryOperator_AddrOf)) {
        return std::unexpected(resource_refusal(value, std::string(kPointers),
                                                "pointer arithmetic is not modeled by the resource program yet"));
    }
    return std::unexpected(resource_refusal(value, std::string(kPointers),
                                            "a pointer given by a " + resource_kind_name(value) +
                                                " is not modeled by the resource program yet"));
}

// A local reference to a scalar, or a local pointer to one: a pointer of the
// program bound where it is declared, to what its initializer designates
// (MEM-055). It is in scope from here on; its initializer is lowered first,
// so a use of it there is refused.
ResourceLowering::Done ResourceLowering::lower_alias(CXCursor variable, const std::string& name,
                                                     std::vector<CXCursor> initializer) {
    const CXType declared = clang_getCanonicalType(clang_getCursorType(variable));
    const bool reference = declared.kind == CXType_LValueReference;
    const std::string noun = reference ? "reference" : "pointer";
    const auto designated = resource_scalar(clang_getPointeeType(declared));
    if (!designated) {
        return std::unexpected(resource_refusal(variable, std::string(kPointers),
                                                "local '" + name + "' is a " + noun + " to " + designated.error() +
                                                    ", which the resource program does not model yet"));
    }
    // A braced initializer of a reference or a pointer holds its one value;
    // an empty one value-initializes a pointer, which makes it null
    // (C++ [dcl.init.list]).
    bool null = false;
    if (initializer.size() == 1 && clang_getCursorKind(initializer.front()) == CXCursor_InitListExpr) {
        std::vector<CXCursor> elements;
        for (const CXCursor child : children_of(initializer.front())) {
            if (clang_isExpression(clang_getCursorKind(child)) != 0) {
                elements.push_back(child);
            }
        }
        null = elements.empty() && !reference;
        initializer = std::move(elements);
    }
    if (initializer.empty() && !null) {
        return std::unexpected(resource_refusal(
            variable, std::string(kPointers),
            "local " + noun + " '" + name + "' with no initializer is not modeled by the resource program yet"));
    }
    if (initializer.size() > 1) {
        return std::unexpected(resource_refusal(variable, std::string(kCorrespondence),
                                                "the initializer of local '" + name + "' could not be resolved"));
    }

    Live live;
    live.declaration = variable;
    live.type = *designated;
    live.naming = reference ? Naming::Reference : Naming::Pointer;
    live.object.name = name;
    live.alias = resource::PointerVar{program_.pointers++};
    if (null) {
        emit(resource::Null{live.alias}, variable);
    } else if (reference) {
        // A reference binds directly to an lvalue of its referent's type,
        // with at most qualifiers added; one that would bind to a temporary
        // or a conversion is refused (C++ [dcl.init.ref]).
        CXCursor bound = without_parentheses(initializer.front());
        if (clang_getCursorKind(bound) == CXCursor_UnexposedExpr) {
            const std::optional<CXCursor> inner = bridge::implicit_operand(bound);
            if (!inner.has_value() ||
                !adds_qualifiers(clang_getCursorType(bound), clang_getCursorType(without_parentheses(*inner)))) {
                return std::unexpected(resource_refusal(bound, std::string(kPointers),
                                                        "reference '" + name +
                                                            "' bound to anything but an object of its type is not "
                                                            "modeled by the resource program yet"));
            }
            bound = *inner;
        }
        auto place = place_of(bound, 0);
        if (!place) {
            return std::unexpected(place.error());
        }
        // Copying a null or stale pointer is not evidence that a C++ reference
        // may bind to its referent. The referenced object's lifetime must
        // already have begun, even when the reference is never read later.
        if (place->object == nullptr || place->object->object.state == resource::ObjectState::Absent) {
            return std::unexpected(
                resource_refusal(bound, std::string(kPointers), "a reference must bind to a live scalar object"));
        }
        // No operation owes that an element bound to exists, which C++
        // requires of the binding itself ([dcl.ref]): such a binding is
        // refused (MEM-057).
        // A scalar member is reached by `Member`, which owes its object
        // (MEM-066).
        if (!place->member && (place->element.has_value() || !place->object->object.runs.empty())) {
            return std::unexpected(resource_refusal(bound, "MEM-057",
                                                    "reference '" + name +
                                                        "' bound to an element of an array is not modeled by the "
                                                        "resource program"));
        }
        if (!(place->type == *designated)) {
            return std::unexpected(
                resource_refusal(variable, std::string(kCorrespondence),
                                 "the object reference '" + name + "' is bound to is not of its type"));
        }
        owe_designated(*place, bound, variable);
        emit(resource::Copy{live.alias, place->pointer}, variable);
        live.designates = place->region;
        live.element = place->element;
    } else if (const auto created = resource_allocation(initializer.front())) {
        // `T* p = new T...` (MEM-056).
        auto region = lower_new(*created, live.alias, live.type, variable);
        if (!region) {
            return std::unexpected(std::move(region.error()));
        }
        live.designates = *region;
    } else {
        auto value = pointer_value(initializer.front(), 0);
        if (!value) {
            return std::unexpected(value.error());
        }
        if (value->pointer.has_value()) {
            emit(resource::Copy{live.alias, *value->pointer}, variable);
        } else {
            emit(resource::Null{live.alias}, variable);
        }
        live.designates = value->region;
        live.element = value->element;
    }
    state_.live.push_back(std::move(live));
    return {};
}

// `p = q`, `p = &x` or `p = nullptr` at the top of a full-expression: the
// pointer gets the value's pointer and designates what it does (MEM-055).
ResourceLowering::Done ResourceLowering::assign_pointer(CXCursor left, CXCursor right, CXCursor at) {
    const CXCursor named = without_parentheses(left);
    Live* live =
        clang_getCursorKind(named) == CXCursor_DeclRefExpr ? find_live(clang_getCursorReferenced(named)) : nullptr;
    if (live == nullptr || live->naming != Naming::Pointer) {
        return std::unexpected(resource_refusal(named, std::string(kPointers),
                                                "a pointer that is not a local pointer of this function is not "
                                                "modeled by the resource program yet"));
    }
    // `p = new T...` (MEM-056).
    if (const auto created = resource_allocation(right)) {
        return assign_new(clang_getCursorReferenced(named), *created, at);
    }
    auto value = pointer_value(right, 0);
    if (!value) {
        return std::unexpected(value.error());
    }
    if (!(value->type == live->type) || value->layout != live->layout) {
        return std::unexpected(
            resource_refusal(at, std::string(kCorrespondence),
                             "the pointer assigned to '" + live->object.name + "' does not point to its type"));
    }
    forget_guarded(live->alias);
    if (value->pointer.has_value()) {
        emit(resource::Copy{live->alias, *value->pointer}, at);
    } else {
        emit(resource::Null{live->alias}, at);
    }
    // `emit` does not move what is live, so `live` still names it.
    live->designates = value->region;
    live->element = value->element;
    return {};
}

// Where routes meet: each pointer designates the same object, or is null, on
// every route that arrives, so an access after the meeting is made at one
// object's version. A pointer that does not is refused, never merged
// (MEM-050, MEM-055).
ResourceLowering::Done ResourceLowering::agree(const PathState& arriving, const PathState& target, CXCursor at) const {
    if (arriving.live.size() < target.live.size()) {
        return std::unexpected(resource_refusal(at, std::string(kCorrespondence),
                                                "the objects live where routes meet here could not be matched"));
    }
    for (std::size_t index = 0; index < target.live.size(); ++index) {
        const Live& here = arriving.live[index];
        const Live& there = target.live[index];
        if (clang_equalCursors(here.declaration, there.declaration) == 0) {
            return std::unexpected(resource_refusal(at, std::string(kCorrespondence),
                                                    "the objects live where routes meet here could not be matched"));
        }
        if (there.naming != Naming::Object && here.designates != there.designates &&
            !stale_alike(arriving, here, target, there)) {
            return std::unexpected(resource_refusal(at, std::string(kPointers),
                                                    "pointer '" + there.object.name +
                                                        "' designates different objects, or is null on some routes "
                                                        "only, where routes meet here, which the resource program "
                                                        "does not model yet"));
        }
        if (there.naming != Naming::Object && here.element != there.element) {
            return std::unexpected(resource_refusal(at, "MEM-057",
                                                    "pointer '" + there.object.name +
                                                        "' designates different elements on different routes where "
                                                        "routes meet here, which the resource program does not model"));
        }
    }
    return agree_dynamic(arriving, target, at);
}

} // namespace cppl::clangbridge::detail
