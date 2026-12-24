#include "access.hpp"
#include "aggregate_values.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "types.hpp"
#include "written_types.hpp"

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

// Writes of part of an object a pointer parameter designates whose type states
// a refinement of it whole (SPEC.md Annex I.6, REFINEOBL-002). A pointer is no
// evidence of what it designates (REFINE-019), so nothing is supposed of the
// object; but a write through one that names the refinement is an update of a
// value of that type, and owes it of what it leaves. The object's other members
// decide that too, so each is a place formed under the capability to read it.
namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::take;

namespace {

// The value the object `level` is of holds, assembled from the dereference
// places of its leaves.
Expr assembled(const Locals& locals, const BodyLowering::ObjectLevel& level,
               const std::pair<std::size_t, std::uint32_t>& pointer, const Type& type,
               const std::vector<PlaceStep>& path, CXCursor at) {
    const std::string spelled = take(clang_getCursorSpelling(level.declaration));
    if (!aggregates::structural(type) || path.size() >= kMaxPlaceDepth) {
        return unsupported_expression(at, "what '" + spelled + "' designates has type '" + type.spelling +
                                              "', which is not followed by members");
    }
    const bool array = type.representation.kind != source::RepresentationKind::Record;
    Aggregate value;
    for (std::size_t member = 0; member < type.projections.size(); ++member) {
        std::vector<PlaceStep> reached = path;
        reached.push_back(
            PlaceStep{array ? PlaceStep::Kind::Element : PlaceStep::Kind::Field, static_cast<std::uint32_t>(member)});
        const Type& member_type = type.projections[member];
        if (member_type.kind == TypeKind::Value) {
            Expr nested = assembled(locals, level, pointer, member_type, reached, at);
            if (std::holds_alternative<Unsupported>(nested.node)) {
                return nested;
            }
            value.operands.push_back(std::move(nested));
            continue;
        }
        const std::optional<std::size_t> leaf = find_deref(locals, pointer.first, pointer.second, reached, level.terms);
        if (!leaf || !same_modeled_value(member_type, locals[*leaf].type)) {
            return unsupported_expression(at, "member '" + type.representation.components[member].name + "' of what '" +
                                                  spelled + "' designates is not a place this body formed");
        }
        value.operands.push_back(read_place(locals, *leaf, at));
    }
    Expr whole;
    whole.type = type;
    whole.location = presumed_location(clang_getCursorLocation(at));
    whole.node = std::move(value);
    return whole;
}

} // namespace

Expr BodyLowering::pointee_at(const Locals& locals, const ObjectLevel& level, CXCursor at) {
    if (!level.pointee.has_value()) {
        return unsupported_expression(at, "no pointer designates the object '" +
                                              aggregates::spelled_access(level.declaration, level.path) + "'");
    }
    return assembled(locals, level, *level.pointee, level.type, level.path, at);
}

// The type of what `pointer` designates, as it is written where a refinement of
// it could be named. In a unit that declares none its canonical type is all it
// is.
std::expected<CXType, std::string> BodyLowering::pointee_type(CXCursor pointer) const {
    const CXType declared = clang_getCursorType(pointer);
    if (const CXType written = written_pointee(declared); written.kind != CXType_Invalid) {
        return written;
    }
    if (refinements != nullptr && !refinements->empty()) {
        return std::unexpected(unfollowed_spelling(declared));
    }
    return clang_getPointeeType(clang_getCanonicalType(declared));
}

// The type of the object `pointer` designates, with the refinements it is
// written with, where one states a refinement of a whole object.
std::expected<std::optional<Type>, std::string> BodyLowering::refined_pointee(CXCursor pointer) const {
    if (refinements == nullptr) {
        return std::optional<Type>{};
    }
    const std::expected<CXType, std::string> pointee = pointee_type(pointer);
    if (!pointee) {
        return std::unexpected(pointee.error());
    }
    Type object = convert_type(*pointee, 0, ReferenceModel::Opaque, refinements);
    auto stated = refinements_of(pointer, *pointee, *refinements);
    if (!stated) {
        return std::unexpected("the pointee of '" + take(clang_getCursorSpelling(pointer)) + "' has " +
                               stated.error().message);
    }
    object.refinements = std::move(*stated);
    return refines_an_object(object) ? std::optional<Type>{std::move(object)} : std::optional<Type>{};
}

// The object `pointer` designates owes its refinements of what a write of part
// of it leaves from here on.
bool BodyLowering::register_refined_pointee(CXCursor pointer) {
    auto object = refined_pointee(pointer);
    if (!object) {
        rejection = std::move(object.error());
        return false;
    }
    const bool known = std::ranges::any_of(refined_objects, [&](const RefinedObject& candidate) {
        return candidate.pointee && clang_equalCursors(candidate.declaration, pointer) != 0;
    });
    if (object->has_value() && !known) {
        refined_objects.push_back(RefinedObject{pointer, std::move(**object), true});
    }
    return true;
}

// Forms the places of the outermost object stating a refinement of it whole
// that the write `access` lies in: what the write leaves in them is what the
// refinement is owed of, with the bounds and the capability reading them owes.
// `indices` are what the place written is selected at.
bool BodyLowering::form_refined_pointee(const ResolvedAccess& access, const std::vector<Expr>& terms, std::size_t root,
                                        std::uint32_t version, const std::vector<Expr>& indices, Locals& state) {
    const auto object = refined_pointee(access.declaration);
    if (!register_refined_pointee(access.declaration)) {
        return false;
    }
    if (!object || !object->has_value()) {
        return true;
    }
    const std::string designated =
        "'" + take(clang_getCursorSpelling(access.declaration)) + "' designates an object of type '" +
        take(clang_getTypeSpelling(pointee_type(access.declaration).value_or(CXType{CXType_Invalid, {}}))) +
        "', which states a refinement of a whole object";
    const Type* level = &**object;
    std::size_t into = access.indexes_region ? 1 : 0;
    for (; into < access.path.size() && level->refinements.empty(); ++into) {
        const PlaceStep& step = access.path[into];
        const std::size_t component = step.kind == PlaceStep::Kind::SymbolicElement ? 0 : step.index;
        if (level->kind != TypeKind::Value || component >= level->projections.size()) {
            rejection = designated + "; the part of it written here has no place in that object";
            return false;
        }
        level = &level->projections[component];
    }
    // No object the write lies inside states one, and the place written is
    // charged its own.
    if (into == access.path.size()) {
        return true;
    }
    const auto inside = access.path.begin() + static_cast<std::ptrdiff_t>(into);
    const std::vector<PlaceStep> prefix(access.path.begin(), inside);
    std::vector<std::vector<PlaceStep>> leaves;
    if (std::any_of(inside, access.path.end(),
                    [](const PlaceStep& step) { return step.kind == PlaceStep::Kind::SymbolicElement; }) ||
        !aggregates::leaf_paths(*level, prefix, leaves)) {
        rejection = designated + "; writing an element of it selected at a term, or part of one whose members are not "
                                 "all modeled, is not modeled, since the refinement could not be owed of what the "
                                 "write leaves";
        return false;
    }
    if (!reach_pointee(state, access, Capability::Kind::Readable, terms)) {
        rejection = designated +
                    "; a write of part of it owes that of all it leaves, the members not written "
                    "included: " +
                    rejection;
        return false;
    }
    for (std::vector<PlaceStep>& leaf : leaves) {
        if (leaf == access.path || find_deref(state, root, version, leaf, indices).has_value()) {
            continue;
        }
        Local entry;
        entry.declaration = access.declaration;
        entry.version = next_version++;
        entry.type = walk_components(*level, {leaf.begin() + static_cast<std::ptrdiff_t>(into), leaf.end()});
        entry.path = std::move(leaf);
        entry.pointer = root;
        entry.pointer_version = version;
        entry.refinement_owed = entry.version;
        entry.spelling = "*" + take(clang_getCursorSpelling(access.declaration));
        entry.symbolic = !indices.empty();
        entry.index_value = indices;
        state.push_back(std::move(entry));
    }
    return true;
}

} // namespace cppl::clangbridge::detail
