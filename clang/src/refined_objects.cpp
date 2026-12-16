#include "aggregate_values.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refinements.hpp"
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
using bridge::record_fields;
using bridge::take;

// Whether `type` states a refinement over an object rather than over one
// scalar: its own, where it is a record or an array, or that of a member or an
// element that is one. Past the depth places are tracked to, the answer is yes.
bool refines_an_object(const Type& type, unsigned depth) {
    if (type.kind != TypeKind::Value) {
        return false;
    }
    if (!type.refinements.empty() || depth > kMaxPlaceDepth) {
        return true;
    }
    return std::ranges::any_of(type.projections,
                               [depth](const Type& component) { return refines_an_object(component, depth + 1); });
}

// The implicit object as its leaves are numbered: one component per member of
// its own class, the class's bases holding no storage (`base_storage` in
// signature.cpp), each at its declared type with the refinements it is written
// with.
std::expected<Type, std::string> receiver_object(CXCursor record, const std::vector<Selection::Refinement>* known) {
    Type object;
    object.kind = TypeKind::Value;
    object.spelling = take(clang_getTypeSpelling(clang_getCursorType(record)));
    for (const CXCursor field : record_fields(clang_getCanonicalType(clang_getCursorType(record)))) {
        const CXType written = clang_getCursorType(field);
        Type member = convert_type(written, 0, ReferenceModel::Opaque, known);
        if (known != nullptr) {
            auto declared = refinements_of(field, written, *known);
            if (!declared) {
                return std::unexpected("member '" + take(clang_getCursorSpelling(field)) + "' has " +
                                       declared.error().message);
            }
            member.refinements = std::move(*declared);
        }
        object.projections.push_back(std::move(member));
    }
    return object;
}

namespace {

// The member of `receiver` at `path`, of type `type`, assembled from the
// parameters its leaves are, or nothing where one of them is not a leaf.
std::optional<Expr> assembled_member(const Receiver& receiver, const Type& type, const std::vector<PlaceStep>& path,
                                     const source::SourceLocation& location) {
    if (!aggregates::structural(type) || path.size() >= kMaxPlaceDepth ||
        type.representation.components.size() != type.projections.size()) {
        return std::nullopt;
    }
    const bool array = type.representation.kind != source::RepresentationKind::Record;
    Aggregate assembled;
    for (std::size_t member = 0; member < type.representation.components.size(); ++member) {
        std::vector<PlaceStep> reached = path;
        reached.push_back(
            PlaceStep{array ? PlaceStep::Kind::Element : PlaceStep::Kind::Field, static_cast<std::uint32_t>(member)});
        const Type& member_type = type.projections[member];
        if (member_type.kind == TypeKind::Value) {
            std::optional<Expr> nested = assembled_member(receiver, member_type, reached, location);
            if (!nested.has_value()) {
                return std::nullopt;
            }
            assembled.operands.push_back(std::move(*nested));
            continue;
        }
        const std::optional<std::size_t> leaf = receiver.leaf_at(reached);
        if (!leaf.has_value()) {
            return std::nullopt;
        }
        Expr read;
        read.type = receiver.leaves[*leaf].type;
        read.location = location;
        read.node = ParameterRef{static_cast<std::uint32_t>(*leaf), receiver.leaves[*leaf].spelling};
        assembled.operands.push_back(std::move(read));
    }
    Expr expr;
    expr.type = type;
    expr.location = location;
    expr.node = std::move(assembled);
    return expr;
}

// Each member at or below `path` whose type states a refinement of the whole,
// the outermost of each nest: membership of it states its members' too.
std::expected<void, std::string> collect_premises(const Receiver& receiver, const Type& type,
                                                  const std::vector<PlaceStep>& path,
                                                  const source::SourceLocation& location, std::vector<Expr>& premises) {
    if (type.kind != TypeKind::Value)
        return {};
    if (path.size() >= kMaxPlaceDepth) {
        if (refines_an_object(type))
            return std::unexpected("a receiver member's refinement exceeds the tracked place depth");
        return {};
    }
    if (!path.empty() && !type.refinements.empty()) {
        auto assembled = assembled_member(receiver, type, path, location);
        if (!assembled)
            return std::unexpected("the receiver member of type '" + type.spelling +
                                   "' has no complete modeled value for its refinement");
        premises.push_back(std::move(*assembled));
        return {};
    }
    const bool array = !path.empty() && type.representation.kind != source::RepresentationKind::Record;
    for (std::size_t member = 0; member < type.projections.size(); ++member) {
        std::vector<PlaceStep> reached = path;
        reached.push_back(
            PlaceStep{array ? PlaceStep::Kind::Element : PlaceStep::Kind::Field, static_cast<std::uint32_t>(member)});
        if (auto collected = collect_premises(receiver, type.projections[member], reached, location, premises);
            !collected)
            return collected;
    }
    return {};
}

// The refinement a type is written as, or its own spelling where it has none.
std::string written_name(const Type& type) {
    return type.refinements.empty() ? type.spelling : type.refinements.front().name;
}

// A scalar leaf of an object tracked member by member: storage a write gives a
// version, rather than a reference, a binder, a pointee or a flag.
bool object_leaf(const Local& entry) {
    return !entry.is_deref() && !entry.referent.has_value() && !entry.binder.has_value() &&
           !entry.tracks_initialization && !entry.path.empty();
}

} // namespace

// The members of the implicit object whose type states a refinement of the
// whole, each assembled from the parameters its leaves are: what its contract
// states of them (ast.hpp, `Function::object_premises`). One with a leaf that
// is not a parameter cannot be stated, and nothing is supposed of it.
std::expected<std::vector<Expr>, std::string> receiver_premises(const Receiver& receiver,
                                                                const std::vector<Selection::Refinement>* known,
                                                                CXCursor at) {
    std::expected<Type, std::string> object = receiver_object(receiver.record, known);
    if (!object) {
        return std::unexpected(std::move(object.error()));
    }
    std::vector<Expr> premises;
    if (auto collected =
            collect_premises(receiver, *object, {}, presumed_location(clang_getCursorLocation(at)), premises);
        !collected)
        return std::unexpected(collected.error());
    return premises;
}

// A local or a by-value parameter of such a type is tracked one place per
// scalar leaf, and its refinement relates the leaves: a write to one of them
// is an update of the object, which C++L charges the object's refinement of
// the value the update leaves (SPEC.md Annex I.6, REFINEOBL-002, REFINE-055).
// Nothing is supposed of the object from it: a read of a leaf is the value its
// version holds, and the refinement stands as a fact only where a contract or
// a callee's result supplies it.
void BodyLowering::register_refined_object(CXCursor declaration, Type type) {
    if (!refines_an_object(type)) {
        return;
    }
    const bool known = std::ranges::any_of(refined_objects, [&](const RefinedObject& object) {
        return clang_equalCursors(object.declaration, declaration) != 0;
    });
    if (!known) {
        refined_objects.push_back(RefinedObject{declaration, std::move(type)});
    }
}

// Each object, or member of one at some depth, whose type states a refinement
// and which a leaf at a version not yet owed lies inside: the object as a
// whole, a member that is a refined record, each once.
std::expected<std::vector<BodyLowering::ObjectLevel>, std::string> BodyLowering::unowed_objects(
    const Locals& locals) const {
    std::vector<ObjectLevel> levels;
    if (refined_objects.empty()) {
        return levels;
    }
    for (const Local& entry : locals) {
        if (!object_leaf(entry) || entry.refinement_owed == entry.version) {
            continue;
        }
        const auto object = std::ranges::find_if(refined_objects, [&](const RefinedObject& candidate) {
            return clang_equalCursors(candidate.declaration, entry.declaration) != 0;
        });
        if (object == refined_objects.end()) {
            continue;
        }
        const Type* level = &object->type;
        std::vector<PlaceStep> prefix;
        for (const PlaceStep& step : entry.path) {
            const bool listed = std::ranges::any_of(levels, [&](const ObjectLevel& known) {
                return clang_equalCursors(known.declaration, entry.declaration) != 0 && known.path == prefix;
            });
            if (!level->refinements.empty() && !listed) {
                levels.push_back(ObjectLevel{entry.declaration, prefix, *level});
            }
            if (level->kind != TypeKind::Value || step.kind == PlaceStep::Kind::SymbolicElement ||
                step.index >= level->projections.size()) {
                return std::unexpected("a written leaf of a refined object has no exact projection path: '" +
                                       entry.spelling + "'");
            }
            level = &level->projections[step.index];
            prefix.push_back(step);
        }
    }
    return levels;
}

// `rest` in the state `locals` leaves, where every object a write left at a
// version its refinement was not owed of owes it, at `at`, of the value its
// leaves then assemble: the binding at the object's type is that refinement's
// crossing, as a declaration's is. An object this body cannot state whole there
// is refused rather than left owing nothing.
std::optional<Expr> BodyLowering::owing_objects(const Locals& locals, CXCursor at, const Branch& rest) {
    auto gathered = unowed_objects(locals);
    if (!gathered)
        return reject(gathered.error());
    const auto& levels = *gathered;
    if (levels.empty()) {
        return rest(locals);
    }
    Locals settled = locals;
    for (Local& entry : settled) {
        entry.refinement_owed = entry.version;
    }
    std::optional<Expr> body = rest(settled);
    if (!body) {
        return std::nullopt;
    }
    const CXCursor site = clang_Cursor_isNull(at) != 0 ? levels.front().declaration : at;
    const aggregates::Frame frame = frame_of(signature);
    for (const ObjectLevel& level : levels) {
        const std::string spelling = aggregates::spelled_access(level.declaration, level.path);
        Expr value = aggregates::object_at(locals, frame, level.declaration, level.path, level.type, site);
        if (const auto* unsupported = std::get_if<Unsupported>(&value.node)) {
            return reject("'" + spelling + "' of type '" + written_name(level.type) +
                          "', which states a refinement of the whole object, is written where it cannot be stated "
                          "whole, so its refinement cannot be owed of what the write leaves: " +
                          unsupported->reason);
        }
        body = bind(next_version++, anonymous_place("'" + spelling + "' as written"), std::move(value),
                    std::move(*body), site, level.type);
    }
    return body;
}

// A member of a constructor's object whose type states a refinement of the
// whole, some leaf of which no mem-initializer or default member initializer
// gives a value: it is default-initialized, and holds none its refinement could
// be owed of, as a local declared without an initializer does not.
std::optional<std::string> BodyLowering::default_initialized_member(const ConstructionPlan& plan,
                                                                    const Locals& locals) const {
    if (!signature.receiver.has_value()) {
        return std::nullopt;
    }
    Locals given = locals;
    for (Local& entry : given) {
        if (clang_equalCursors(entry.declaration, signature.receiver->record) == 0) {
            continue;
        }
        const std::optional<std::size_t> leaf = signature.receiver->leaf_at(entry.path);
        const bool initialized = leaf.has_value() && std::ranges::any_of(plan.steps, [&](const ConstructionStep& step) {
                                     if (step.subobject_call)
                                         return std::ranges::any_of(step.receiver_embedding, [&](const auto& embedded) {
                                             return embedded.first == *leaf && embedded.second;
                                         });
                                     return step.whole.empty() ? step.leaf == *leaf
                                                               : std::ranges::contains(step.whole, *leaf);
                                 });
        entry.refinement_owed = initialized ? std::optional<std::uint32_t>(entry.version) : std::nullopt;
    }
    auto gathered = unowed_objects(given);
    if (!gathered)
        return gathered.error();
    const auto& levels = *gathered;
    if (levels.empty()) {
        return std::nullopt;
    }
    return "member '" + aggregates::spelled_access(levels.front().declaration, levels.front().path) + "' of type '" +
           written_name(levels.front().type) +
           "', which states a refinement of the whole object, is default-initialized by this constructor, leaving "
           "members with no value its refinement could be owed of, which is not modeled";
}

// `rest` in the state `after` leaves, where a write made `after` from
// `before`: what the writes that led to `before` left -- a call's, earlier in
// the same expression -- is owed first, then what this write leaves.
std::optional<Expr> BodyLowering::owing_in_turn(const Locals& before, const Locals& after, CXCursor at,
                                                const Branch& rest) {
    return owing_objects(before, at, [&](const Locals& settled) {
        Locals carried = after;
        for (Local& entry : carried) {
            const auto same = std::ranges::find_if(settled, [&](const Local& earlier) {
                return earlier.version == entry.version && earlier.path == entry.path &&
                       clang_equalCursors(earlier.declaration, entry.declaration) != 0;
            });
            if (same != settled.end()) {
                entry.refinement_owed = same->refinement_owed;
            }
        }
        return owing_objects(carried, at, rest);
    });
}

} // namespace cppl::clangbridge::detail
