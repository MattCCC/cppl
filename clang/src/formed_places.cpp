#include "access.hpp"
#include "aggregate_values.hpp"
#include "array_addresses.hpp"
#include "bit_fields.hpp"
#include "call_objects.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "pointee_values.hpp"
#include "product_comparison.hpp"
#include "product_types.hpp"
#include "refinements.hpp"
#include "sequences.hpp"
#include "signature.hpp"
#include "statements.hpp"
#include "static_storage.hpp"
#include "sum_types.hpp"
#include "types.hpp"
#include "unsafe.hpp"
#include "write_scan.hpp"
#include "written_types.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

// The places a statement forms (RFC 0014 §1, §17, RFC 0020 §3): a dereference,
// under the capability its contract states for the pointer, an element selected
// at a term, owing its bound, and a container's element at its storage
// generation; each recorded for the statement to bind before anything reads it.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;
using bridge::take;

namespace {

Expr count_of(std::uint64_t extent, const Expr& index) {
    Expr count;
    count.type = index.type;
    count.location = index.location;
    count.node = IntLiteral{static_cast<std::int64_t>(extent)};
    return count;
}

// PlaceStep holds a constant index as uint32_t. Use that exact domain
// for the index even when the contract's count is narrower (VERIFIED-047).
Expr region_constant(std::uint32_t value, CXCursor object) {
    Expr result;
    result.type.kind = TypeKind::Int;
    result.type.is_signed = false;
    result.type.width = 32;
    result.location = bridge::presumed_location(clang_getCursorLocation(object));
    result.node = IntLiteral{value};
    return result;
}

// The type of an element of `array`, a built-in array or a `std::array`, as its
// type is written, so a refinement the element type names is kept (SPEC.md
// 17.3). An invalid type where `array` is neither.
CXType element_type(CXType array) {
    const CXType canonical = clang_getCanonicalType(array);
    if (canonical.kind == CXType_ConstantArray) {
        return written_array_element(array);
    }
    if (canonical.kind == CXType_Record &&
        library_kind(clang_getTypeDeclaration(canonical)) == source::RepresentationKind::StdArray) {
        const CXType element = written_element_type(clang_getNullCursor(), array).type;
        return element.kind == CXType_Invalid ? clang_Type_getTemplateArgumentAsType(canonical, 0) : element;
    }
    return CXType{CXType_Invalid, {nullptr, nullptr}};
}

// Whether `cursor` selects an element, by a subscript or the `operator[]` of a
// library class, on the way to the object it names, or names that object by a
// reference to one a value selected.
bool selects_element(CXCursor cursor) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        cursor = original_base_object(cursor);
        const CXCursorKind kind = clang_getCursorKind(cursor);
        if (kind == CXCursor_ArraySubscriptExpr || kind == CXCursor_CallExpr || iterated_array(cursor).has_value()) {
            return true;
        }
        if (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_Deref) {
            const auto children = children_of(cursor);
            return children.size() == 1 &&
                   clang_getCursorKind(strip_parens(children.front())) == CXCursor_BinaryOperator;
        }
        if (kind == CXCursor_DeclRefExpr) {
            const std::optional<BoundObject> bound = bound_object(clang_getCursorReferenced(cursor));
            return bound && bound->selected();
        }
        const std::vector<CXCursor> children = children_of(cursor);
        if (kind != CXCursor_MemberRefExpr || children.empty()) {
            return false;
        }
        cursor = children.front();
    }
    return false;
}

bool is_element(const PlaceStep& step) {
    return step.kind != PlaceStep::Kind::Field;
}

// Whether the first `steps` steps of `path`, taken in the object `candidate`
// is a leaf of, lead to or past that leaf at some value of the terms they
// select at.
bool runs_along(const Local& candidate, CXCursor declaration, const std::vector<PlaceStep>& path, std::size_t steps) {
    if (candidate.symbolic || candidate.tracks_initialization || candidate.path.size() < steps ||
        clang_equalCursors(candidate.declaration, declaration) == 0) {
        return false;
    }
    for (std::size_t step = 0; step < steps; ++step) {
        if (path[step].kind == PlaceStep::Kind::SymbolicElement ? candidate.path[step].kind != PlaceStep::Kind::Element
                                                                : candidate.path[step] != path[step]) {
            return false;
        }
    }
    return true;
}

} // namespace

// What the subscripts of `access`, an access through a pointer under the
// capability `stated`, select at and owe.
//
// A capability permits reaching the pointer's storage; it does not say
// which element of that storage a subscript names. The two are separate
// obligations and stay separate: the capability is tracked as a context
// hypothesis, while `index < extent` is a proposition about values that
// the kernel proves (RFC 0014 §10, §17 step 7, SPEC.md VERIFIED-038).
//
// A one-object capability abbreviates a count of one. This produces the
// same index obligation as the sized form, including for a guarded
// capability after the null test (VERIFIED-038, VERIFIED-046).
// A subscript on the pointer owes `index < n` against the extent the
// contract stated, whether the index is a term or a constant: nothing about
// a literal makes it within the extent. Each further subscript selects an
// element of an array inside the object, whose extent is its type's.
std::optional<BodyLowering::PointeeBounds> BodyLowering::pointee_bounds(const ResolvedAccess& access,
                                                                        const StatedCapability& stated,
                                                                        const std::vector<Expr>& terms) {
    const std::string spelled = take(clang_getCursorSpelling(access.declaration));
    if (access.library_array && !access.symbolic_indices.empty()) {
        return reject("an element of a std::array that a pointer designates, selected at a term, is not modeled; "
                      "reach it through a member function of the object, or at a constant index");
    }
    if (access.indexes_region && (access.path.empty() || !is_element(access.path.front())))
        return reject("the subscript through '" + spelled + "' has no region index to bound");
    // `p[i]` of several arrays and `(*p)[i]` of one would be one path, however
    // the type of `p` is spelled.
    const CXType pointer = clang_getCanonicalType(clang_getCursorType(access.declaration));
    if (access.indexes_region && element_type(clang_getPointeeType(pointer)).kind != CXType_Invalid) {
        return reject("subscripting '" + spelled + "' selects one of several arrays, which is not modeled");
    }
    PointeeBounds bounds;
    std::size_t term = 0;
    for (std::size_t step = 0; step < access.path.size(); ++step) {
        const PlaceStep& taken = access.path[step];
        if (!is_element(taken)) {
            continue;
        }
        const bool at_term = taken.kind == PlaceStep::Kind::SymbolicElement;
        if (at_term && term >= terms.size()) {
            return reject("this subscript has no index expression to bound");
        }
        if (step == 0 && access.indexes_region) {
            bounds.indices.push_back(at_term ? terms[term++] : region_constant(taken.index, access.object));
            bounds.extents.push_back(stated.extent.empty() ? region_constant(1, access.object) : stated.extent.front());
            continue;
        }
        const std::optional<std::uint64_t> extent = access.extents[step];
        if (!extent.has_value()) {
            return reject("the extent of an array inside what '" + spelled + "' designates is unknown");
        }
        if (at_term) {
            bounds.extents.push_back(count_of(*extent, terms[term]));
            bounds.indices.push_back(terms[term++]);
        } else if (taken.index >= *extent) {
            return reject("element " + std::to_string(taken.index) + " of an array of " + std::to_string(*extent) +
                          " inside what '" + spelled + "' designates is outside the array");
        }
    }
    return bounds;
}

// Naming the object `access` selects through a pointer, whatever is then done
// with it: the capability `required` of the pointer, and the bound of every
// subscript.
std::optional<BodyLowering::PointeeBounds> BodyLowering::reach_pointee(const Locals& state,
                                                                       const ResolvedAccess& access,
                                                                       Capability::Kind required,
                                                                       const std::vector<Expr>& terms) {
    const std::optional<std::uint32_t> position = signature.position_of(access.declaration);
    const StatedCapability* stated = position.has_value() ? granted_capability(state, *position, required) : nullptr;
    if (stated == nullptr) {
        return reject(capability_refusal(state, take(clang_getCursorSpelling(access.declaration)), required));
    }
    std::optional<PointeeBounds> bounds = pointee_bounds(access, *stated, terms);
    if (!bounds) {
        return std::nullopt;
    }
    if (!access.indexes_region) {
        owe_extent(*stated);
    }
    for (std::size_t step = 0; step < bounds->indices.size(); ++step) {
        owe_bound(bounds->indices[step], bounds->extents[step]);
    }
    return bounds;
}

// Resolve an access to the entry holding the storage it names, forming a
// dereference place when it goes through a pointer (RFC 0014 §1, §17
// steps 5-6).
//
// This is the single point where a pointer becomes a place, so the
// capability obligation is owed here and cannot be bypassed by choosing a
// different syntax: `*p`, `p->m` and `p[i]` all arrive here. The capability
// must already be in scope; nothing about the pointer's value establishes
// it, and it is never assumed because the access needed it (SPEC.md
// VERIFIED-037, VERIFIED-043).
//
// `required` is the capability the access needs: reading requires
// `readable`, writing requires `writable`, and neither entails the other.
std::optional<std::size_t> BodyLowering::resolve_storage(CXCursor cursor, Locals& state, Capability::Kind required) {
    const auto access = resolve_access(cursor);
    if (!access) {
        return std::nullopt;
    }
    const auto declaration = access->declaration;
    if (!access->dereferenced) {
        return find_local(state, declaration, access->path);
    }
    if (scalar_lifetimes && required == Capability::Kind::Readable) {
        if (const auto element = local_array_element(cursor, state))
            return element;
    }
    if (scalar_lifetimes && access->path.empty() && clang_getCursorKind(cursor) == CXCursor_UnaryOperator) {
        if (const auto target = bridge::local_scalar_target(state, declaration)) {
            if (required == Capability::Kind::Writable &&
                (clang_isConstQualifiedType(clang_getPointeeType(clang_getCursorType(declaration))) ||
                 clang_isConstQualifiedType(clang_getCursorType(state[*target].declaration))))
                return reject("writing through a pointer requires mutable storage (SPEC.md VERIFIED-038)");
            return target;
        }
        rejection = "a scalar dereference requires a live target (SPEC.md VERIFIED-038)";
        return std::nullopt;
    }
    const std::string spelled = take(clang_getCursorSpelling(declaration));
    // Outside the closed scalar fragment above a pointer must be a
    // parameter the contract can name. No other local gets a grant.
    //
    // The pointer's own storage need not be tracked: what is tracked is the
    // pointee place. A pointer parameter is not a modeled value here, and a
    // write to the pointer itself is refused elsewhere, so the version that
    // identifies the pointee is the pointer's initial one.
    const auto at = std::ranges::find_if(
        parameters, [&](CXCursor candidate) { return clang_equalCursors(candidate, declaration) != 0; });
    const auto pointer = find_local(state, declaration);
    const std::size_t root =
        pointer.value_or(at == parameters.end() ? std::size_t{0} : static_cast<std::size_t>(at - parameters.begin()));
    const std::uint32_t version = pointer ? state[*pointer].version : 0;
    // A symbolic subscript is identified by its index terms as well as by its
    // path, so `p[i]` and `p[j]` are two places. The terms are read here, at
    // the versions current before this access forms anything, which is the
    // same state they would be read in below.
    const std::vector<Expr> terms = index_terms(*access, signature, state);
    const auto existing = find_deref(state, root, version, access->path, terms);
    if (at == parameters.end() && !existing) {
        rejection = "dereferencing '" + spelled +
                    "' requires a memory capability, and only a pointer parameter named by an expects clause "
                    "can carry one";
        return std::nullopt;
    }
    // A place formed earlier is reached again only under the capability this
    // access needs, still held here, and within the extent that capability
    // states (SPEC.md VERIFIED-038): a write needs `writable` even where a read
    // formed the place, a read needs `readable` even where a write formed it,
    // and no capability survives an unsafe block (VERIFIED-043). A capability
    // names the pointer by its callable position, which is past a member
    // function's implicit object (SPEC.md CLASS-008).
    const StatedCapability* stated =
        at == parameters.end()
            ? nullptr
            : granted_capability(state, signature.position(static_cast<std::size_t>(at - parameters.begin())),
                                 required);
    if (stated == nullptr) {
        rejection = capability_refusal(state, spelled, required);
        return std::nullopt;
    }
    std::optional<PointeeBounds> bounds = pointee_bounds(*access, *stated, terms);
    if (!bounds) {
        return std::nullopt;
    }
    const bool region = access->indexes_region;
    if (required == Capability::Kind::Writable && access->path.size() > (region ? 1U : 0U)) {
        const std::vector<Expr> indices = existing ? state[*existing].index_value : bounds->indices;
        if (!form_refined_pointee(*access, terms, root, version, indices, state)) {
            return std::nullopt;
        }
    }
    // An access without a subscript on the pointer reaches the first object,
    // and owes `0 < n`.
    if (existing) {
        // The statement that formed the place owed its bound against its extent.
        const std::vector<Expr>& owed = state[*existing].extent;
        if (!region) {
            owe_extent(*stated);
        } else if (owed.empty() || !same_term(owed.front(), bounds->extents.front())) {
            owe_bound(std::move(bounds->indices.front()), std::move(bounds->extents.front()));
        }
        return existing;
    }
    // The pointee type is what the pointer points to, with its sugar kept
    // so a refinement named on the pointee is still known.
    std::expected<CXType, std::string> written = pointee_type(declaration);
    if (!written) {
        rejection = std::move(written.error());
        return std::nullopt;
    }
    CXType pointee = *written;
    // A member of the object the pointer designates, `p->m`, `p[i].m` or
    // `(*p).a.b`, is a place of that member's own type, with the
    // refinement its declaration names (SPEC.md CLASS-011, 17.6), and an
    // element of a member array has the element type it is written with.
    CXCursor declared_by = declaration;
    std::size_t into = region ? 1 : 0;
    for (std::size_t step = access->path.size(); step > into; --step) {
        if (access->path[step - 1].kind == PlaceStep::Kind::Field) {
            pointee = clang_getCursorType(access->field);
            declared_by = access->field;
            into = step;
        }
    }
    const bool member = into == access->path.size();
    for (; into < access->path.size(); ++into) {
        if (const Type array = convert_type(pointee, 0, ReferenceModel::Opaque, refinements);
            !array.representation.rejection.empty()) {
            rejection = "'" + array.spelling + "' is not modeled: " + array.representation.rejection;
            return std::nullopt;
        }
        pointee = element_type(pointee);
    }
    Type type = convert_type(pointee, 0, ReferenceModel::Opaque, refinements);
    if (type.kind == TypeKind::Unsupported) {
        rejection = "the pointee of '" + spelled + "' is not modeled";
        return std::nullopt;
    }
    // A refinement on the pointee is verification-level identity Clang
    // canonicalizes away, so it is recovered from the written type. Without
    // this a write through `Positive*` would owe nothing (SPEC.md 17.3).
    if (refinements != nullptr) {
        auto resolved = refinements_of(declared_by, pointee, *refinements);
        if (!resolved) {
            rejection = "the pointee of '" + spelled + "' has " + resolved.error().message;
            return std::nullopt;
        }
        type.refinements = std::move(*resolved);
    }
    // A bit-field member holds the values of its width (bit_fields.cpp).
    if (member && clang_getCursorKind(declared_by) == CXCursor_FieldDecl) {
        std::expected<Type, std::string> storage = bit_field_type(declared_by, type);
        if (!storage) {
            rejection = std::move(storage.error());
            return std::nullopt;
        }
        type = std::move(*storage);
    }
    Local entry;
    entry.declaration = declaration;
    entry.version = next_version++;
    entry.type = std::move(type);
    entry.path = access->path;
    entry.pointer = root;
    entry.pointer_version = version;
    entry.spelling = "*" + spelled;
    entry.refinement_owed = entry.version;
    entry.symbolic = !bounds->indices.empty();
    entry.index_value = std::move(bounds->indices);
    entry.extent = std::move(bounds->extents);
    if (!region) {
        owe_extent(*stated);
    }
    state.push_back(std::move(entry));
    return state.size() - 1;
}

// The resolved type of the storage `prefix` designates within `declaration`.
//
// This answers "what indexed structure does this object have", which is a
// question about its C++ type and not about which of its elements the proof
// has met so far. The place answers "which object" separately
// (ARCHITECTURE.md ARCH-ELEM-004).
Type BodyLowering::declared_place_type(CXCursor declaration, const std::vector<PlaceStep>& prefix,
                                       const Locals& state) const {
    // A tracked entry for the whole object is preferred: it already carries
    // the type the declaration was modeled with, including a reference
    // parameter's referent type.
    for (const Local& candidate : state) {
        if (clang_equalCursors(candidate.declaration, declaration) != 0 && !candidate.symbolic &&
            !candidate.tracks_initialization && candidate.path.empty()) {
            return walk_components(candidate.type, prefix);
        }
    }
    if (clang_Cursor_isNull(declaration) != 0) {
        return {};
    }
    return walk_components(convert_type(reference_value_type(clang_getCursorType(declaration))), prefix);
}

// The type each step of `path` selects, by the resolved component order the
// representation already records. The elements of an array have one type, the
// one a step that selects at a term leads to.
Type BodyLowering::walk_components(Type current, const std::vector<PlaceStep>& path) {
    for (const PlaceStep& step : path) {
        const std::size_t component = step.kind == PlaceStep::Kind::SymbolicElement ? 0 : step.index;
        if (component >= current.projections.size()) {
            return {};
        }
        Type next = std::move(current.projections[component]);
        current = std::move(next);
    }
    return current;
}

// Form the place a symbolic subscript names, with the bounds obligation it
// owes (RFC 0014 §17 step 7).
//
// The element is undecided, so it gets its own place and an opaque value:
// nothing here decides which element it is. The bounds obligation is a
// proposition about values -- `index < extent` -- so it is proved by the
// kernel rather than tracked as a capability (RFC 0014 §10).
//
// The index terms are read before anything is formed, so an existing place is
// recognized by the values its indices have here rather than by the path alone,
// which records only that some steps were symbolic.
std::optional<std::size_t> BodyLowering::resolve_symbolic_element(Locals& state, const ResolvedAccess& access) {
    return symbolic_element_at(state, access.declaration, access.path, index_terms(access, signature, state));
}

// The places an access that selects at a term names: the element or the member
// itself, or, for one that is a record or an array, each place it is tracked as,
// so it is read, handed on and assigned whole as any other object is. Each owes
// the bounds of the same indices, which the first one formed owes for all.
bool BodyLowering::form_elements(CXCursor cursor, Locals& state, const ResolvedAccess& access) {
    const Type type = convert_type(clang_getCursorType(cursor));
    std::vector<std::vector<PlaceStep>> paths;
    if (!aggregates::structural(type) || !aggregates::leaf_paths(type, access.path, paths)) {
        paths.assign(1, access.path);
    }
    const std::vector<Expr> terms = index_terms(access, signature, state);
    bool owed = false;
    for (const std::vector<PlaceStep>& path : paths) {
        const std::size_t before = state.size();
        const std::optional<std::size_t> formed = symbolic_element_at(state, access.declaration, path, terms);
        if (!formed) {
            return false;
        }
        if (owed && state.size() > before) {
            state[*formed].extent.clear();
        }
        owed = true;
    }
    return true;
}

// How many elements the array that step `step` of `path` selects one of has, as
// the places this body tracks the object `declaration` names by give it, or as
// its declared type does where none is tracked; none where neither does.
std::uint64_t BodyLowering::tracked_extent(const Locals& state, CXCursor declaration,
                                           const std::vector<PlaceStep>& path, std::size_t step) const {
    std::uint64_t extent = 0;
    for (const Local& candidate : state) {
        if (runs_along(candidate, declaration, path, step + 1)) {
            extent = std::max<std::uint64_t>(extent, std::uint64_t{candidate.path[step].index} + 1);
        }
    }
    if (extent == 0) {
        const Type indexed =
            declared_place_type(declaration, {path.begin(), path.begin() + static_cast<std::ptrdiff_t>(step)}, state);
        if (indexed.representation.kind == source::RepresentationKind::Array) {
            extent = indexed.projections.size();
        }
    }
    return extent;
}

// The place `path` leads to in the object `declaration` names, whose steps that
// select at a term select at `terms`: one this path formed already at those
// terms, or a new one owing each of them below the extent of the array it
// indexes. Inside an element whose type states a refinement of it whole, every
// place of that element is formed, since a write to one owes it of them all
// (refined_objects.cpp).
std::optional<std::size_t> BodyLowering::symbolic_element_at(Locals& state, CXCursor declaration,
                                                             const std::vector<PlaceStep>& path,
                                                             std::vector<Expr> terms) {
    const auto steps = static_cast<std::size_t>(std::ranges::count_if(
        path, [](const PlaceStep& step) { return step.kind == PlaceStep::Kind::SymbolicElement; }));
    if (terms.empty() || terms.size() != steps) {
        rejection = "this subscript has no index expression to bound";
        return std::nullopt;
    }
    if (std::optional<std::string> shared = shared_storage_refusal(declaration)) {
        rejection = std::move(*shared);
        return std::nullopt;
    }
    if (const auto existing = find_symbolic(state, declaration, path, terms); existing.has_value()) {
        return existing;
    }
    // An array local is tracked as one entry per scalar it holds, so the
    // extent is how many elements those entries stand in and the type of the
    // place is theirs. Both come from Clang's resolved layout rather than a
    // separate claim (RFC 0014 §2).
    //
    // The extent belongs to the array's resolved type, so it is known
    // before any element of it has been observed. Scanning tracked element
    // entries only ever finds the elements some earlier access happened to
    // form, which would make the array's shape depend on the order of the
    // proof rather than on its C++ type (ARCHITECTURE.md ARCH-ELEM-004).
    std::vector<std::uint64_t> extents;
    for (std::size_t step = 0; step < path.size(); ++step) {
        if (path[step].kind != PlaceStep::Kind::SymbolicElement) {
            continue;
        }
        const std::uint64_t extent = tracked_extent(state, declaration, path, step);
        if (extent == 0) {
            rejection = "this subscript's array is not tracked storage of this body, so the extent its index must "
                        "lie within is unknown";
            return std::nullopt;
        }
        extents.push_back(extent);
    }
    const auto placed = [&](const std::vector<PlaceStep>& to) {
        const auto leaf = std::ranges::find_if(state, [&](const Local& candidate) {
            return candidate.path.size() == to.size() && runs_along(candidate, declaration, to, to.size());
        });
        Local entry;
        entry.declaration = declaration;
        entry.version = next_version++;
        entry.type = leaf != state.end() ? leaf->type : declared_place_type(declaration, to, state);
        entry.path = to;
        entry.spelling = aggregates::spelled_access(declaration, to);
        entry.symbolic = true;
        entry.refinement_owed = entry.version;
        // The obligation compares an index against the extent, so the extent
        // is stated at the index's own type: this array's extent is a count
        // Clang resolved, and it enters the comparison as the literal it is
        // rather than as a separately typed quantity (SPEC.md STORAGE-005).
        for (std::size_t step = 0; step < terms.size(); ++step) {
            entry.extent.push_back(count_of(extents[step], terms[step]));
        }
        entry.index_value = terms;
        // An element of caller storage -- the implicit object's, above all --
        // is caller storage too: another reference may reach it, and nothing
        // closes the accounting of its writes here (SPEC.md CLASS-010).
        entry.external = std::ranges::any_of(state, [&](const Local& candidate) {
            return candidate.external && clang_equalCursors(candidate.declaration, declaration) != 0;
        });
        entry.read_only = std::ranges::any_of(state, [&](const Local& candidate) {
            return candidate.read_only && clang_equalCursors(candidate.declaration, declaration) != 0;
        });
        // An element of an array some of whose elements are not yet assigned is
        // assigned exactly when the element its index selects is (SPEC.md
        // DEFINEDBEHAVIOR-010).
        entry.assigned = !selects_unassigned(state, entry);
        return entry;
    };
    const std::optional<RefinedElement> element = refined_element(declaration, path);
    std::vector<Local> formed;
    if (element && std::ranges::none_of(element->leaves, [&](const std::vector<PlaceStep>& leaf) {
            return find_symbolic(state, declaration, leaf, terms).has_value();
        })) {
        // A projection may only refer back to an earlier version. Reserve
        // the element's version before those of the leaves that read it.
        Local whole = placed(element->prefix);
        for (const std::vector<PlaceStep>& leaf : element->leaves) {
            formed.push_back(placed(leaf));
        }
        // The first one formed owes the bounds for all.
        for (std::size_t leaf = 1; leaf < formed.size(); ++leaf) {
            formed[leaf].extent.clear();
        }
        hold_refinement(*element, std::move(whole), state, formed);
    } else {
        formed.push_back(placed(path));
        // The element its indices select, where each element it may be is a
        // place this body tracks (storage_reads.cpp).
        if (std::optional<Expr> value =
                selected_value(state, formed.back(), extents, formed_floor, current_statement)) {
            selected_values.insert_or_assign(formed.back().version, std::move(*value));
        }
    }
    std::size_t reached = state.size();
    for (Local& entry : formed) {
        if (entry.path == path) {
            reached = state.size();
        }
        state.push_back(std::move(entry));
    }
    return reached;
}

std::optional<std::size_t> BodyLowering::find_symbolic(const Locals& locals, CXCursor declaration,
                                                       const std::vector<PlaceStep>& path,
                                                       const std::vector<Expr>& terms) {
    for (std::size_t index = locals.size(); index > 0; --index) {
        const Local& candidate = locals[index - 1];
        if (candidate.symbolic && clang_equalCursors(candidate.declaration, declaration) != 0 &&
            candidate.path == path && same_terms(candidate.index_value, terms) &&
            generation_current(locals, candidate)) {
            return index - 1;
        }
    }
    return std::nullopt;
}

// Form, or find, the element place a subscript of a modeled sequence names
// (RFC 0020 §3, SPEC.md STDMODEL-012).
//
// The place belongs to the storage the object owns or views, at that
// storage's current generation, and owes `index < length` where it is
// formed, against the length of the object subscripted: a vector's own, or
// a span's. A span parameter's elements are caller storage reached only
// under the capability the contract states, which is checked on every
// access, not only the first, since an unsafe block revokes it.
std::optional<std::size_t> BodyLowering::resolve_sequence_element(CXCursor cursor, Locals& state,
                                                                  Capability::Kind required) {
    const std::optional<SequenceCall> call = sequence_call(strip_parens(cursor));
    if (!call || !selects_element_place(*call)) {
        return reject("this subscript does not name a modeled container element");
    }
    auto region = element_region(call->object, state, signature);
    if (!region) {
        return reject(region.error());
    }
    library_models.insert(call->family);
    if (!element_capability(state, *region, required)) {
        return std::nullopt;
    }
    Expr length = region_length(*region, state, cursor);
    auto selection = sequence_selection(*call, cursor, *region, length, signature, state);
    if (!selection)
        return reject("this subscript's index could not be resolved");
    return sequence_element_at(state, *region, selection->path, std::move(selection->index), std::move(length),
                               take(clang_getCursorSpelling(clang_getCursorReferenced(strip_parens(call->object)))) +
                                   "[...]");
}

// Whether an element of `region` may be reached as `required` asks: a span
// parameter's elements are caller storage, reached only under the
// capability the contract states, which an unsafe block revokes. Refuses,
// naming the capability, where it may not.
bool BodyLowering::element_capability(const Locals& state, const ElementRegion& region, Capability::Kind required) {
    if (!region.parameter.has_value() || granted(state, *region.parameter, required)) {
        return true;
    }
    const std::string spelled = take(clang_getCursorSpelling(region.declaration));
    const std::string kind = required == Capability::Kind::Writable ? "writable(" : "readable(";
    reject(std::string(required == Capability::Kind::Writable ? "writing an element of '" : "reading an element of '") +
           spelled + "' requires '" + kind + spelled + ")', " +
           (state.revoked.has_value() ? revocation(*state.revoked)
            : region.family == source::RepresentationKind::StringView
                ? "which was not established: a string_view does not keep its characters alive (STDOBL-018)"
                : "which was not established: a span does not make the storage it views valid (SPEC.md "
                  "STDMODEL-016)"));
    return false;
}

// The element place of `region` at `path` whose index is the term `index`,
// bounded by `length`: one this path formed already at the current
// generation, or a new one formed there, owing `index < length`.
std::optional<std::size_t> BodyLowering::sequence_element_at(Locals& state, const ElementRegion& region,
                                                             const std::vector<PlaceStep>& path, Expr index,
                                                             Expr length, std::string spelling) {
    if (const auto existing = find_element(state, region, path, index)) {
        return existing;
    }
    Local entry;
    entry.declaration = region.declaration;
    entry.version = next_version++;
    entry.type = region.element;
    entry.path = path;
    entry.spelling = std::move(spelling);
    entry.external = region.external;
    entry.symbolic = true;
    entry.index_value.push_back(std::move(index));
    entry.extent.push_back(std::move(length));
    if (region.root.has_value()) {
        entry.formed_at = Local::Generation{*region.root, state[*region.root].version};
    }
    entry.assigned = !selects_unassigned(state, entry);
    state.push_back(std::move(entry));
    return state.size() - 1;
}

// Form the places an expression reads -- dereferences and element places
// -- and record each new one, so the statement binds it before anything
// reads it (see `bind_formed_derefs`).
bool BodyLowering::materialize(CXCursor cursor, Locals& state) {
    const std::size_t before = state.size();
    if (!materialize_derefs(cursor, state)) {
        return false;
    }
    await_binding(state, before);
    return true;
}

// Forms what the subscripts of the place `target` names read, before the place
// itself, so each index is a term over places already formed.
bool BodyLowering::materialize_indices(CXCursor target, Locals& state) {
    if (is_sequence_subscript(target)) {
        const std::optional<SequenceCall> subscript = sequence_call(strip_parens(target));
        return !subscript || subscript->arguments.empty() || materialize(subscript->arguments.front(), state);
    }
    const auto access = resolve_access(target);
    return !access || std::ranges::all_of(access->symbolic_indices, [&](CXCursor index) {
        return fixed_index(index) || materialize(index, state);
    });
}

// A subscript or endpoint of a sequence with a dynamic length.
bool BodyLowering::is_sequence_subscript(CXCursor cursor) {
    const std::optional<SequenceCall> call = sequence_call(strip_parens(cursor));
    return call && selects_element_place(*call);
}

// Form the place of every dereference an expression reads, so the read
// resolves to storage rather than to an opaque value.
//
// A read requires `readable`. The write target is handled separately, by
// `written_local`, because writing requires `writable` and neither
// capability entails the other (RFC 0014 §3).
// Forms the places of the object a member call through a pointer is made on
// (SPEC.md CLASS-011): one dereference place for each place of the
// callee's implicit object, each reached under the capability the contract
// states for the pointer -- `readable` for every place, since the callee
// may read any, and `writable` as well for each it may write
// (VERIFIED-038). A place formed earlier is reached again under the same
// capabilities. Answers whether `call` is such a call, or nothing, with the
// reason in `rejection`, when a place cannot be formed.
std::optional<bool> BodyLowering::form_pointee_receiver(CXCursor call, Locals& state, unsigned depth) {
    const CXCursor callee = clang_getCursorReferenced(call);
    if (!has_implicit_object(callee)) {
        return false;
    }
    const auto object = call_object(call, callee);
    if (!object || !object->through_pointer) {
        return false;
    }
    // An object this implementation does not model is refused where the
    // call is lowered, with the reason.
    const auto receiver = receiver_of(callee, refinements);
    const auto root = pointer_root(state, parameters, object->declaration);
    if (!receiver || !root) {
        return false;
    }
    const std::string pointer = take(clang_getCursorSpelling(object->declaration));
    if (!form_indices(object->access, state, depth)) {
        return std::nullopt;
    }
    // `p[i].f()` selects the object, and owes every subscript its bound.
    const std::vector<Expr> terms = index_terms(object->access, signature, state);
    // A call made on what the pointer designates reads that object even when
    // the callee has no place of it to read: a virtual call reads what its
    // dispatch selects by, and C++ defines a member call only on a live
    // object (SPEC.md CLASS-011, CLASS-016).
    if (receiver->leaves.empty() && !reach_pointee(state, object->access, Capability::Kind::Readable, terms)) {
        return std::nullopt;
    }
    for (const ReceiverLeaf& leaf : receiver->leaves) {
        std::vector<Capability::Kind> required{Capability::Kind::Readable};
        if (source::may_write(receiver->passing(leaf))) {
            required.push_back(Capability::Kind::Writable);
            if (!register_refined_pointee(object->declaration)) {
                return std::nullopt;
            }
        }
        PointeeBounds bounds;
        for (const Capability::Kind kind : required) {
            auto checked = reach_pointee(state, object->access, kind, terms);
            if (!checked) {
                return std::nullopt;
            }
            bounds = std::move(*checked);
        }
        auto path = receiver_path(*object, leaf.path);
        if (!path) {
            rejection = "the callee's receiver leaf has no exact storage path";
            return std::nullopt;
        }
        if (find_deref(state, root->first, root->second, *path, terms).has_value()) {
            continue;
        }
        Local entry;
        entry.declaration = object->declaration;
        entry.version = next_version++;
        entry.type = leaf.type;
        entry.path = std::move(*path);
        entry.pointer = root->first;
        entry.pointer_version = root->second;
        entry.refinement_owed = entry.version;
        entry.symbolic = !bounds.indices.empty();
        entry.index_value = std::move(bounds.indices);
        constexpr std::string_view implicit = "this->";
        entry.spelling = pointer + "->" +
                         (leaf.spelling.starts_with(implicit) ? leaf.spelling.substr(implicit.size()) : leaf.spelling);
        state.push_back(std::move(entry));
    }
    return true;
}

// Forms what the indices of `access` that are terms read, so each is a term
// over places already formed.
bool BodyLowering::form_indices(const ResolvedAccess& access, Locals& state, unsigned depth) {
    return std::ranges::all_of(access.symbolic_indices, [&](CXCursor index) {
        return fixed_index(index) || materialize_derefs(index, state, depth + 1);
    });
}

bool BodyLowering::materialize_derefs(CXCursor cursor, Locals& state, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    // What the innermost call running unsafe code reads was formed before any of
    // them ran (`begin_unordered`).
    if (state.unordered.has_value() && clang_equalCursors(state.unordered->first, cursor) != 0) {
        return true;
    }
    // COVERAGE-029. A classified query either does not evaluate the
    // operand or proves its whole path to a live complete parameter.
    // In particular typeid(*p) for a nonpolymorphic type reads no *p.
    if (bridge::type_identity_comparison(cursor) || reads_pointee_value(cursor, signature))
        return true;
    // A selection the route being lowered evaluates one arm of forms what that
    // arm reads, and nothing the other arm or its condition reads: the
    // condition was split on before the statement was lowered on this route.
    if (const ChosenArm* chosen = chosen_for(chosen_arms, cursor)) {
        return !chosen->arm.has_value() || materialize_derefs(*chosen->arm, state, depth + 1);
    }
    const auto kind = clang_getCursorKind(cursor);
    // A subscript of a vector, a string or a span forms its element place
    // at the current generation, owing its bound (RFC 0020 §3), after what its
    // index reads, so the index is a term over places already formed.
    if (is_sequence_subscript(cursor)) {
        const std::optional<SequenceCall> subscript = sequence_call(strip_parens(cursor));
        if (subscript && !subscript->arguments.empty() &&
            !materialize_derefs(subscript->arguments.front(), state, depth + 1)) {
            return false;
        }
        if (subscript && reads_string_terminator(*subscript, cursor, signature, state)) {
            library_models.insert(subscript->family);
            return true;
        }
        return resolve_sequence_element(cursor, state, Capability::Kind::Readable).has_value();
    }
    if (const std::optional<SequenceCall> call = sequence_call(cursor);
        call && call->family == source::RepresentationKind::StdArray && !call->constructor) {
        library_models.insert(source::RepresentationKind::StdArray);
    }
    note_product_models(cursor, library_models);
    if (const std::optional<ProductComparison> comparison = product_comparison(cursor)) {
        library_models.insert(comparison->family);
    }
    // An access selecting an element at a term, `a[i]`, `a[i].x` or `t[i][j]`,
    // forms the places it names, after what its indices read; an array a
    // parameter holds as one value is observed at the index. A subscript of a
    // `std::array` is its element exactly as a built-in array's is. What a
    // pointer designates is a dereference place, formed under a capability
    // whichever element is selected, and an element of a `std::array` there
    // forms none at a term. A reference to such an object names the same places,
    // and so does the element a range-based `for` is at.
    if (kind == CXCursor_MemberRefExpr || kind == CXCursor_ArraySubscriptExpr || kind == CXCursor_CallExpr ||
        kind == CXCursor_DeclRefExpr || kind == CXCursor_UnaryOperator || iterated_array(cursor).has_value()) {
        const auto access =
            selects_element(cursor) && !selects_sequence_element(cursor) ? resolve_access(cursor) : std::nullopt;
        const bool at_term = access && !access->symbolic_indices.empty();
        if (access && access->library_array) {
            library_models.insert(source::RepresentationKind::StdArray);
        }
        if (access && !form_indices(*access, state, depth)) {
            return false;
        }
        if (access && access->dereferenced) {
            return resolve_storage(cursor, state, Capability::Kind::Readable).has_value();
        }
        if (at_term) {
            // A clause reads a receiver array through its leaf parameters.
            // There are no runtime places to materialize in this state.
            if (signature.clause && access->receiver && access->library_array && kind == CXCursor_CallExpr)
                return true;
            // A parameter's array no place of which this body tracks is one
            // nothing in it writes, held by the value the parameter is. The
            // element a range-based `for` is at is selected by no index a
            // reading of that value could be observed at, so it forms places.
            const bool value = kind != CXCursor_UnaryOperator &&
                               signature.position_of(access->declaration).has_value() &&
                               std::ranges::none_of(state, [&](const Local& entry) {
                                   return clang_equalCursors(entry.declaration, access->declaration) != 0 &&
                                          !entry.read_only && paths_overlap(entry.path, access->path);
                               });
            return value || form_elements(cursor, state, *access);
        }
        if (access && kind == CXCursor_UnaryOperator && !access->path.empty() && !iterated_array(cursor).has_value())
            return true;
    }
    // A member function called on the object a pointer designates forms
    // that object's places, under the pointer's capability (SPEC.md
    // CLASS-011). Its arguments form theirs as any expression's do.
    if (kind == CXCursor_CallExpr) {
        const std::optional<bool> formed =
            hand_pointees(*this, cursor, state) ? form_pointee_receiver(cursor, state, depth) : std::nullopt;
        if (!formed.has_value()) {
            return false;
        }
        if (*formed) {
            for (int index = 0; index < clang_Cursor_getNumArguments(cursor); ++index) {
                if (!materialize_derefs(clang_Cursor_getArgument(cursor, static_cast<unsigned>(index)), state,
                                        depth + 1)) {
                    return false;
                }
            }
            return true;
        }
    }
    // `this` is a pointer the body never dereferences as one: `this->x`,
    // `(*this).x` and `this->f()` reach the implicit object, which is the
    // receiver's own tracked storage and owes no capability (SPEC.md
    // CLASS-008).
    const std::vector<CXCursor> operands = children_of(cursor);
    const bool through_this = !operands.empty() && this_record(operands.front()).has_value();
    // `o->m` of a std::optional or a std::expected selects from the payload the
    // object holds, which owes its state and is no pointee (sum_types.cpp).
    const bool dereferences =
        !through_this && !payload_arrow(cursor).has_value() &&
        ((kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_Deref) ||
         ((kind == CXCursor_MemberRefExpr || kind == CXCursor_ArraySubscriptExpr) && !operands.empty() &&
          clang_getCanonicalType(clang_getCursorType(strip_parens(operands.front()))).kind == CXType_Pointer));
    if (dereferences) {
        if (const auto access = resolve_access(cursor); access && access->dereferenced) {
            if (!resolve_storage(cursor, state, Capability::Kind::Readable)) {
                if (rejection.empty()) {
                    rejection = "dereferencing a pointer requires a memory capability this implementation "
                                "could not resolve";
                }
                return false;
            }
            return true;
        }
        rejection = "dereferencing this expression requires a pointer whose storage this implementation "
                    "can identify";
        return false;
    }
    for (const auto child : children_of(cursor)) {
        if (!materialize_derefs(child, state, depth + 1)) {
            return false;
        }
    }
    return true;
}

// Form the place of every dereference and subscript `cursor` reads, for the
// statement or condition evaluating it to bind (`bind_formed_derefs`).
bool BodyLowering::form_places(CXCursor cursor, Locals& state) {
    const std::size_t formed = state.size();
    if (!materialize_derefs(cursor, state)) {
        return false;
    }
    await_binding(state, formed);
    return true;
}

} // namespace cppl::clangbridge::detail
