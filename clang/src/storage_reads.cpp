#include "access.hpp"
#include "array_addresses.hpp"
#include "constructors.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "expressions.hpp"
#include "implementation_entities.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <ranges>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::presumed_location;

bool same_terms(const std::vector<Expr>& lhs, const std::vector<Expr>& rhs) {
    return lhs.size() == rhs.size() && std::equal(lhs.begin(), lhs.end(), rhs.begin(), same_term);
}

namespace {

// Whether an object of `type` holds, at any depth, a `mutable` member: a member
// of its class or of a base, of a member or an element of class type, or of
// what a library class holds, which its type arguments name. A pointer or a
// reference member designates other storage and holds none. A class this unit
// does not define, or one nested deeper than is followed, may hold one.
bool holds_mutable(CXType type, std::vector<CXCursor>& seen, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    type = clang_getCanonicalType(type);
    if (const CXType element = clang_getArrayElementType(type); element.kind != CXType_Invalid) {
        return holds_mutable(element, seen, depth + 1);
    }
    if (type.kind != CXType_Record) {
        return false;
    }
    const CXCursor declaration = clang_getCanonicalCursor(clang_getTypeDeclaration(type));
    if (std::ranges::any_of(seen, [&](CXCursor known) { return clang_equalCursors(known, declaration) != 0; })) {
        return false;
    }
    seen.push_back(declaration);
    if (library_entity(declaration)) {
        for (int index = 0; index < clang_Type_getNumTemplateArguments(type); ++index) {
            if (holds_mutable(clang_Type_getTemplateArgumentAsType(type, static_cast<unsigned>(index)), seen,
                              depth + 1)) {
                return true;
            }
        }
        return false;
    }
    if (clang_Cursor_isNull(clang_getCursorDefinition(declaration)) != 0) {
        return true;
    }
    struct Walk {
        std::vector<CXCursor>* seen;
        unsigned depth;
        bool found;
    } walk{&seen, depth, false};
    clang_visitCXXBaseClasses(
        type,
        [](CXCursor base, CXClientData data) {
            auto& state = *static_cast<Walk*>(data);
            state.found = holds_mutable(clang_getCursorType(base), *state.seen, state.depth + 1);
            return state.found ? CXVisit_Break : CXVisit_Continue;
        },
        &walk);
    if (!walk.found) {
        clang_Type_visitFields(
            type,
            [](CXCursor field, CXClientData data) {
                auto& state = *static_cast<Walk*>(data);
                state.found = clang_CXXField_isMutable(field) != 0 ||
                              holds_mutable(clang_getCursorType(field), *state.seen, state.depth + 1);
                return state.found ? CXVisit_Break : CXVisit_Continue;
            },
            &walk);
    }
    return walk.found;
}

} // namespace

// Whether an access path of type `designated` may write the object it reaches:
// one not `const` may, and a `const` one may write a `mutable` member of it (C++
// [dcl.stc], SPEC.md CLASS-009). `const` alone is no evidence that storage is
// only read.
bool grants_write(CXType designated) {
    std::vector<CXCursor> seen;
    return clang_isConstQualifiedType(clang_getCanonicalType(designated)) == 0 || holds_mutable(designated, seen, 0);
}

// Whether an object of `type` has a member a `const` access path may write.
bool has_mutable_member(CXType type) {
    std::vector<CXCursor> seen;
    return holds_mutable(type, seen, 0);
}

// Whether the non-static member function `method` may write the object it is
// called on, whatever else it writes (SPEC.md CLASS-009).
bool may_write_object(CXCursor method) {
    if (clang_CXXMethod_isConst(method) == 0) {
        return true;
    }
    std::vector<CXCursor> seen;
    return holds_mutable(clang_getCursorType(enclosing_record(method)), seen, 0);
}

source::ParameterPassing passing_of(CXType written) {
    const auto canonical = clang_getCanonicalType(written);
    if (canonical.kind != CXType_LValueReference && canonical.kind != CXType_RValueReference)
        return source::ParameterPassing::Value;
    // A `const` reference to an object with a `mutable` member may write that
    // member, so it is no reference that only reads (SPEC.md CLASS-009).
    if (!grants_write(clang_getPointeeType(canonical)))
        return source::ParameterPassing::ConstReference;
    return canonical.kind == CXType_RValueReference ? source::ParameterPassing::RvalueReference
                                                    : source::ParameterPassing::MutableReference;
}

// Whether a parameter of type `written` is a reference to a `const` type.
bool reads_by_const_reference(CXType written) {
    const auto canonical = clang_getCanonicalType(written);
    return (canonical.kind == CXType_LValueReference || canonical.kind == CXType_RValueReference) &&
           clang_isConstQualifiedType(clang_getPointeeType(canonical)) != 0;
}

// Whether passing this parameter lets the callee write storage the caller can
// still name afterwards. A pointer is passed by value, so `passing_of` calls it
// `Value` and the parameter's own version is unaffected -- but the callee may
// write through it, and the caller's facts about the pointee do not survive
// that (SPEC.md 12.10 VERIFIED-040, VERIFIED-041). A pointer to const is
// excluded where the pointee holds no `mutable` member: writing through it is
// then not something the callee may do.
bool may_write_through(CXType written) {
    if (source::may_write(passing_of(written))) {
        return true;
    }
    const auto canonical = clang_getCanonicalType(written);
    if (canonical.kind == CXType_Pointer) {
        return grants_write(clang_getPointeeType(canonical));
    }
    // A span of non-const elements designates storage the callee may write,
    // as a pointer to non-const does, and nothing keeps that storage apart
    // from what the caller reads by another name (STDMODEL-017).
    return convert_type(canonical).representation.kind == source::RepresentationKind::Span &&
           grants_write(clang_Type_getTemplateArgumentAsType(canonical, 0));
}

// Whether a parameter passed by value designates caller storage, whatever the
// constness of what it designates: a pointer, or a span.
bool designates_storage(CXType written) {
    const auto canonical = clang_getCanonicalType(written);
    return canonical.kind == CXType_Pointer || source::is_sequence_view(convert_type(canonical).representation.kind);
}

// Whether an element place of a sequence is still the place its subscript
// names: formed at the generation of its sequence that is current (RFC 0020
// §4). One formed earlier is never matched again, so an access after the
// storage may have changed forms a place of its own and owes its bound anew,
// against the length current there.
bool generation_current(const Locals& locals, const Local& entry) {
    if (entry.destroyed)
        return false;
    if (!entry.formed_at)
        return true;
    const auto& generation = *entry.formed_at;
    if (generation.root >= locals.size())
        return false;
    const auto& root = locals[generation.root];
    return !root.destroyed && root.sequence.has_value() && root.version == generation.version;
}

std::optional<std::size_t> find_binding(const Locals& locals, CXCursor declaration, const std::vector<PlaceStep>& path,
                                        const std::vector<Expr>* index_terms) {
    for (std::size_t index = locals.size(); index > 0; --index) {
        const auto& candidate = locals[index - 1];
        if (!candidate.same_place(declaration, path, index_terms))
            continue;
        // Never skip a destroyed incarnation and find an older live one
        // with the same declaration. Sequence elements of obsolete but
        // still-live roots remain eligible for the generation check.
        if (candidate.destroyed)
            return std::nullopt;
        if (generation_current(locals, candidate))
            return index - 1;
    }
    return std::nullopt;
}

// Why using the view or element reference held in `binding` would use storage
// that may no longer exist, if it would (SPEC.md STDMODEL-015, RFC 0020 §4).
//
// Such a name was formed over a sequence's storage at one generation. Any
// operation that may reallocate, shrink, replace or end that storage gives the
// sequence a new one, and the storage the name designates may be gone: using
// it is undefined behavior, so it is refused rather than read as an unknown.
std::optional<std::string> stale_borrow(const Locals& locals, std::size_t binding) {
    if (binding >= locals.size())
        return "the storage binding is no longer in scope";
    const Local& entry = locals[binding];
    if (entry.destroyed)
        return "'" + entry.spelling + "' has ended its lifetime";
    if (entry.revoked.has_value())
        return entry.revoked;
    const bool untracked =
        entry.referent && (*entry.referent >= locals.size() || !generation_current(locals, locals[*entry.referent]));
    const auto untracked_storage = [&] {
        return "'" + entry.spelling + "' designates storage this body no longer tracks";
    };
    if (!entry.borrows.has_value()) {
        return untracked ? std::optional{untracked_storage()} : std::nullopt;
    }
    if (entry.borrows->root >= locals.size()) {
        return untracked_storage();
    }
    const Local& root = locals[entry.borrows->root];
    if (!root.destroyed && root.sequence.has_value() && root.version == entry.borrows->version) {
        return untracked ? std::optional{untracked_storage()} : std::nullopt;
    }
    const std::string what = entry.referent.has_value() ? "refers to an element of" : "views the storage of";
    const std::string since = root.sequence.has_value() && !root.sequence->invalidated.empty()
                                  ? root.sequence->invalidated
                                  : "an operation that may have replaced it";
    return "'" + entry.spelling + "' " + what + " '" + root.spelling +
           "', which may have been reallocated or ended by " + since +
           "; a view or element reference is used only while the storage it was formed over is unchanged "
           "(SPEC.md STDMODEL-015)";
}

std::optional<std::size_t> find_local(const Locals& locals, CXCursor declaration, const std::vector<PlaceStep>& path,
                                      const std::vector<Expr>* index_terms) {
    const auto binding = find_binding(locals, declaration, path, index_terms);
    if (!binding || stale_borrow(locals, *binding))
        return std::nullopt;
    const auto storage = locals[*binding].referent.value_or(*binding);
    if (storage >= locals.size() || !generation_current(locals, locals[storage]))
        return std::nullopt;
    return storage;
}

// Whether two index terms are one term read at one set of versions.
//
// A symbolic element place is the storage its index selects, so two symbolic
// subscripts name the same place only when their indices are the same value.
// Deciding that is what keeps `a[i]` and `a[j]` apart: sharing one place would
// make a write at one index a fact about the other, which is false wherever the
// indices differ (RFC 0014 §4).
//
// The comparison is structural and errs toward difference: a shape not decided
// here is reported as a different term, which gives the access its own place and
// leaves `may_alias` to invalidate it. That costs precision and never soundness.
// Versions are compared and source locations are not, because one term read
// twice is written twice but denotes one value only while nothing it reads has
// been written.
bool same_term(const Expr& lhs, const Expr& rhs) {
    if (lhs.type != rhs.type || lhs.node.index() != rhs.node.index()) {
        return false;
    }
    if (const auto* literal = std::get_if<IntLiteral>(&lhs.node)) {
        return literal->value == std::get<IntLiteral>(rhs.node).value;
    }
    if (const auto* parameter = std::get_if<ParameterRef>(&lhs.node)) {
        return parameter->index == std::get<ParameterRef>(rhs.node).index;
    }
    if (const auto* read = std::get_if<PlaceRef>(&lhs.node)) {
        const auto& other = std::get<PlaceRef>(rhs.node);
        return read->version == other.version && read->place == other.place;
    }
    if (const auto* binary = std::get_if<Binary>(&lhs.node)) {
        const auto& other = std::get<Binary>(rhs.node);
        return binary->op == other.op && same_terms(binary->operands, other.operands);
    }
    if (const auto* negation = std::get_if<Negation>(&lhs.node)) {
        return same_terms(negation->operands, std::get<Negation>(rhs.node).operands);
    }
    if (const auto* minus = std::get_if<Minus>(&lhs.node)) {
        return same_terms(minus->operands, std::get<Minus>(rhs.node).operands);
    }
    if (const auto* checked = std::get_if<InitializedRead>(&lhs.node)) {
        return same_terms(checked->operands, std::get<InitializedRead>(rhs.node).operands);
    }
    // The types are compared above, so one conversion of one term is one value.
    if (const auto* conversion = std::get_if<Conversion>(&lhs.node)) {
        return same_terms(conversion->operands, std::get<Conversion>(rhs.node).operands);
    }
    if (const auto* projection = std::get_if<Projection>(&lhs.node)) {
        const auto& other = std::get<Projection>(rhs.node);
        return projection->index == other.index && same_terms(projection->operands, other.operands);
    }
    if (const auto* element = std::get_if<Element>(&lhs.node)) {
        return same_terms(element->operands, std::get<Element>(rhs.node).operands);
    }
    if (const auto* conditional = std::get_if<Conditional>(&lhs.node)) {
        return same_terms(conditional->operands, std::get<Conditional>(rhs.node).operands);
    }
    // Two calls spelled alike are two evaluations, and nothing available here
    // says they produce one value.
    return false;
}

bool fixed_index(CXCursor index) {
    return clang_getCursorKind(index) == CXCursor_VarDecl;
}

std::vector<Expr> index_terms(const ResolvedAccess& access, const Signature& signature, const Locals& locals) {
    std::vector<Expr> terms;
    terms.reserve(access.symbolic_indices.size());
    for (std::size_t position = 0; position < access.symbolic_indices.size(); ++position) {
        const CXCursor index = access.symbolic_indices[position];
        if (!fixed_index(index)) {
            terms.push_back(build_expression(index, signature, locals, 0));
            continue;
        }
        // The indices a reference was bound at come first of the access's.
        const auto bound = std::ranges::find_if(locals.rbegin(), locals.rend(), [&](const Local& entry) {
            return entry.fixes_indices && clang_equalCursors(entry.declaration, index) != 0;
        });
        terms.push_back(bound != locals.rend() && position < bound->index_value.size()
                            ? bound->index_value[position]
                            : unsupported_expression(index, "reference '" +
                                                                bridge::take(clang_getCursorSpelling(index)) +
                                                                "' is not bound where it is used"));
    }
    return terms;
}

// The entry holding a tracked dereference of `pointer` at `version`, with the
// given projection path, if this body already tracks it.
//
// A symbolic path is matched on its index terms as well: the path alone records
// only that a step was symbolic, so every symbolic subscript of one pointee
// would otherwise be one place.
std::optional<std::size_t> find_deref(const Locals& locals, std::size_t pointer, std::uint32_t version,
                                      const std::vector<PlaceStep>& path, const std::vector<Expr>& index_terms) {
    for (std::size_t index = locals.size(); index > 0; --index) {
        const Local& candidate = locals[index - 1];
        if (candidate.pointer == std::optional{pointer} && candidate.pointer_version == version &&
            candidate.path == path && candidate.selected_at(index_terms)) {
            return index - 1;
        }
    }
    return std::nullopt;
}

// The tracked place an access names, if it is storage this body tracks.
//
// A dereference is not looked up by declaration: it is identified by the
// pointer and the version whose value it reads.
std::optional<std::size_t> tracked_place(CXCursor cursor, const Locals& locals, const Signature& signature) {
    const auto access = resolve_access(cursor);
    if (!access)
        return made_member(cursor, locals);
    const auto declaration = access->declaration;
    // A symbolic subscript names the storage its index selects, so the entry is
    // found by that term as well as by the path. Reading it here costs a second
    // lowering of the index and is what keeps `a[i]` and `a[j]` apart.
    const std::vector<Expr> terms = index_terms(*access, signature, locals);
    if (!access->dereferenced) {
        return find_local(locals, declaration, access->path, &terms);
    }
    if (const auto element = local_array_element(cursor, locals))
        return element;
    if (access->path.empty() && clang_getCursorKind(cursor) == CXCursor_UnaryOperator) {
        if (const auto target = bridge::local_scalar_target(locals, declaration))
            return target;
    }
    // A dereference entry records the pointer it came from, so it is found by
    // matching that pointer's declaration rather than by looking the pointer up
    // as tracked storage: a pointer parameter is not itself a modeled value.
    for (std::size_t index = locals.size(); index > 0; --index) {
        const Local& candidate = locals[index - 1];
        if (candidate.is_deref() && clang_equalCursors(candidate.declaration, declaration) != 0 &&
            candidate.path == access->path && candidate.selected_at(terms)) {
            return index - 1;
        }
    }
    return std::nullopt;
}

// The pointer a dereference place records for pointer `pointer`, and the
// version of it the place reads through: the tracked local holding it, or the
// parameter at its position, which is never written (`resolve_storage`).
std::optional<std::pair<std::size_t, std::uint32_t>> pointer_root(const Locals& locals,
                                                                  const std::vector<CXCursor>& parameters,
                                                                  CXCursor pointer) {
    if (const std::optional<std::size_t> tracked = find_local(locals, pointer)) {
        return std::pair{*tracked, locals[*tracked].version};
    }
    const auto at = std::ranges::find_if(
        parameters, [&](CXCursor candidate) { return clang_equalCursors(candidate, pointer) != 0; });
    if (at == parameters.end()) {
        return std::nullopt;
    }
    return std::pair{static_cast<std::size_t>(at - parameters.begin()), std::uint32_t{0}};
}

// The dereference place of the object pointer `pointer` designates, at `path`
// within it, formed earlier through the pointer's current version.
std::optional<std::size_t> pointee_place(const Locals& locals, const std::vector<CXCursor>& parameters,
                                         CXCursor pointer, const std::vector<PlaceStep>& path,
                                         const std::vector<Expr>& index_terms) {
    const auto root = pointer_root(locals, parameters, pointer);
    if (!root) {
        return std::nullopt;
    }
    return find_deref(locals, root->first, root->second, path, index_terms);
}

// The one read of tracked storage (SPEC.md 12.10, RFC 0014 §17 step 2).
//
// A read resolves a place to the version current where the read stands, and
// denotes the value that version was given. Every access form - a local, a
// member, an element, a reference's referent - reads through here, so no syntax
// gets a read rule of its own and a fact can never be attached to a spelling
// instead of to a version.
//
// A local declared without an initializer that this path does not know it has
// assigned may hold an indeterminate value, and reading one is undefined
// (SPEC.md DEFINEDBEHAVIOR-010), so the read carries what it owes: that the
// local's flag is true where the read is evaluated.
Expr read_place(const Locals& locals, std::size_t entry, CXCursor at) {
    Expr value = carried_value(locals, entry, at);
    if (locals[entry].assigned) {
        return value;
    }
    Expr checked;
    checked.type = value.type;
    checked.location = value.location;
    // Only a constructor's object has a member that may hold no value yet: a
    // place rooted in a class rather than in a variable (SPEC.md CONTRACT-011).
    // A parameter holds none where its function assigns it for its caller
    // (out_parameters.cpp).
    const CXCursorKind root = clang_getCursorKind(locals[entry].declaration);
    const bool member = root == CXCursor_StructDecl || root == CXCursor_ClassDecl || root == CXCursor_UnionDecl;
    InitializedRead::Site site = InitializedRead::Site::Local;
    if (member) {
        site = InitializedRead::Site::Member;
    } else if (locals[entry].left_by_constructor) {
        site = InitializedRead::Site::Constructed;
    } else if (root == CXCursor_ParmDecl) {
        site = InitializedRead::Site::Parameter;
    }
    checked.node = InitializedRead{{assigned_value(locals, entry, at), std::move(value)}, site};
    return checked;
}

// The element places of its array that the symbolic element place `element`
// may select: the tracked entries of the same object at its path, but for a
// constant element in place of each symbolic one, with those elements' indices.
std::vector<Selectable> selectable_elements(const Locals& locals, const Local& element) {
    std::vector<Selectable> selectable;
    const auto steps = static_cast<std::size_t>(std::ranges::count_if(
        element.path, [](const PlaceStep& step) { return step.kind == PlaceStep::Kind::SymbolicElement; }));
    if (!element.symbolic || element.is_deref() || steps == 0 || element.index_value.size() != steps) {
        return selectable;
    }
    for (std::size_t index = 0; index < locals.size(); ++index) {
        const Local& candidate = locals[index];
        if (candidate.symbolic || candidate.tracks_initialization || candidate.is_deref() ||
            candidate.referent.has_value() || candidate.path.size() != element.path.size() ||
            clang_equalCursors(candidate.declaration, element.declaration) == 0) {
            continue;
        }
        Selectable found{index, {}};
        bool selected = true;
        for (std::size_t step = 0; selected && step < element.path.size(); ++step) {
            if (element.path[step].kind == PlaceStep::Kind::SymbolicElement) {
                selected = candidate.path[step].kind == PlaceStep::Kind::Element;
                found.positions.push_back(candidate.path[step].index);
            } else {
                selected = candidate.path[step] == element.path[step];
            }
        }
        if (selected) {
            selectable.push_back(std::move(found));
        }
    }
    return selectable;
}

// Whether an element `element` may select holds an indeterminate value here. A
// symbolic place whose elements are not enumerated above may select any place
// of its object, so any of them unassigned counts; its flag is then false and
// the read is refused.
bool selects_unassigned(const Locals& locals, const Local& element) {
    const auto selectable = selectable_elements(locals, element);
    if (selectable.empty()) {
        return element.symbolic && std::ranges::any_of(locals, [&](const Local& candidate) {
                   return !candidate.assigned && !candidate.tracks_initialization &&
                          clang_equalCursors(candidate.declaration, element.declaration) != 0;
               });
    }
    return std::ranges::any_of(selectable, [&](const Selectable& found) { return !locals[found.entry].assigned; });
}

// Whether the place at `positions` of the arrays `element` indexes is the one
// `element` names: each of its indices selects that position.
Expr selects(const Local& element, const std::vector<std::uint32_t>& positions, CXCursor at) {
    std::optional<Expr> selected;
    for (std::size_t step = positions.size(); step > 0; --step) {
        const Expr& index = element.index_value[step - 1];
        Expr constant;
        constant.type = index.type;
        constant.location = presumed_location(clang_getCursorLocation(at));
        constant.node = IntLiteral{static_cast<std::int64_t>(positions[step - 1])};
        Expr here;
        here.type = boolean_type();
        here.location = constant.location;
        here.node = Binary{BinaryOp::Equal, {index, std::move(constant)}};
        if (selected.has_value()) {
            Expr both;
            both.type = boolean_type();
            both.location = here.location;
            both.node = Conditional{{std::move(here), std::move(*selected), boolean_literal(false, at)}};
            here = std::move(both);
        }
        selected = std::move(here);
    }
    return selected.has_value() ? std::move(*selected) : boolean_literal(true, at);
}

// Whether the local or element at `entry` has been assigned, as a value: true
// where the path knows it, and otherwise its flag. A symbolic element is
// assigned when the element its index selects is.
Expr assigned_value(const Locals& locals, std::size_t entry, CXCursor at) {
    const Local& place = locals[entry];
    if (place.assigned) {
        return boolean_literal(true, at);
    }
    if (place.initialization.has_value()) {
        return carried_value(locals, *place.initialization, at);
    }
    Expr chosen = boolean_literal(false, at);
    if (place.symbolic && !place.index_value.empty()) {
        const auto selectable = selectable_elements(locals, place);
        for (const Selectable& found : std::views::reverse(selectable)) {
            Expr choice;
            choice.type = boolean_type();
            choice.location = chosen.location;
            choice.node = Conditional{
                {selects(place, found.positions, at), assigned_value(locals, found.entry, at), std::move(chosen)}};
            chosen = std::move(choice);
        }
    }
    return chosen;
}

namespace {

bool unsigned_integer(const Type& type) {
    return type.kind == TypeKind::Int && !type.is_signed &&
           type.representation.kind == source::RepresentationKind::None;
}

// Whether `term` is one a selection may state again at each position without
// owing anything again: it reads only parameters, literals and versions
// established before `floor`, through projections, comparisons, and unsigned
// arithmetic and conversions, none of which C++ leaves undefined for any value
// (SPEC.md ARITH-006, ARITH-008). Anything else is not followed.
bool restated_freely(const Expr& term, std::uint32_t floor, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return false;
    }
    const auto operands_free = [&](const std::vector<Expr>& operands) {
        return std::ranges::all_of(operands,
                                   [&](const Expr& operand) { return restated_freely(operand, floor, depth + 1); });
    };
    return std::visit(
        [&](const auto& node) {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, ParameterRef> || std::is_same_v<Node, IntLiteral>) {
                return true;
            } else if constexpr (std::is_same_v<Node, PlaceRef>) {
                return node.version < floor;
            } else if constexpr (std::is_same_v<Node, Projection>) {
                using source::RepresentationKind;
                const auto product = [](const Expr& subject) {
                    const RepresentationKind kind = subject.type.representation.kind;
                    return kind == RepresentationKind::Record || kind == RepresentationKind::Pair ||
                           kind == RepresentationKind::Tuple || kind == RepresentationKind::Array ||
                           kind == RepresentationKind::StdArray;
                };
                return node.operands.size() == 1 && product(node.operands.front()) && operands_free(node.operands);
            } else if constexpr (std::is_same_v<Node, Conversion>) {
                return !node.stored && !node.enumerated && unsigned_integer(term.type) && operands_free(node.operands);
            } else if constexpr (std::is_same_v<Node, Binary>) {
                switch (node.op) {
                    case BinaryOp::Add:
                    case BinaryOp::Sub:
                    case BinaryOp::Mul:
                    case BinaryOp::BitAnd:
                    case BinaryOp::BitOr:
                    case BinaryOp::BitXor:
                        return unsigned_integer(term.type) && operands_free(node.operands);
                    // A quotient or a remainder by a literal that is not zero,
                    // and a shift by a literal count below the width, are
                    // defined for every value too: what each owes is decided
                    // by its literal alone.
                    case BinaryOp::Div:
                    case BinaryOp::Rem:
                    case BinaryOp::ShiftLeft:
                    case BinaryOp::ShiftRight: {
                        if (node.operands.size() != 2 || !unsigned_integer(term.type) ||
                            !unsigned_integer(node.operands.front().type)) {
                            return false;
                        }
                        const auto* literal = std::get_if<IntLiteral>(&node.operands.back().node);
                        if (literal == nullptr || literal->value <= 0) {
                            return false;
                        }
                        const bool shift = node.op == BinaryOp::ShiftLeft || node.op == BinaryOp::ShiftRight;
                        const auto width = static_cast<std::int64_t>(node.operands.front().type.width);
                        return (!shift || literal->value < width) &&
                               restated_freely(node.operands.front(), floor, depth + 1);
                    }
                    default:
                        return false;
                }
            } else {
                return false;
            }
        },
        term.node);
}

// Whether every position below `extent` is a value of the index type `index`.
bool indexes_every_position(const Type& index, std::uint64_t extent) {
    if (index.kind != TypeKind::Int || index.width == 0 || index.width > 64 || extent == 0) {
        return false;
    }
    const unsigned bits = index.is_signed ? index.width - 1U : index.width;
    return bits >= 64 || extent - 1 <= (std::uint64_t{1} << bits) - 1;
}

} // namespace

// The value the symbolic element place `element` holds where it is formed: the
// element its indices select, as the tracked place at that position holds it
// (C++ [expr.sub], SPEC.md STORAGE-005). One conditional per position, compared
// in the order an element observation of an array value states it, so a read in
// the body and a read in a clause select alike. The bound of each index is owed
// separately where the place is formed.
//
// It is stated only where it is exactly that element: every position of every
// array the place selects in is tracked, each by one current place of the
// element's own unrefined scalar type, and the indices and every version read
// stand before `floor`, where the binding giving the place this value stands.
// Elsewhere the place is left unknown, which states nothing false.
std::optional<Expr> selected_value(const Locals& locals, const Local& element,
                                   const std::vector<std::uint64_t>& extents, std::uint32_t floor, CXCursor at) {
    const Type& type = element.type;
    const bool scalar = type.kind == TypeKind::Int || type.kind == TypeKind::Bool;
    if (!element.symbolic || element.is_deref() || element.formed_at.has_value() || !scalar ||
        !type.refinements.empty() || type.bit_width != 0 || element.index_value.size() != extents.size()) {
        return std::nullopt;
    }
    std::uint64_t positions = 1;
    for (std::size_t step = 0; step < extents.size(); ++step) {
        if (!indexes_every_position(element.index_value[step].type, extents[step]) ||
            !restated_freely(element.index_value[step], floor, 0) || extents[step] > kMaxTrackedLeaves / positions) {
            return std::nullopt;
        }
        positions *= extents[step];
    }
    // The latest entry at each position is the place a read there finds.
    std::map<std::vector<std::uint32_t>, std::size_t> held;
    for (const Selectable& found : selectable_elements(locals, element)) {
        const auto [at_position, inserted] = held.emplace(found.positions, found.entry);
        if (!inserted) {
            at_position->second = std::max(at_position->second, found.entry);
        }
    }
    if (held.size() != positions) {
        return std::nullopt;
    }
    for (const auto& [position, entry] : held) {
        const Local& place = locals[entry];
        for (std::size_t step = 0; step < position.size(); ++step) {
            if (position[step] >= extents[step]) {
                return std::nullopt;
            }
        }
        if (place.destroyed || place.version >= floor || !(place.type == type)) {
            return std::nullopt;
        }
    }
    std::optional<Expr> selected;
    for (const auto& [position, entry] : std::views::reverse(held)) {
        Expr value = carried_value(locals, entry, at);
        if (!selected.has_value()) {
            selected = std::move(value);
            continue;
        }
        Expr either;
        either.type = type;
        either.location = value.location;
        either.node = Conditional{{selects(element, position, at), std::move(value), std::move(*selected)}};
        selected = std::move(either);
    }
    return selected;
}

// The value the element place `reached` holds after a write of `version` to the
// element place `written` of the same array, where at least one of them is
// selected at a term: the value written where the two are one element, and the
// one it held where they are not (C++ [expr.ass], SPEC.md 12.10). They are one
// element where every index selecting at a term equals what the other selects at
// that step; every other step of the two paths is the same member or element,
// or the write would not reach it.
//
// It is stated only for two places of one declaration holding one unrefined
// scalar type, whose indices are restated freely before `floor`. Any other place
// a write may reach is left unknown, as `may_alias` leaves it.
std::optional<Expr> stored_value(const Locals& locals, std::size_t written, std::uint32_t version, std::size_t reached,
                                 std::uint32_t floor, CXCursor at) {
    const Local& target = locals[written];
    const Local& other = locals[reached];
    const Type& type = target.type;
    const bool scalar = type.kind == TypeKind::Int || type.kind == TypeKind::Bool;
    const auto terms = [](const Local& place) {
        return static_cast<std::size_t>(std::ranges::count_if(
            place.path, [](const PlaceStep& step) { return step.kind == PlaceStep::Kind::SymbolicElement; }));
    };
    if (!scalar || !type.refinements.empty() || type.bit_width != 0 || !(other.type == type) || target.is_deref() ||
        other.is_deref() || target.formed_at.has_value() || other.formed_at.has_value() ||
        clang_equalCursors(target.declaration, other.declaration) == 0 || target.path.size() != other.path.size() ||
        target.index_value.size() != terms(target) || other.index_value.size() != terms(other)) {
        return std::nullopt;
    }
    const auto equal = [&](Expr lhs, Expr rhs) {
        Expr here;
        here.type = boolean_type();
        here.location = presumed_location(clang_getCursorLocation(at));
        here.node = Binary{BinaryOp::Equal, {std::move(lhs), std::move(rhs)}};
        return here;
    };
    const auto constant = [&](const Expr& index, std::uint32_t position) -> std::optional<Expr> {
        if (!indexes_every_position(index.type, std::uint64_t{position} + 1)) {
            return std::nullopt;
        }
        Expr literal;
        literal.type = index.type;
        literal.location = index.location;
        literal.node = IntLiteral{static_cast<std::int64_t>(position)};
        return equal(index, std::move(literal));
    };
    std::optional<Expr> same;
    std::size_t target_term = 0;
    std::size_t other_term = 0;
    for (std::size_t step = 0; step < target.path.size(); ++step) {
        const PlaceStep& taken = target.path[step];
        const PlaceStep& beside = other.path[step];
        const bool target_symbolic = taken.kind == PlaceStep::Kind::SymbolicElement;
        const bool other_symbolic = beside.kind == PlaceStep::Kind::SymbolicElement;
        if (!target_symbolic && !other_symbolic) {
            if (taken.kind != beside.kind || taken.index != beside.index) {
                return std::nullopt;
            }
            continue;
        }
        if (taken.kind == PlaceStep::Kind::Field || beside.kind == PlaceStep::Kind::Field) {
            return std::nullopt;
        }
        std::optional<Expr> here;
        if (target_symbolic && other_symbolic) {
            const Expr& lhs = target.index_value[target_term++];
            const Expr& rhs = other.index_value[other_term++];
            if (!(lhs.type == rhs.type) || lhs.type.kind != TypeKind::Int || !restated_freely(lhs, floor, 0) ||
                !restated_freely(rhs, floor, 0)) {
                return std::nullopt;
            }
            here = equal(lhs, rhs);
        } else {
            const Expr& index = target_symbolic ? target.index_value[target_term++] : other.index_value[other_term++];
            if (!restated_freely(index, floor, 0)) {
                return std::nullopt;
            }
            here = constant(index, target_symbolic ? beside.index : taken.index);
        }
        if (!here.has_value()) {
            return std::nullopt;
        }
        if (same.has_value()) {
            Expr both;
            both.type = boolean_type();
            both.location = here->location;
            both.node = Conditional{{std::move(*here), std::move(*same), boolean_literal(false, at)}};
            here = std::move(both);
        }
        same = std::move(here);
    }
    if (!same.has_value()) {
        return std::nullopt;
    }
    Expr stored;
    stored.type = type;
    stored.location = presumed_location(clang_getCursorLocation(at));
    stored.node = PlaceRef{version, place_of(locals, written)};
    Expr value;
    value.type = type;
    value.location = stored.location;
    value.node = Conditional{{std::move(*same), std::move(stored), carried_value(locals, reached, at)}};
    return value;
}

Type boolean_type() {
    Type type;
    type.kind = TypeKind::Bool;
    type.spelling = "bool";
    return type;
}

Expr boolean_literal(bool value, CXCursor at) {
    Expr literal;
    literal.type = boolean_type();
    literal.location = presumed_location(clang_getCursorLocation(at));
    literal.node = IntLiteral{value ? 1 : 0};
    return literal;
}

// The version `entry` holds here, read without what a read of it owes: what a
// loop carries in or on, and a local's initialization flag.
Expr carried_value(const Locals& locals, std::size_t entry, CXCursor at) {
    Expr expr;
    expr.type = locals[entry].type;
    expr.location = presumed_location(clang_getCursorLocation(at));
    expr.node = PlaceRef{locals[entry].version, place_of(locals, entry)};
    return expr;
}

} // namespace cppl::clangbridge::detail
