#include "access.hpp"

#include "call_objects.hpp"
#include "collect.hpp"
#include "constant_values.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/source/representation.hpp"
#include "decompositions.hpp"
#include "places.hpp"
#include "product_types.hpp"
#include "refused_casts.hpp"
#include "sequences.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// How an access names storage (SPEC.md 12.10, RFC 0014): the place a tracked
// entry denotes, how a parameter's type passes storage, the one resolver every
// access form walks, the lookup of a tracked place and the one read.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::record_fields;
using bridge::strip_parens;

// A field's position among its record's data members, counted the same way the
// representation's components are, so a component index and a field index
// denote the same member. A bit-field is a place of its own, holding the values
// of its width (bit_fields.cpp).
std::optional<std::uint32_t> field_index_of(CXCursor field) {
    const CXCursor record = clang_getCursorSemanticParent(field);
    if (clang_getCursorKind(record) == CXCursor_UnionDecl)
        return std::nullopt;
    // Counted over the record's type, by the same walk that builds the
    // components, so a component index and a field index stay the same number
    // for an instantiated class template as for an ordinary record.
    const auto fields = record_fields(clang_getCursorType(record));
    for (std::size_t index = 0; index < fields.size(); ++index)
        if (clang_equalCursors(fields[index], field) != 0)
            return static_cast<std::uint32_t>(index);
    return std::nullopt;
}

namespace {

// The class an object of type `type`, or the one it points to, is of.
CXType object_class_type(CXType type) {
    type = clang_getCanonicalType(type);
    return type.kind == CXType_Pointer ? clang_getCanonicalType(clang_getPointeeType(type)) : type;
}

} // namespace

// A field's position among the members of the object `object` names, which
// may be of a class deriving from the field's: a member of a base the class
// holds the members of is the class's member where `base_positions` lists it
// (SPEC.md CLASS-015). Clang may convert the object, or the pointer to it, to
// the base beneath the access, so the object is read beneath that conversion.
std::optional<std::uint32_t> field_index_of(CXCursor field, CXCursor object) {
    if (auto pointer = bridge::base_pointer_origin(object))
        object = *pointer;
    const std::optional<std::uint32_t> own = field_index_of(field);
    if (!own.has_value()) {
        return std::nullopt;
    }
    const CXType type = object_class_type(clang_getCursorType(strip_parens(object)));
    const CXCursor parent = clang_getCanonicalCursor(clang_getCursorSemanticParent(field));
    if (type.kind != CXType_Record ||
        clang_equalCursors(clang_getCanonicalCursor(clang_getTypeDeclaration(type)), parent) != 0) {
        return own;
    }
    const std::optional<std::vector<std::size_t>> positions = bridge::base_positions(clang_getCursorType(parent), type);
    if (!positions.has_value() || *own >= positions->size()) {
        // A common nonvirtual base is ambiguous as a whole. In a
        // qualified access Clang exposes both implicit conversions,
        // from the complete object to the selected branch and from
        // that branch to the declaring class. Compose those maps.
        const auto via = bridge::upcast_operand(object);
        if (!via || !bridge::upcast_operand(*via) ||
            !clang_equalCursors(clang_getCanonicalCursor(clang_getTypeDeclaration(clang_getCursorType(object))),
                                parent))
            return std::nullopt;
        const auto branch = clang_getCursorType(*via);
        const auto inner = bridge::base_positions(clang_getCursorType(parent), branch);
        const auto outer = bridge::base_positions(branch, type);
        if (inner && outer && *own < inner->size() && (*inner)[*own] < outer->size())
            return static_cast<std::uint32_t>((*outer)[(*inner)[*own]]);
        return std::nullopt;
    }
    return static_cast<std::uint32_t>((*positions)[*own]);
}

std::optional<std::uint64_t> element_count(CXType array) {
    array = clang_getCanonicalType(array);
    if (array.kind == CXType_ConstantArray) {
        const long long count = clang_getArraySize(array);
        return count < 0 ? std::nullopt : std::optional{static_cast<std::uint64_t>(count)};
    }
    const CXCursor record = clang_getTypeDeclaration(array);
    if (array.kind != CXType_Record || library_kind(record) != source::RepresentationKind::StdArray ||
        clang_Cursor_getTemplateArgumentKind(record, 1) != CXTemplateArgumentKind_Integral) {
        return std::nullopt;
    }
    return clang_Cursor_getTemplateArgumentUnsignedValue(record, 1);
}

namespace {

// The steps that select at a term, numbered in the order the path takes them,
// so one storage selected at the same terms has one path however it is named.
void number_symbolic_steps(std::vector<PlaceStep>& path) {
    std::uint32_t next = 0;
    for (PlaceStep& step : path) {
        if (step.kind == PlaceStep::Kind::SymbolicElement) {
            step.symbol = next++;
        }
    }
}

} // namespace

// The place a tracked entry denotes, as the VIR node carries it.
//
// The root identifies the object, so every place projected out of one object
// shares its root and the path distinguishes the members. The id is the index
// of the entry that roots the object: the first entry declaring it, which is
// stable for the lowering of one body. A reference resolves to its referent
// first, because a write through it is a write to that storage (SPEC.md 12.9).
Place place_of(const Locals& locals, std::size_t entry) {
    const std::size_t storage = locals[entry].referent.value_or(entry);
    // A dereference is rooted in the pointer it dereferences, not in a
    // declaration, and is distinguished by the pointer version it read.
    if (const std::optional<std::size_t>& pointer = locals[storage].pointer; pointer.has_value()) {
        Place place;
        place.root.kind = PlaceRoot::Kind::Deref;
        place.root.id = static_cast<std::uint32_t>(*pointer);
        place.root.version = locals[storage].pointer_version;
        place.path = locals[storage].path;
        place.spelling = locals[entry].spelling;
        return place;
    }
    std::size_t root = storage;
    for (std::size_t index = 0; index < locals.size() && !locals[storage].tracks_initialization; ++index) {
        if (clang_equalCursors(locals[index].declaration, locals[storage].declaration) != 0 &&
            !locals[index].referent.has_value() && !locals[index].tracks_initialization) {
            root = index;
            break;
        }
    }
    Place place;
    place.root.kind = locals[storage].external ? PlaceRoot::Kind::Parameter : PlaceRoot::Kind::Local;
    place.root.id = static_cast<std::uint32_t>(root);
    place.path = locals[storage].path;
    place.spelling = locals[entry].spelling;
    return place;
}

// What the reference type `written` refers to, as it is written there, however
// the reference itself is spelled: by an alias, a specialization of an alias
// template, a template parameter or `decltype`. Canonicalizing first would
// discard the refinement attached to the type referred to.
CXType reference_value_type(CXType written) {
    const CXTypeKind kind = clang_getCanonicalType(written).kind;
    return kind == CXType_LValueReference || kind == CXType_RValueReference
               ? clang_getNonReferenceType(written)
               : CXType{CXType_Invalid, {nullptr, nullptr}};
}

// The canonical declaration of the class `member` is declared in: the identity
// the implicit object of a member function, and a member named without an
// object, resolve to.
CXCursor enclosing_record(CXCursor member) {
    return clang_getCanonicalCursor(clang_getCursorSemanticParent(member));
}

namespace {

// Where `location` is in the file holding it, and that file.
std::pair<CXFile, unsigned> file_offset(CXSourceLocation location) {
    CXFile file = nullptr;
    unsigned offset = 0;
    clang_getExpansionLocation(location, &file, nullptr, nullptr, &offset);
    return {file, offset};
}

// The class whose object `this` points to where the expression `at` stands:
// that of the innermost class definition or member function holding it, the
// member function's class where it is defined outside its class, and none in a
// function that is no member ([expr.prim.this], [class.mfct.non.static]). A
// lambda is no class definition here, so `this` in one is its enclosing member
// function's. libclang names no declaration an expression stands in, so each
// is found by where Clang reports its extent, descending only into those
// holding `at`, statements included, so a local class is found.
std::optional<CXCursor> enclosing_object_class(CXCursor at) {
    const auto [file, offset] = file_offset(clang_getCursorLocation(at));
    if (file == nullptr) {
        return std::nullopt;
    }
    struct Search {
        CXFile file = nullptr;
        unsigned offset = 0;
        std::optional<CXCursor> found;
    } search{file, offset, std::nullopt};
    const bool complete = visit_declarations(
        nullptr, clang_Cursor_getTranslationUnit(at),
        [](CXCursor child, CXCursor, CXClientData data) {
            auto& state = *static_cast<Search*>(data);
            const CXSourceRange extent = clang_getCursorExtent(child);
            const auto [begin_file, begin] = file_offset(clang_getRangeStart(extent));
            const auto [end_file, end] = file_offset(clang_getRangeEnd(extent));
            if (clang_File_isEqual(begin_file, state.file) == 0 || clang_File_isEqual(end_file, state.file) == 0 ||
                state.offset < begin || state.offset > end) {
                return CXChildVisit_Continue;
            }
            switch (clang_getCursorKind(child)) {
                case CXCursor_StructDecl:
                case CXCursor_ClassDecl:
                case CXCursor_UnionDecl:
                case CXCursor_ClassTemplate:
                case CXCursor_ClassTemplatePartialSpecialization:
                    state.found = clang_getCanonicalCursor(child);
                    break;
                case CXCursor_CXXMethod:
                case CXCursor_Constructor:
                case CXCursor_Destructor:
                case CXCursor_ConversionFunction:
                case CXCursor_FunctionTemplate:
                case CXCursor_FunctionDecl: {
                    const CXCursor parent = clang_getCursorSemanticParent(child);
                    const CXCursorKind kind = clang_getCursorKind(parent);
                    const bool member = kind == CXCursor_StructDecl || kind == CXCursor_ClassDecl ||
                                        kind == CXCursor_UnionDecl || kind == CXCursor_ClassTemplate ||
                                        kind == CXCursor_ClassTemplatePartialSpecialization;
                    state.found = member ? std::optional<CXCursor>{clang_getCanonicalCursor(parent)} : std::nullopt;
                    break;
                }
                default:
                    break;
            }
            return CXChildVisit_Recurse;
        },
        &search);
    return complete ? search.found : std::nullopt;
}
} // namespace

// The class whose object `member`, a data member or a member function named at
// `at` without an object, is one of. The body of an instantiated member stands
// where its class template is written, so what encloses it there is the
// template's own class, and the object is of the specialization of it that
// `member` is declared in. One declared in another class, a base, does not say
// which specialization the body is of, and none is named.
std::optional<CXCursor> implicit_object_class(CXCursor at, CXCursor member) {
    const std::optional<CXCursor> written = enclosing_object_class(at);
    if (!written.has_value()) {
        return std::nullopt;
    }
    const CXCursor owner = enclosing_record(member);
    const CXCursor pattern = clang_getSpecializedCursorTemplate(owner);
    if (clang_Cursor_isNull(pattern) == 0 && clang_equalCursors(clang_getCanonicalCursor(pattern), *written) != 0) {
        return owner;
    }
    for (CXCursor scope = *written;
         clang_Cursor_isNull(scope) == 0 && clang_isDeclaration(clang_getCursorKind(scope)) != 0;
         scope = clang_getCursorSemanticParent(scope)) {
        const CXCursorKind kind = clang_getCursorKind(scope);
        if (kind == CXCursor_ClassTemplate || kind == CXCursor_ClassTemplatePartialSpecialization) {
            return std::nullopt;
        }
    }
    return written;
}

CXCursor original_base_object(CXCursor cursor) {
    if (auto pointer = bridge::base_pointer_origin(cursor))
        return *pointer;
    return strip_parens(cursor);
}

std::optional<CXCursor> original_this_record(CXCursor cursor) {
    return this_record(original_base_object(cursor));
}

// The constant element index a subscript selects, when it is decided to be one
// (constant_values.cpp).
//
// A variable index selects no single element, so it becomes a symbolic element
// step instead (RFC 0014 §17 step 7). The two are different place kinds
// because a constant index is decided and a symbolic one is not: two symbolic
// elements are disjoint only when their indices are proved unequal.
std::optional<std::uint32_t> constant_index_of(CXCursor subscript) {
    const std::optional<source::RefinementIndex> index = constant_value(subscript);
    if (!index || index->negative() || index->magnitude() > std::numeric_limits<std::uint32_t>::max())
        return std::nullopt;
    return static_cast<std::uint32_t>(index->magnitude());
}

// The class `this` designates an object of, where `cursor` is `this` itself.
std::optional<CXCursor> this_record(CXCursor cursor) {
    if (clang_getCursorKind(strip_parens(cursor)) != CXCursor_CXXThisExpr) {
        return std::nullopt;
    }
    const CXType pointee = clang_getPointeeType(clang_getCanonicalType(clang_getCursorType(strip_parens(cursor))));
    return clang_getCanonicalCursor(clang_getTypeDeclaration(pointee));
}

namespace {

// The expression a reference local of class or array type is bound by, where
// that names an object of the very type the reference refers to: the reference
// then is another name for that object for as long as it exists, since nothing
// binds it again (C++ [dcl.ref], [dcl.init.ref]). One bound to a temporary
// names an object of its own. A base binding needs a separate check that
// the paths of all its fields are unchanged in the complete object.
std::optional<CXCursor> binding_expression(CXCursor declaration) {
    if (clang_getCursorKind(declaration) != CXCursor_VarDecl ||
        clang_Cursor_hasVarDeclGlobalStorage(declaration) != 0 || clang_getCursorTLSKind(declaration) != CXTLS_None) {
        return std::nullopt;
    }
    const CXType written = clang_getCanonicalType(clang_getCursorType(declaration));
    if (written.kind != CXType_LValueReference && written.kind != CXType_RValueReference) {
        return std::nullopt;
    }
    const auto unqualified = [](CXType type) {
        return clang_getUnqualifiedType(clang_getCanonicalType(type));
    };
    const CXType referenced = unqualified(clang_getPointeeType(written));
    if (referenced.kind == CXType_Record) {
        const CXCursor record = clang_getTypeDeclaration(referenced);
        const source::RepresentationKind family = library_kind(record);
        if (clang_getCursorKind(record) == CXCursor_UnionDecl ||
            (!source::has_fields(family) && family != source::RepresentationKind::StdArray)) {
            return std::nullopt;
        }
    } else if (referenced.kind != CXType_ConstantArray) {
        return std::nullopt;
    }
    const CXCursor initializer = clang_Cursor_getVarDeclInitializer(declaration);
    if (clang_Cursor_isNull(initializer) != 0 || is_prvalue(initializer)) {
        return std::nullopt;
    }
    // CLASS-022/023. A const reference to a base of a named const local
    // reuses the local's storage only if each base path already has its
    // exact index there. Never assume a prefix from the order of bases.
    if (written.kind == CXType_LValueReference && clang_isConstQualifiedType(clang_getPointeeType(written))) {
        if (const auto derived = bridge::upcast_operand(initializer)) {
            const auto object = strip_parens(*derived);
            const auto source = clang_getCursorReferenced(object);
            const auto type = clang_getCanonicalType(clang_getCursorType(source));
            if (clang_getCursorKind(object) != CXCursor_DeclRefExpr ||
                clang_getCursorKind(source) != CXCursor_VarDecl || clang_Cursor_hasVarDeclGlobalStorage(source) != 0 ||
                type.kind != CXType_Record || !clang_isConstQualifiedType(type) || clang_isVolatileQualifiedType(type))
                return std::nullopt;
            const auto positions = bridge::base_positions(referenced, type);
            if (!positions || positions->empty())
                return std::nullopt;
            for (std::size_t index = 0; index < positions->size(); ++index)
                if ((*positions)[index] != index)
                    return std::nullopt;
            return object;
        }
    }
    const auto names_one = [&](CXCursor expression) {
        return clang_equalTypes(unqualified(clang_getCursorType(expression)), referenced) != 0;
    };
    // SPEC: MEM-004, MEM-006. A cast naming the same object changes
    // neither the lifetime nor which storage the destructor will read.
    const auto designated = [](CXCursor value) {
        if (const auto source = named_reference_source(strip_parens(value)))
            return *source;
        return designated_object(value);
    };
    CXCursor named = designated(initializer);
    // `T& r{o}` binds the one object its list names (C++ [dcl.init.list]).
    if (clang_getCursorKind(named) == CXCursor_InitListExpr) {
        const std::vector<CXCursor> elements = children_of(named);
        if (elements.size() != 1 || !names_one(elements.front()) || is_prvalue(elements.front())) {
            return std::nullopt;
        }
        named = designated(elements.front());
    }
    if (!names_one(named)) {
        return std::nullopt;
    }
    return named;
}

std::optional<ResolvedAccess> resolve_through(CXCursor cursor, unsigned followed);

// The object `declaration` names: a local, a parameter, the implicit object or
// what a pointer designates, or a member or an element of one. An element
// selected at a term is the one its index selected where the reference was
// bound, so the reference stands for that index: a later access has the value
// the index had there, never the one it has where the access stands.
std::optional<BoundObject> bound_through(CXCursor declaration, unsigned followed) {
    if (followed > kMaxPlaceDepth) {
        return std::nullopt;
    }
    const std::optional<CXCursor> named = binding_expression(declaration);
    if (!named || selects_sequence_element(*named)) {
        return std::nullopt;
    }
    std::optional<ResolvedAccess> access = resolve_through(*named, followed + 1);
    if (!access) {
        return std::nullopt;
    }
    std::ranges::fill(access->symbolic_indices, declaration);
    return BoundObject{*named, std::move(*access)};
}

} // namespace

// That storage lasts no longer than the generation it is read at
// (STDMODEL-015).
bool selects_sequence_element(CXCursor cursor) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        cursor = strip_parens(cursor);
        if (const std::optional<SequenceCall> call = sequence_call(cursor)) {
            if (source::is_sequence(call->family) || clang_Cursor_isNull(call->object) != 0) {
                return true;
            }
            cursor = call->object;
            continue;
        }
        if (const std::optional<ComponentAccess> component = component_access(cursor)) {
            cursor = component->object;
            continue;
        }
        const CXCursorKind kind = clang_getCursorKind(cursor);
        const std::vector<CXCursor> children = children_of(cursor);
        if ((kind != CXCursor_MemberRefExpr && kind != CXCursor_ArraySubscriptExpr) || children.empty()) {
            return false;
        }
        cursor = children.front();
    }
    return true;
}

std::optional<BoundObject> bound_object(CXCursor declaration) {
    return bound_through(declaration, 0);
}

CXCursor referenced_object(CXCursor cursor) {
    for (std::size_t followed = 0; followed <= kMaxPlaceDepth; ++followed) {
        const CXCursor name = strip_parens(cursor);
        if (clang_getCursorKind(name) != CXCursor_DeclRefExpr) {
            break;
        }
        const std::optional<BoundObject> bound = bound_object(clang_getCursorReferenced(name));
        if (!bound || bound->selected()) {
            break;
        }
        cursor = bound->named;
    }
    return cursor;
}

std::optional<ResolvedAccess> resolve_access(CXCursor cursor) {
    return resolve_through(cursor, 0);
}

namespace {

std::optional<ResolvedAccess> resolve_through(CXCursor cursor, unsigned followed) {
    std::vector<PlaceStep> path;
    std::vector<CXCursor> symbolic;
    std::vector<std::optional<std::uint64_t>> extents;
    bool dereferenced = false;
    // How many steps the subscript on a pointer, where there is one, follows.
    std::optional<std::size_t> region;
    bool library_array = false;
    CXCursor selected = clang_getNullCursor();
    const auto step = [&](PlaceStep taken, std::optional<std::uint64_t> extent) {
        path.push_back(taken);
        extents.push_back(extent);
    };
    const auto element = [&](CXCursor index, std::optional<std::uint64_t> extent) {
        if (const auto position = constant_index_of(index)) {
            step(PlaceStep{PlaceStep::Kind::Element, *position, 0}, extent);
            return;
        }
        // A symbolic index selects an element this implementation cannot
        // decide. It is still one place -- its term says which element -- and
        // it is disjoint from another element only where that is proved (RFC
        // 0014 §4, §17 step 7).
        step(PlaceStep{PlaceStep::Kind::SymbolicElement, 0, 0}, extent);
        symbolic.push_back(index);
    };
    const auto member = [&](CXCursor field, std::uint32_t position) {
        if (clang_Cursor_isNull(selected) != 0) {
            selected = field;
        }
        step(PlaceStep{PlaceStep::Kind::Field, position}, std::nullopt);
    };
    // The data member the implicit object was reached through last, whose class
    // is the object's: a member of a base class names the base, never the
    // derived object the conversion started from.
    CXCursor outermost_field = clang_getNullCursor();
    // The path is built outermost-first and reversed at the end, so the
    // symbolic indices are reversed with it to stay in step order.
    const auto in_step_order = [&] {
        std::ranges::reverse(path);
        std::ranges::reverse(symbolic);
        std::ranges::reverse(extents);
        number_symbolic_steps(path);
    };
    const auto finish = [&](CXCursor object, bool through_pointer) {
        const bool indexes_region = region.has_value() && *region + 1 == path.size();
        in_step_order();
        return ResolvedAccess{object,          std::move(path),
                              through_pointer, std::move(symbolic),
                              false,           clang_getCursorReferenced(object),
                              indexes_region,  library_array,
                              selected,        std::move(extents)};
    };
    // An access rooted in the implicit object. Its class is the one the member
    // written next to it belongs to, or, for `*this` alone, the one `this`
    // points to.
    const auto finish_receiver = [&](CXCursor at, std::optional<CXCursor> record) {
        in_step_order();
        CXCursor root = clang_Cursor_isNull(outermost_field) == 0 ? enclosing_record(outermost_field)
                                                                  : record.value_or(clang_getNullCursor());
        if (clang_Cursor_isNull(root) != 0) {
            return std::optional<ResolvedAccess>{};
        }
        // A member of a base the implicit object's class holds the members of
        // is the class's own member where `base_positions` lists it. The class
        // is the one `this` points to, written or not: for `x` alone, the one
        // the member function holding the access is declared in.
        if (clang_Cursor_isNull(outermost_field) == 0 && !path.empty() && path.front().kind == PlaceStep::Kind::Field) {
            std::optional<CXCursor> object_class;
            if (record.has_value()) {
                object_class = clang_getCanonicalCursor(*record);
            } else {
                object_class = implicit_object_class(at, outermost_field);
            }
            if (!object_class.has_value()) {
                return std::optional<ResolvedAccess>{};
            }
            if (clang_equalCursors(*object_class, root) == 0) {
                const std::optional<std::vector<std::size_t>> positions =
                    bridge::base_positions(clang_getCursorType(root), clang_getCursorType(*object_class));
                if (!positions.has_value() || path.front().index >= positions->size()) {
                    return std::optional<ResolvedAccess>{};
                }
                path.front().index = static_cast<std::uint32_t>((*positions)[path.front().index]);
                root = *object_class;
            }
        }
        return std::optional<ResolvedAccess>{ResolvedAccess{at, std::move(path), false, std::move(symbolic), true, root,
                                                            false, library_array, selected, std::move(extents)}};
    };
    // The access continued into the object `reached` names.
    const auto within = [&](ResolvedAccess reached) -> std::optional<ResolvedAccess> {
        if (dereferenced && (reached.receiver || reached.dereferenced)) {
            return std::nullopt;
        }
        in_step_order();
        reached.path.insert(reached.path.end(), path.begin(), path.end());
        number_symbolic_steps(reached.path);
        reached.dereferenced = reached.dereferenced || dereferenced;
        reached.symbolic_indices.insert(reached.symbolic_indices.end(), symbolic.begin(), symbolic.end());
        reached.extents.insert(reached.extents.end(), extents.begin(), extents.end());
        reached.library_array = reached.library_array || library_array;
        if (clang_Cursor_isNull(selected) == 0) {
            reached.field = selected;
        }
        return reached;
    };
    cursor = strip_parens(cursor);
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        const auto kind = clang_getCursorKind(cursor);
        if (kind == CXCursor_DeclRefExpr) {
            // [dcl.struct.bind], CONSTRUCT-112. A record member named
            // through a reference decomposition keeps its entire path.
            // Follow it inside the same bounded walk as explicit a.b.c.
            const auto binding = clang_getCursorReferenced(cursor);
            if (clang_getCursorKind(binding) == CXCursor_UnexposedDecl &&
                clang_getCanonicalType(clang_getCursorType(cursor)).kind == CXType_Record) {
                if (const auto bound = record_binding(binding)) {
                    const auto position = field_index_of(bound->member);
                    if (!position)
                        return std::nullopt;
                    member(bound->member, *position);
                    cursor = strip_parens(bound->initializer);
                    continue;
                }
            }
            // A reference to an object is that object: the access is the one
            // its members and elements would be reached by there.
            std::optional<BoundObject> bound = bound_through(clang_getCursorReferenced(cursor), followed);
            if (!bound) {
                return finish(cursor, dereferenced);
            }
            return within(std::move(bound->access));
        }
        // The element a range-based `for` initializes its loop variable from is
        // the one the hidden variable walking the array is at. C++ evaluates
        // the range once, before the loop, so each index it is selected at has
        // the value it had there, given as that variable as well.
        if (const std::optional<IteratedArray> iterated = iterated_array(cursor)) {
            std::optional<ResolvedAccess> reached =
                followed > kMaxPlaceDepth ? std::nullopt : resolve_through(iterated->range, followed + 1);
            if (!reached) {
                return std::nullopt;
            }
            reached->path.push_back(PlaceStep{PlaceStep::Kind::SymbolicElement, 0, 0});
            reached->extents.emplace_back(iterated->extent);
            reached->symbolic_indices.push_back(iterated->iterator);
            std::ranges::fill(reached->symbolic_indices, iterated->iterator);
            reached->library_array = reached->library_array ||
                                     clang_getCanonicalType(clang_getCursorType(iterated->range)).kind == CXType_Record;
            return within(std::move(*reached));
        }
        // A dereference roots the access in the pointee.
        if (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_Deref) {
            const auto children = children_of(cursor);
            if (children.size() != 1 || dereferenced) {
                return std::nullopt;
            }
            // Only a direct *this is the entire implicit object. A base
            // subobject alone is not represented as the whole derived value.
            if (const std::optional<CXCursor> record = this_record(children[0])) {
                return finish_receiver(cursor, record);
            }
            const auto pointer = strip_parens(children[0]);
            // SPEC: DEFINEDBEHAVIOR-007, MEM-003. Built-in *(p + i) and
            // *(i + p) select exactly p[i]. Keep the original root and
            // require the strict access bound even at the one-past address.
            if (clang_getCursorKind(pointer) == CXCursor_BinaryOperator &&
                clang_getCursorBinaryOperatorKind(pointer) == CXBinaryOperator_Add) {
                const auto operands = children_of(pointer);
                if (operands.size() != 2)
                    return std::nullopt;
                const CXType result = clang_getCanonicalType(clang_getCursorType(pointer));
                if (result.kind != CXType_Pointer)
                    return std::nullopt;
                const std::size_t base =
                    clang_getCanonicalType(clang_getCursorType(operands.front())).kind == CXType_Pointer ? 0 : 1;
                const CXCursor root = strip_parens(operands[base]);
                if (clang_getCursorKind(root) != CXCursor_DeclRefExpr)
                    return std::nullopt;
                const CXType type = clang_getCanonicalType(clang_getCursorType(root));
                if (type.kind == CXType_ConstantArray &&
                    clang_equalTypes(clang_getArrayElementType(type), clang_getPointeeType(result))) {
                    element(operands[1 - base], element_count(type));
                    return finish(root, false);
                }
                if (!clang_equalTypes(result, type))
                    return std::nullopt;
                region = path.size();
                element(operands[1 - base], std::nullopt);
                return finish(root, true);
            }
            if (clang_getCursorKind(pointer) != CXCursor_DeclRefExpr) {
                return std::nullopt;
            }
            return finish(pointer, true);
        }
        // A subscript of `std::array` or of a modeled sequence is a call to its
        // `operator[]`, and selects an element exactly as a built-in subscript
        // does, so it takes the same step (RFC 0020 §3). What storage the step
        // lands in -- the array's own, a container's, the one a span views --
        // is the caller's to decide from the object's root.
        if (kind == CXCursor_CallExpr) {
            // `std::get` selects a component of a pair or a tuple as a member
            // access does, and an element of a `std::array` as a subscript does.
            if (const std::optional<ComponentAccess> component = component_access(cursor)) {
                step(component->step, element_count(clang_getCursorType(component->object)));
                library_array = library_array || component->family == source::RepresentationKind::StdArray;
                cursor = component->object;
                continue;
            }
            const std::optional<SequenceCall> call = sequence_call(cursor);
            if (!call || call->constructor)
                return std::nullopt;
            const auto extent = element_count(clang_getCursorType(call->object));
            if (const auto endpoint = array_endpoint(*call))
                step(PlaceStep{PlaceStep::Kind::Element, *endpoint, 0}, extent);
            else if (call->name == "operator[]" && call->arguments.size() == 1)
                element(call->arguments.front(), extent);
            else
                return std::nullopt;
            library_array = library_array || call->family == source::RepresentationKind::StdArray;
            cursor = strip_parens(call->object);
            continue;
        }
        const auto children = children_of(cursor);
        if (kind == CXCursor_MemberRefExpr) {
            const auto field = clang_getCursorReferenced(cursor);
            // A member named without an object, `x` in a member function, is
            // `this->x`: Clang leaves the implicit `this` out of the cursor
            // tree, so the member access has no child at all.
            const bool implicit_object = children.empty();
            const std::optional<CXCursor> explicit_object =
                children.size() == 1 ? original_this_record(children[0]) : std::nullopt;
            if (implicit_object || explicit_object.has_value()) {
                if (clang_getCursorKind(field) != CXCursor_FieldDecl || dereferenced) {
                    return std::nullopt;
                }
                const auto index = field_index_of(field);
                if (!index) {
                    return std::nullopt;
                }
                member(field, *index);
                outermost_field = field;
                return finish_receiver(cursor, explicit_object);
            }
        }
        // `p->m` and `p[i]` dereference without a `*`: Clang leaves the operand
        // a pointer rather than inserting a visible dereference. Both are the
        // same access as `(*p).m` and `*(p + i)`, so they resolve to a deref
        // place and owe the same capability.
        if ((kind == CXCursor_MemberRefExpr || kind == CXCursor_ArraySubscriptExpr) && !children.empty() &&
            clang_getCanonicalType(clang_getCursorType(strip_parens(children[0]))).kind == CXType_Pointer) {
            if (dereferenced) {
                return std::nullopt;
            }
            dereferenced = true;
            if (kind == CXCursor_ArraySubscriptExpr) {
                region = path.size();
            }
        }
        if (kind == CXCursor_MemberRefExpr) {
            const auto field = clang_getCursorReferenced(cursor);
            if (clang_getCursorKind(field) != CXCursor_FieldDecl || children.size() != 1)
                return std::nullopt;
            const auto index = field_index_of(field, children[0]);
            if (!index)
                return std::nullopt;
            member(field, *index);
            outermost_field = field;
        } else if (kind == CXCursor_ArraySubscriptExpr) {
            if (children.size() != 2)
                return std::nullopt;
            element(children[1], element_count(clang_getCursorType(strip_parens(children[0]))));
        } else {
            return std::nullopt;
        }
        // Only a member selection already translated its field position to
        // the original object. Other conversions cannot be discarded here.
        cursor = kind == CXCursor_MemberRefExpr ? original_base_object(children[0]) : strip_parens(children[0]);
    }
    return std::nullopt;
}

} // namespace

// Every step selects one member or one element at a constant index. A pointer
// met on the way that the call itself does not return designates other storage.
std::optional<CallAccess> call_access(CXCursor cursor) {
    CallAccess access;
    cursor = strip_parens(cursor);
    const auto designates = [](CXCursor object) {
        return clang_getCanonicalType(clang_getCursorType(strip_parens(object))).kind == CXType_Pointer;
    };
    for (unsigned depth = 0; depth < kMaxPlaceDepth; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(cursor);
        const std::vector<CXCursor> children = children_of(cursor);
        if (const std::optional<ComponentAccess> component = component_access(cursor)) {
            access.path.push_back(component->step);
            cursor = component->object;
            continue;
        }
        if (kind == CXCursor_CallExpr) {
            const std::optional<SequenceCall> element = sequence_call(cursor);
            if (!element || element->constructor || element->family != source::RepresentationKind::StdArray ||
                (element->name != "operator[]" && !selects_endpoint(*element))) {
                std::ranges::reverse(access.path);
                access.call = cursor;
                return access;
            }
            const std::optional<std::uint32_t> index = element->arguments.size() == 1
                                                           ? constant_index_of(element->arguments.front())
                                                           : array_endpoint(*element);
            if (!index || access.through_pointer) {
                return std::nullopt;
            }
            access.path.push_back(PlaceStep{PlaceStep::Kind::Element, *index, 0});
            cursor = strip_parens(element->object);
            continue;
        }
        if (access.through_pointer || children.empty()) {
            return std::nullopt;
        }
        if (kind == CXCursor_MemberRefExpr && children.size() == 1) {
            const CXCursor field = clang_getCursorReferenced(cursor);
            const std::optional<std::uint32_t> index =
                clang_getCursorKind(field) == CXCursor_FieldDecl ? field_index_of(field, children[0]) : std::nullopt;
            if (!index) {
                return std::nullopt;
            }
            access.path.push_back(PlaceStep{PlaceStep::Kind::Field, *index, 0});
            access.through_pointer = designates(children[0]);
            cursor = original_base_object(children[0]);
            continue;
        }
        if (kind == CXCursor_ArraySubscriptExpr && children.size() == 2 && !designates(children[0])) {
            const std::optional<std::uint32_t> index = constant_index_of(children[1]);
            if (!index) {
                return std::nullopt;
            }
            access.path.push_back(PlaceStep{PlaceStep::Kind::Element, *index, 0});
            cursor = strip_parens(children[0]);
            continue;
        }
        return std::nullopt;
    }
    return std::nullopt;
}

} // namespace cppl::clangbridge::detail
