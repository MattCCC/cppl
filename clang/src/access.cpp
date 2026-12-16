#include "access.hpp"

#include "call_objects.hpp"
#include "constructors.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "expressions.hpp"
#include "places.hpp"
#include "product_types.hpp"
#include "sequences.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// How an access names storage (SPEC.md 12.10, RFC 0014): the place a tracked
// entry denotes, how a parameter's type passes storage, the one resolver every
// access form walks, the lookup of a tracked place and the one read.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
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
    const std::optional<std::uint32_t> own = field_index_of(field);
    if (!own.has_value()) {
        return std::nullopt;
    }
    for (unsigned depth = 0; depth < 8; ++depth) {
        object = strip_parens(object);
        if (clang_getCursorKind(object) != CXCursor_UnexposedExpr) {
            break;
        }
        const std::vector<CXCursor> inner = children_of(object);
        if (inner.size() != 1 || !bridge::base_upcast(object_class_type(clang_getCursorType(object)),
                                                      object_class_type(clang_getCursorType(inner[0])))) {
            break;
        }
        object = inner[0];
    }
    const CXType type = object_class_type(clang_getCursorType(object));
    const CXCursor parent = clang_getCanonicalCursor(clang_getCursorSemanticParent(field));
    if (type.kind != CXType_Record ||
        clang_equalCursors(clang_getCanonicalCursor(clang_getTypeDeclaration(type)), parent) != 0) {
        return own;
    }
    const std::optional<std::vector<std::size_t>> positions = bridge::base_positions(clang_getCursorType(parent), type);
    if (!positions.has_value() || *own >= positions->size()) {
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

bool same_terms(const std::vector<Expr>& lhs, const std::vector<Expr>& rhs) {
    return lhs.size() == rhs.size() && std::equal(lhs.begin(), lhs.end(), rhs.begin(), same_term);
}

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

// Preserve pointee sugar while following aliases to a reference. Canonicalizing
// first would discard the refinement attached to that pointee.
CXType reference_value_type(CXType written) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        if (written.kind == CXType_LValueReference || written.kind == CXType_RValueReference)
            return clang_getPointeeType(written);
        const auto declaration = clang_getTypeDeclaration(written);
        const auto underlying = clang_getTypedefDeclUnderlyingType(declaration);
        if (underlying.kind == CXType_Invalid)
            break;
        written = underlying;
    }
    return CXType{CXType_Invalid, {nullptr, nullptr}};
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
    if (declared_in_std(declaration)) {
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
    return canonical.kind == CXType_Pointer ||
           convert_type(canonical).representation.kind == source::RepresentationKind::Span;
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
    clang_visitChildren(
        clang_getTranslationUnitCursor(clang_Cursor_getTranslationUnit(at)),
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
    return search.found;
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
    cursor = strip_parens(cursor);
    for (unsigned depth = 0; depth < kMaxPlaceDepth; ++depth) {
        if (clang_getCursorKind(cursor) != CXCursor_UnexposedExpr)
            break;
        const auto inner = children_of(cursor);
        if (inner.size() != 1)
            break;
        const auto outer = clang_getCanonicalType(clang_getCursorType(cursor));
        const auto nested = clang_getCanonicalType(clang_getCursorType(inner.front()));
        // Never reinterpret a pointer conversion as an object conversion, or
        // strip a user conversion/call. The identity map is obtained only
        // from the actual base declarations and their unique subobjects.
        if ((outer.kind == CXType_Pointer) != (nested.kind == CXType_Pointer) ||
            !bridge::base_upcast(object_class_type(outer), object_class_type(nested)))
            break;
        cursor = strip_parens(inner.front());
    }
    return cursor;
}

std::optional<CXCursor> original_this_record(CXCursor cursor) {
    return this_record(original_base_object(cursor));
}

// The constant element index a subscript selects, when Clang evaluated one.
//
// A variable index selects no single element, so it becomes a symbolic element
// step instead (RFC 0014 §17 step 7). The two are different place kinds
// because a constant index is decided and a symbolic one is not: two symbolic
// elements are disjoint only when their indices are proved unequal.
std::optional<std::uint32_t> constant_index_of(CXCursor subscript) {
    CXEvalResult evaluated = clang_Cursor_Evaluate(subscript);
    if (evaluated == nullptr)
        return std::nullopt;
    const bool integral = clang_EvalResult_getKind(evaluated) == CXEval_Int;
    const long long index = integral ? clang_EvalResult_getAsLongLong(evaluated) : -1;
    clang_EvalResult_dispose(evaluated);
    if (index < 0 || index > std::numeric_limits<std::uint32_t>::max())
        return std::nullopt;
    return static_cast<std::uint32_t>(index);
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
// names an object of its own, one bound to a base names part of an object at
// another type, and a library's class other than `std::array` is one value
// rather than a place per member: none of them is named here.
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
    const auto names_one = [&](CXCursor expression) {
        return clang_equalTypes(unqualified(clang_getCursorType(expression)), referenced) != 0;
    };
    CXCursor named = designated_object(initializer);
    // `T& r{o}` binds the one object its list names (C++ [dcl.init.list]).
    if (clang_getCursorKind(named) == CXCursor_InitListExpr) {
        const std::vector<CXCursor> elements = children_of(named);
        if (elements.size() != 1 || !names_one(elements.front()) || is_prvalue(elements.front())) {
            return std::nullopt;
        }
        named = designated_object(elements.front());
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
            reached->extents.push_back(iterated->extent);
            reached->symbolic_indices.push_back(iterated->iterator);
            std::ranges::fill(reached->symbolic_indices, iterated->iterator);
            reached->library_array = reached->library_array ||
                                     clang_getCanonicalType(clang_getCursorType(iterated->range)).kind == CXType_Record;
            return within(std::move(*reached));
        }
        // A dereference roots the access in the pointee. Nothing may stand
        // between it and the declaration holding the pointer: a pointer
        // computed by arithmetic or returned by a call names storage this
        // implementation cannot identify, so it is refused rather than guessed.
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
            if (!call || call->constructor || call->name != "operator[]" || call->arguments.size() != 1) {
                return std::nullopt;
            }
            element(call->arguments.front(), element_count(clang_getCursorType(call->object)));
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
                element->name != "operator[]") {
                std::ranges::reverse(access.path);
                access.call = cursor;
                return access;
            }
            const std::optional<std::uint32_t> index =
                element->arguments.size() == 1 ? constant_index_of(element->arguments.front()) : std::nullopt;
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
