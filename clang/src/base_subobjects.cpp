#include "defaulted_members.hpp"
#include "dispatch.hpp"
#include "places.hpp"
#include "refused_casts.hpp"
#include "sum_recognition.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// The base subobjects of a class, read from what libclang reports: which
// bases a class has, which of them hold data, and where Clang lays each out
// (SPEC.md CLASS-015, C++ [class.derived], [class.mi]; TRUST.md TCB-OBJ-013).
namespace cppl::clangbridge::detail::bridge {

namespace {

// How many bases deep a class's bases are followed.
constexpr unsigned kMaxBaseDepth = 8;

// The data members `record` declares itself, in declaration order. An unnamed
// bit-field is not a member ([class.bit]): it holds no value, an aggregate
// initializer skips it and a copy need not copy it, so it is left out, and the
// members are numbered as C++ numbers them.
std::vector<CXCursor> own_fields(CXType record) {
    std::vector<CXCursor> fields;
    clang_Type_visitFields(
        clang_getCanonicalType(record),
        [](CXCursor field, CXClientData data) {
            if (clang_Cursor_isBitField(field) == 0 || !take(clang_getCursorSpelling(field)).empty()) {
                static_cast<std::vector<CXCursor>*>(data)->push_back(field);
            }
            return CXVisit_Continue;
        },
        &fields);
    return fields;
}

// The base specifiers of `record`, in declaration order.
std::vector<CXCursor> bases_of(CXType record) {
    std::vector<CXCursor> bases;
    clang_visitCXXBaseClasses(
        clang_getCanonicalType(record),
        [](CXCursor base, CXClientData data) {
            static_cast<std::vector<CXCursor>*>(data)->push_back(base);
            return CXVisit_Continue;
        },
        &bases);
    return bases;
}

// Why the base's storage cannot be flattened without losing the semantics
// of its construction or destruction. Ordinary virtual methods are not
// lifetime transitions; their bodies and substitutability are checked by
// the existing dispatch and contract rules. A base with an explicit special
// member or a template still needs a separate lifetime model.
std::optional<std::string> not_data_only(CXCursor definition, const std::string& name) {
    if (clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)) == 0) {
        return "its base '" + name + "' is a template specialization, whose members are not followed through a base";
    }
    bool plain = true;
    clang_visitChildren(
        definition,
        [](CXCursor child, CXCursor, CXClientData data) {
            const CXCursorKind kind = clang_getCursorKind(child);
            if (kind == CXCursor_Constructor && first_defaulted(child) &&
                ((clang_CXXConstructor_isDefaultConstructor(child) && clang_Cursor_getNumArguments(child) == 0) ||
                 clang_CXXConstructor_isCopyConstructor(child) || clang_CXXConstructor_isMoveConstructor(child)))
                return CXChildVisit_Continue;
            // The declaration's presence does not change the embedding of a
            // nonvirtual base. Its effectful destruction is admitted only by
            // the scope-exit plan, never by memberwise value conversion. One
            // that is virtual runs for this base as for any other: the object
            // destroyed is complete, so nothing is dispatched ([class.dtor]).
            if (kind == CXCursor_Destructor && !clang_CXXMethod_isDeleted(child))
                return CXChildVisit_Continue;
            // Construction effects are modeled separately from storage. A
            // noncopy/nonmove provided constructor may be used only through
            // an explicit verified subobject call (constructions.cpp).
            if (kind == CXCursor_Constructor && !clang_CXXMethod_isDeleted(child) &&
                !clang_CXXConstructor_isCopyConstructor(child) && !clang_CXXConstructor_isMoveConstructor(child))
                return CXChildVisit_Continue;
            if (kind == CXCursor_Constructor || kind == CXCursor_Destructor || kind == CXCursor_FunctionTemplate) {
                *static_cast<bool*>(data) = false;
                return CXChildVisit_Break;
            }
            return CXChildVisit_Continue;
        },
        &plain);
    if (!plain) {
        return "its base '" + name +
               "' declares a constructor, destructor or member template whose lifetime or instantiation "
               "semantics are not modeled through a base";
    }
    return std::nullopt;
}

// Whether the class `definition` declares a virtual function, so an object of
// it is polymorphic.
bool declares_virtual(CXCursor definition) {
    bool found = false;
    clang_visitChildren(
        definition,
        [](CXCursor child, CXCursor, CXClientData data) {
            const CXCursorKind kind = clang_getCursorKind(child);
            if ((kind == CXCursor_CXXMethod || kind == CXCursor_Destructor || kind == CXCursor_ConversionFunction) &&
                clang_CXXMethod_isVirtual(child) != 0) {
                *static_cast<bool*>(data) = true;
                return CXChildVisit_Break;
            }
            return CXChildVisit_Continue;
        },
        &found);
    return found;
}

// What a walk of a class's bases gathers: the class of every base subobject
// that is no virtual base, and each virtual base once, in the order Clang
// initializes them, each before the class it is a virtual base of
// ([class.base.init]).
struct BaseWalk {
    std::vector<CXCursor> subobjects;
    std::vector<CXCursor> shared;
    std::vector<CXType> virtual_bases;
    bool polymorphic = false;
    bool effectful_construction = false;
    bool indirect_virtual = false;
    bool public_bases = true;
};

bool among(const std::vector<CXCursor>& cursors, CXCursor identity) {
    return std::ranges::any_of(cursors, [&](CXCursor other) { return clang_equalCursors(other, identity) != 0; });
}

// Why the bases of `record`, at most `depth` deep, are not ones whose members
// it holds as its own, or nothing when they are; `walk` gathers them. A
// virtual base is one subobject however many paths reach it, so it is walked
// once; a class that is a base subobject twice, or virtually and otherwise
// both, is two subobjects, whose members one name does not select.
std::optional<std::string> walk_bases(CXType record, unsigned depth, BaseWalk& walk) {
    for (const CXCursor specifier : bases_of(clang_getCanonicalType(record))) {
        walk.public_bases = walk.public_bases && clang_getCXXAccessSpecifier(specifier) == CX_CXXPublic;
        const CXType base = clang_getCanonicalType(clang_getCursorType(specifier));
        const std::string name = take(clang_getTypeSpelling(base));
        if (depth == 0) {
            return std::string("it derives through more bases than are followed");
        }
        const CXCursor declaration = clang_getTypeDeclaration(base);
        const CXCursor definition = clang_getCursorDefinition(declaration);
        const CXCursorKind kind = clang_getCursorKind(declaration);
        if (base.kind != CXType_Record || clang_Cursor_isNull(definition) != 0 ||
            (kind != CXCursor_StructDecl && kind != CXCursor_ClassDecl)) {
            return "its base '" + name + "' is not a class this implementation models";
        }
        if (std::optional<std::string> refused = not_data_only(definition, name)) {
            return refused;
        }
        const bool provided = user_constructor(base);
        if (clang_isVirtualBase(specifier) && depth != kMaxBaseDepth)
            walk.indirect_virtual = true;
        walk.effectful_construction = walk.effectful_construction || provided;
        walk.polymorphic = walk.polymorphic || declares_virtual(definition);
        const CXCursor identity = clang_getCanonicalCursor(declaration);
        const bool shared = clang_isVirtualBase(specifier) != 0;
        if (shared && among(walk.shared, identity)) {
            continue;
        }
        if (among(walk.subobjects, identity) || (!shared && among(walk.shared, identity))) {
            return "its base '" + name +
                   "' is a base subobject of it more than once, so a member of it names no one member";
        }
        if (std::optional<std::string> refused = walk_bases(base, depth - 1, walk)) {
            return refused;
        }
        if (shared) {
            walk.shared.push_back(identity);
            walk.virtual_bases.push_back(base);
        } else {
            walk.subobjects.push_back(identity);
        }
    }
    return std::nullopt;
}

// The data members of `record` but those of its virtual bases: those of each
// base that is not virtual, in the order Clang lays the bases out, which is
// the order they are declared and initialized in, then its own; or why Clang
// reports no layout that orders them so.
std::expected<std::vector<CXCursor>, std::string> unshared_fields(CXType record, unsigned depth) {
    const CXType canonical = clang_getCanonicalType(record);
    const CXCursor parent = clang_getCursorDefinition(clang_getTypeDeclaration(canonical));
    std::vector<CXCursor> fields;
    // Where the last base holding data begins, in bits: each one after it
    // must begin later, so the order the members are listed in is the order
    // Clang lays them out in.
    long long after = -1;
    for (const CXCursor specifier : bases_of(canonical)) {
        if (clang_isVirtualBase(specifier) != 0) {
            continue;
        }
        if (depth == 0) {
            return std::unexpected(std::string("it derives through more bases than are followed"));
        }
        const CXType base = clang_getCanonicalType(clang_getCursorType(specifier));
        std::expected<std::vector<CXCursor>, std::string> inherited = unshared_fields(base, depth - 1);
        if (!inherited.has_value()) {
            return inherited;
        }
        if (inherited->empty()) {
            continue;
        }
        const long long offset = clang_getOffsetOfBase(parent, specifier);
        if (offset < 0 || offset <= after) {
            return std::unexpected("Clang reports no layout of its base '" + take(clang_getTypeSpelling(base)) +
                                   "' after the bases declared before it, so its members are not listed in the "
                                   "order they are stored");
        }
        after = offset;
        for (const CXCursor field : *inherited) {
            fields.push_back(field);
        }
    }
    for (const CXCursor field : own_fields(canonical)) {
        const long long offset = clang_Cursor_getOffsetOfField(field);
        if (after >= 0 && (offset < 0 || offset <= after)) {
            return std::unexpected("Clang reports no layout of its member '" + take(clang_getCursorSpelling(field)) +
                                   "' after its bases, so its members are not listed in the order they are stored");
        }
        fields.push_back(field);
    }
    return fields;
}

// [class.mi], CONSTRUCT-150. A nonvirtual common base has a separate
// copy in each direct branch. Here every branch inherits the same
// nonempty scalar record directly and adds no state. Only the complete
// object and the branch classes have unique paths. Keep the general
// walk's uniqueness requirement for RTTI and for effectful hierarchies.
struct BranchLayout {
    std::vector<CXType> branches;
    std::size_t width = 0;
};

bool plain_record(CXType type) {
    const auto definition = clang_getCursorDefinition(clang_getTypeDeclaration(type));
    const auto kind = clang_getCursorKind(definition);
    if ((kind != CXCursor_StructDecl && kind != CXCursor_ClassDecl) ||
        !clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)))
        return false;
    for (const auto child : children_of(definition)) {
        switch (clang_getCursorKind(child)) {
            case CXCursor_CXXBaseSpecifier:
            case CXCursor_CXXAccessSpecifier:
            case CXCursor_FieldDecl:
                break;
            default:
                return false;
        }
    }
    return true;
}

std::optional<BranchLayout> separate_branches(CXType record) {
    const auto direct = bases_of(record);
    if (direct.size() < 2 || !plain_record(record) || !own_fields(record).empty())
        return std::nullopt;
    BranchLayout layout;
    CXType common{};
    for (const auto edge : direct) {
        const auto branch = clang_getCanonicalType(clang_getCursorType(edge));
        if (clang_isVirtualBase(edge) || !plain_record(branch) || !own_fields(branch).empty())
            return std::nullopt;
        const auto bases = bases_of(branch);
        if (bases.size() != 1 || clang_isVirtualBase(bases.front()))
            return std::nullopt;
        const auto base = clang_getCanonicalType(clang_getCursorType(bases.front()));
        if (layout.branches.empty()) {
            common = base;
            if (!plain_record(common) || !bases_of(common).empty())
                return std::nullopt;
            const auto fields = own_fields(common);
            if (fields.empty())
                return std::nullopt;
            for (const auto field : fields) {
                const auto type = clang_getCanonicalType(clang_getCursorType(field));
                if (type.kind < CXType_Bool || type.kind > CXType_Int128 || clang_isVolatileQualifiedType(type) ||
                    clang_Cursor_isBitField(field))
                    return std::nullopt;
            }
            layout.width = fields.size();
        } else if (!clang_equalTypes(base, common)) {
            return std::nullopt;
        }
        layout.branches.push_back(branch);
    }
    return layout;
}

// The data members of `record`, its bases' included: those of each virtual
// base first, once, in the order they are initialized, as the most-derived
// class initializes them before any other base ([class.base.init]), and where
// it places them; then those of every other base and its own, in the order
// Clang lays them out (`unshared_fields`). Or why its bases are not ones whose
// members it holds so (`walk_bases`).
std::expected<std::vector<CXCursor>, std::string> decomposed_fields(CXType record) {
    BaseWalk walk;
    walk.polymorphic = declares_virtual(clang_getCursorDefinition(clang_getTypeDeclaration(record)));
    if (std::optional<std::string> refused = walk_bases(record, kMaxBaseDepth, walk)) {
        if (separate_branches(record))
            return unshared_fields(record, kMaxBaseDepth);
        return std::unexpected(std::move(*refused));
    }
    // A final class has only the complete-object construction and
    // destruction variants. No further-derived class can take over
    // initialization of its virtual bases or supply another final overrider.
    const bool complete = declared_final(clang_getCursorDefinition(clang_getTypeDeclaration(record)));
    if (walk.polymorphic && !walk.virtual_bases.empty() && !complete)
        return std::unexpected("it has a virtual base and a virtual function, and the lifetime of such an object is "
                               "not modeled");
    if (walk.effectful_construction && !walk.virtual_bases.empty() && (!complete || walk.indirect_virtual))
        return std::unexpected("effectful base construction with shared base identity is not modeled");
    std::vector<CXCursor> fields;
    for (const CXType shared : walk.virtual_bases) {
        std::expected<std::vector<CXCursor>, std::string> members = unshared_fields(shared, kMaxBaseDepth);
        if (!members.has_value()) {
            return members;
        }
        fields.insert(fields.end(), members->begin(), members->end());
    }
    std::expected<std::vector<CXCursor>, std::string> members = unshared_fields(record, kMaxBaseDepth);
    if (!members.has_value()) {
        return members;
    }
    fields.insert(fields.end(), members->begin(), members->end());
    return fields;
}

// Whether `base` is a base class of `record`, at any depth.
bool derives_from(CXType record, CXCursor base, unsigned depth) {
    if (depth == 0) {
        return false;
    }
    return std::ranges::any_of(bases_of(record), [&](CXCursor specifier) {
        const CXType type = clang_getCanonicalType(clang_getCursorType(specifier));
        return clang_equalCursors(clang_getCanonicalCursor(clang_getTypeDeclaration(type)), base) != 0 ||
               derives_from(type, base, depth - 1);
    });
}

} // namespace

// The direct bases of `record` whose members it holds as its own: bases
// have modeled construction/destruction, unique subobject identities, and
// resolved layouts. Polymorphic hierarchies with shared virtual bases need
// a final complete object. Virtual methods are handled
// by the independent dispatch and override-contract checks. The record is
// no template specialization. Clang resolves a qualified or hidden member
// to its declaration and, for separate branches, its conversion path.
// A missing semantic premise is a refusal (SPEC.md CLASS-015, [class.mi]).
std::expected<std::vector<CXType>, std::string> base_decomposition(CXType record) {
    const CXType canonical = clang_getCanonicalType(record);
    const std::vector<CXCursor> specifiers = bases_of(canonical);
    const CXCursor definition = clang_getCursorDefinition(clang_getTypeDeclaration(canonical));
    if (specifiers.empty() || clang_Cursor_isNull(definition) != 0) {
        return std::unexpected(std::string("it has no base this implementation models"));
    }
    if (clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)) == 0) {
        return std::unexpected(
            std::string("it is a template specialization, whose members are not followed through a base"));
    }
    const std::expected<std::vector<CXCursor>, std::string> fields = decomposed_fields(canonical);
    if (!fields.has_value()) {
        return std::unexpected(fields.error());
    }
    std::vector<CXType> bases;
    bases.reserve(specifiers.size());
    for (const CXCursor specifier : specifiers) {
        bases.push_back(clang_getCanonicalType(clang_getCursorType(specifier)));
    }
    return bases;
}

std::vector<CXType> decomposed_bases(CXType record) {
    std::expected<std::vector<CXType>, std::string> bases = base_decomposition(record);
    return bases.has_value() ? std::move(*bases) : std::vector<CXType>{};
}

// This asks the type rather than walking the definition's cursor children,
// because an instantiated class template specialization has no children: Clang
// instantiates the members without exposing cursors for them, so a cursor walk
// reports a specialization as having no members at all (SPEC.md TEMPLATE-001).
// A record and an instantiation of a class template are the same kind of
// product here, so both are decomposed by the one route. A record whose bases
// decompose (`base_decomposition`) has each base's members first, in the
// order the bases are laid out, then its own, so a member of a base is one
// component of the derived class, found by its declaration
// (`base_positions`); any other base adds nothing here, and is refused where
// the record is decomposed (`record_has_base`).
std::vector<CXCursor> record_fields(CXType record) {
    if (!decomposed_bases(record).empty()) {
        if (std::expected<std::vector<CXCursor>, std::string> fields = decomposed_fields(record)) {
            return std::move(*fields);
        }
    }
    return own_fields(record);
}

// For diagnostics, qualify an inherited field when another field has
// the same spelling. Access paths use declaration positions throughout.
std::string field_spelling(CXType record, const std::vector<CXCursor>& fields, std::size_t index) {
    const auto field = fields[index];
    auto name = take(clang_getCursorSpelling(field));
    const auto owner = clang_getCanonicalCursor(clang_getCursorSemanticParent(field));
    if (name.empty() || clang_equalCursors(owner, clang_getCanonicalCursor(clang_getTypeDeclaration(record))))
        return name;
    if (const auto layout = separate_branches(record); layout && index / layout->width < layout->branches.size())
        return take(clang_getTypeSpelling(layout->branches[index / layout->width])) + "::" + name;
    for (const auto other : fields) {
        if (!clang_equalCursors(field, other) && name == take(clang_getCursorSpelling(other)))
            return take(clang_getTypeSpelling(clang_getCursorType(owner))) + "::" + name;
    }
    return name;
}

// Where each member of the class `to` stands among the members of the class
// `from`, when `to` is a base `from` holds the members of (`base_decomposition`),
// at any depth. An ambiguous common base has no such map. Each direct
// branch embeds its fields consecutively in checked layout order.
std::optional<std::vector<std::size_t>> base_positions(CXType to, CXType from) {
    const CXType derived = clang_getCanonicalType(from);
    const CXType base = clang_getCanonicalType(to);
    if (derived.kind != CXType_Record || base.kind != CXType_Record || decomposed_bases(derived).empty() ||
        !derives_from(derived, clang_getCanonicalCursor(clang_getTypeDeclaration(base)), kMaxBaseDepth)) {
        return std::nullopt;
    }
    const std::vector<CXCursor> members = record_fields(derived);
    std::vector<std::size_t> positions;
    if (const auto layout = separate_branches(derived)) {
        const auto declared = record_fields(base);
        for (std::size_t branch = 0; branch < layout->branches.size(); ++branch) {
            if (!clang_equalTypes(layout->branches[branch], clang_getUnqualifiedType(base)))
                continue;
            if (declared.size() != layout->width)
                return std::nullopt;
            for (std::size_t i = 0; i < layout->width; ++i) {
                const auto position = branch * layout->width + i;
                if (position >= members.size() || !clang_equalCursors(declared[i], members[position]))
                    return std::nullopt;
                positions.push_back(position);
            }
            return positions;
        }
        return std::nullopt;
    }
    for (const CXCursor field : record_fields(base)) {
        const CXCursor identity = clang_getCanonicalCursor(field);
        std::optional<std::size_t> found;
        for (std::size_t i = 0; i < members.size(); ++i) {
            if (!clang_equalCursors(clang_getCanonicalCursor(members[i]), identity))
                continue;
            if (found)
                return std::nullopt;
            found = i;
        }
        if (!found || std::ranges::contains(positions, *found))
            return std::nullopt;
        positions.push_back(*found);
    }
    return positions;
}

// Whether converting an object of class `from` to class `to` is a conversion to
// a base whose members `from` holds (`base_positions`).
bool base_upcast(CXType to, CXType from) {
    return base_positions(to, from).has_value();
}

// Whether the class `derived` has the class `base` among its bases, at any
// depth.
bool derives_from_class(CXType derived, CXType base) {
    const CXType record = clang_getCanonicalType(derived);
    const CXType ancestor = clang_getCanonicalType(base);
    return record.kind == CXType_Record && ancestor.kind == CXType_Record &&
           derives_from(record, clang_getCanonicalCursor(clang_getTypeDeclaration(ancestor)), kMaxBaseDepth);
}

// The object `cursor` converts to a base of its class, when it is that
// conversion, which Clang leaves implicit beneath a member access, an argument
// or a cast to a reference to the base.
std::optional<CXCursor> upcast_operand(CXCursor cursor) {
    while (clang_getCursorKind(cursor) == CXCursor_ParenExpr) {
        const std::optional<CXCursor> inner = enclosed_operand(cursor);
        if (!inner.has_value()) {
            return std::nullopt;
        }
        cursor = *inner;
    }
    const std::optional<CXCursor> inner = implicit_operand(cursor);
    if (!inner.has_value() || !base_upcast(clang_getCursorType(cursor), clang_getCursorType(*inner))) {
        return std::nullopt;
    }
    return inner;
}

// The derived object an argument hands on as a base of its class, by that
// conversion beneath any parentheses, implicit nodes and casts to a reference
// to the base around it.
std::optional<CXCursor> handed_upcast(CXCursor argument) {
    for (unsigned depth = 0; depth < kMaxBaseDepth; ++depth) {
        if (std::optional<CXCursor> derived = upcast_operand(argument)) {
            return derived;
        }
        const CXCursorKind kind = clang_getCursorKind(argument);
        const std::optional<CXCursor> operand = kind == CXCursor_CStyleCastExpr || kind == CXCursor_CXXStaticCastExpr
                                                    ? cast_operand(argument)
                                                    : enclosed_operand(argument);
        if (!operand.has_value()) {
            return std::nullopt;
        }
        argument = *operand;
    }
    return std::nullopt;
}

namespace {

// The class `type`, or the one it refers or points to, is of.
CXType class_type(CXType type) {
    type = clang_getCanonicalType(type);
    if (type.kind == CXType_LValueReference || type.kind == CXType_RValueReference || type.kind == CXType_Pointer) {
        type = clang_getCanonicalType(clang_getPointeeType(type));
    }
    return type;
}

// Whether the classes `lhs` and `rhs` are one class, whatever their
// qualifiers.
bool same_class(CXType lhs, CXType rhs) {
    return clang_equalCursors(clang_getCanonicalCursor(clang_getTypeDeclaration(lhs)),
                              clang_getCanonicalCursor(clang_getTypeDeclaration(rhs))) != 0;
}

} // namespace

// The operand of the cast `cast` when it converts an object of a class to a
// reference to a class deriving from it, a downcast, or to such a class by
// value; nothing when it is no downcast or converts a pointer. A downcast of a
// pointer is refused by name where it is written (refused_casts.cpp).
std::optional<CXCursor> downcast_operand(CXCursor cast) {
    const CXCursorKind kind = clang_getCursorKind(cast);
    if (kind != CXCursor_CXXStaticCastExpr && kind != CXCursor_CStyleCastExpr && kind != CXCursor_CXXDynamicCastExpr) {
        return std::nullopt;
    }
    const std::optional<CXCursor> operand = cast_operand(cast);
    if (!operand.has_value() || clang_getCanonicalType(clang_getCursorType(*operand)).kind == CXType_Pointer) {
        return std::nullopt;
    }
    const CXType target = class_type(clang_getCursorType(cast));
    const CXType source = class_type(clang_getCursorType(*operand));
    if (target.kind != CXType_Record || source.kind != CXType_Record ||
        !derives_from(target, clang_getCanonicalCursor(clang_getTypeDeclaration(source)), kMaxBaseDepth)) {
        return std::nullopt;
    }
    return operand;
}

// The object `operand` designates beneath every conversion of it to a base of
// its class: the implicit one, and a cast to a reference to a base, which has
// that conversion beneath it.
CXCursor beneath_upcasts(CXCursor operand) {
    for (unsigned depth = 0; depth < 2 * kMaxBaseDepth; ++depth) {
        operand = strip_parens(operand);
        const CXCursorKind kind = clang_getCursorKind(operand);
        if (kind != CXCursor_CXXStaticCastExpr && kind != CXCursor_CStyleCastExpr) {
            break;
        }
        const std::optional<CXCursor> inner = cast_operand(operand);
        if (!inner.has_value()) {
            break;
        }
        const CXType outer = class_type(clang_getCursorType(operand));
        const CXType nested = class_type(clang_getCursorType(*inner));
        // A cast that adds `const` converts to the class the object has.
        const bool upcast =
            outer.kind == CXType_Record && nested.kind == CXType_Record &&
            (same_class(outer, nested) ||
             derives_from(nested, clang_getCanonicalCursor(clang_getTypeDeclaration(outer)), kMaxBaseDepth));
        if (!upcast) {
            break;
        }
        operand = *inner;
    }
    return operand;
}

// The object `argument` hands on: beneath its conversions to bases of its class
// and the calls and casts that name an object as an rvalue. A copy is an object
// of its own, so nothing beneath one is looked for.
CXCursor handed_object(CXCursor argument) {
    for (unsigned depth = 0; depth < kMaxBaseDepth; ++depth) {
        const CXCursor designated = designated_object(beneath_upcasts(argument));
        if (clang_equalCursors(designated, argument) != 0) {
            break;
        }
        argument = designated;
    }
    return argument;
}

// Whether the object `origin` names is a most-derived object, so its dynamic
// type is the class its expression has ([intro.object]): a variable or a
// parameter that is no reference, or a member, which no object holds as a
// base subobject. An object reached through a reference, a pointer or `this`
// may be a base subobject of an object of any class deriving from its own.
bool most_derived_object(CXCursor origin) {
    const CXCursorKind kind = clang_getCursorKind(origin);
    if (kind != CXCursor_DeclRefExpr && kind != CXCursor_MemberRefExpr) {
        return false;
    }
    const CXCursor named = clang_getCursorReferenced(origin);
    const CXCursorKind declared = clang_getCursorKind(named);
    return (declared == CXCursor_VarDecl || declared == CXCursor_ParmDecl || declared == CXCursor_FieldDecl) &&
           clang_getCanonicalType(clang_getCursorType(named)).kind == CXType_Record;
}

// CONSTRUCT-065, DEFINEDBEHAVIOR-017. Keep the actual pointer parameter
// as the root of the place. Only built-in upcasts and a static downcast
// back to that very class are known to select its subobject. In particular
// two different derived types with a common base are never interchangeable.
std::optional<CXCursor> base_pointer_origin(CXCursor cursor) {
    std::vector<CXType> targets;
    for (unsigned depth = 0; depth < 2 * kMaxBaseDepth; ++depth) {
        const auto pointer = clang_getCanonicalType(clang_getCursorType(cursor));
        if (pointer.kind != CXType_Pointer)
            return std::nullopt;
        const auto object = clang_getCanonicalType(clang_getPointeeType(pointer));
        if (object.kind != CXType_Record || clang_isVolatileQualifiedType(object))
            return std::nullopt;
        const auto kind = clang_getCursorKind(cursor);
        if (kind == CXCursor_DeclRefExpr) {
            if (targets.empty() || clang_getCursorKind(clang_getCursorReferenced(cursor)) != CXCursor_ParmDecl)
                return std::nullopt;
            bool adjusted = false;
            for (const auto target : targets) {
                if (same_class(target, object))
                    continue;
                if (!base_upcast(target, object))
                    return std::nullopt;
                adjusted = true;
            }
            return adjusted ? std::optional{cursor} : std::nullopt;
        }
        const auto operand = kind == CXCursor_CXXStaticCastExpr ? cast_operand(cursor) : enclosed_operand(cursor);
        if (!operand)
            return std::nullopt;
        targets.push_back(object);
        cursor = *operand;
    }
    return std::nullopt;
}

namespace {

// A cast may also have type references among its children. Never skip
// another evaluated expression when identifying its operand.
std::optional<CXCursor> sole_expression(CXCursor cursor) {
    if (clang_getCursorKind(cursor) == CXCursor_UnexposedExpr) {
        const auto converted = implicit_operand(cursor);
        return converted ? std::optional{strip_parens(*converted)} : std::nullopt;
    }
    std::optional<CXCursor> operand;
    for (const auto child : children_of(cursor)) {
        if (!clang_isExpression(clang_getCursorKind(child)))
            continue;
        if (operand)
            return std::nullopt;
        operand = strip_parens(child);
    }
    return operand;
}

// COVERAGE-029. A present result gives the live complete parameter or
// a null cursor for a proven null pointer. Unknown is never a cast miss.
// Only traverse operations whose entire evaluation we account for here.
std::optional<bool> dynamic_target(CXCursor object, CXType view, CXType target) {
    // A public hierarchy with unique subobjects makes [expr.dynamic.cast]
    // a membership test, including cross-casts. Failure to enumerate every
    // base is unknown, never evidence of a failed cast.
    const auto complete = clang_getCanonicalType(clang_getCursorType(object));
    const auto definition = clang_getCursorDefinition(clang_getTypeDeclaration(complete));
    BaseWalk walk;
    if (complete.kind != CXType_Record || clang_Cursor_isNull(definition) ||
        !clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)) ||
        walk_bases(complete, kMaxBaseDepth, walk) || !walk.public_bases)
        return std::nullopt;
    const auto contains = [&](CXType type) {
        const auto identity = clang_getCanonicalCursor(clang_getTypeDeclaration(type));
        return same_class(complete, type) || among(walk.shared, identity) || among(walk.subobjects, identity);
    };
    if (view.kind != CXType_Record || !contains(view))
        return std::nullopt;
    if (target.kind == CXType_Void)
        return true;
    if (target.kind != CXType_Record || clang_Cursor_isNull(clang_getTypeDeclaration(target)))
        return std::nullopt;
    return contains(target);
}

std::optional<CXCursor> live_origin(CXCursor expression, unsigned depth = 0) {
    if (depth >= 2 * kMaxBaseDepth)
        return std::nullopt;
    const auto kind = clang_getCursorKind(expression);
    const auto type = clang_getCanonicalType(clang_getCursorType(expression));
    const bool pointer = type.kind == CXType_Pointer;
    if (kind == CXCursor_DeclRefExpr && !pointer && most_derived_object(expression) &&
        clang_getCursorKind(clang_getCursorReferenced(expression)) == CXCursor_ParmDecl)
        return expression;
    const auto address = sole_expression(expression);
    if (!address)
        return std::nullopt;
    const auto source = clang_getCanonicalType(clang_getCursorType(*address));
    if (kind == CXCursor_UnaryOperator) {
        const auto op = clang_getCursorUnaryOperatorKind(expression);
        if (op == CXUnaryOperator_AddrOf && pointer && source.kind == CXType_Record)
            return live_origin(*address, depth + 1);
        if (op == CXUnaryOperator_Deref && source.kind == CXType_Pointer && type.kind == CXType_Record) {
            const auto object = live_origin(*address, depth + 1);
            // A null operand throws bad_typeid or violates definedness.
            if (object && !clang_Cursor_isNull(*object))
                return object;
        }
        return std::nullopt;
    }
    if (kind != CXCursor_CXXDynamicCastExpr && kind != CXCursor_CXXStaticCastExpr)
        return std::nullopt;
    if (!pointer && (type.kind != CXType_Record || casts_to_value(expression)))
        return std::nullopt;
    if (pointer && kind == CXCursor_CXXStaticCastExpr) {
        if (clang_getCursorKind(*address) == CXCursor_CXXNullPtrLiteralExpr)
            return clang_getNullCursor();
    }
    if (pointer != (source.kind == CXType_Pointer))
        return std::nullopt;
    const auto from = class_type(source);
    const auto to = class_type(type);
    if (from.kind != CXType_Record || (to.kind != CXType_Record && to.kind != CXType_Void))
        return std::nullopt;
    const auto object = live_origin(*address, depth + 1);
    if (!object)
        return std::nullopt;
    if (kind == CXCursor_CXXStaticCastExpr) {
        // Never justify a static downcast by finding a later dynamic cast.
        if (to.kind != CXType_Record || (!same_class(from, to) && !derives_from_class(from, to)))
            return std::nullopt;
        return object;
    }
    if (clang_Cursor_isNull(*object))
        return pointer ? object : std::nullopt;
    const auto matches = dynamic_target(*object, from, to);
    if (!matches)
        return std::nullopt;
    if (*matches)
        return object;
    // A reference miss throws bad_cast, so no normal value is available.
    if (pointer)
        return clang_getNullCursor();
    return std::nullopt;
}

std::optional<bool> dynamic_pointer_present(CXCursor cast) {
    if (clang_getCursorKind(cast) != CXCursor_CXXDynamicCastExpr ||
        clang_getCanonicalType(clang_getCursorType(cast)).kind != CXType_Pointer)
        return std::nullopt;
    const auto object = live_origin(cast);
    if (!object)
        return std::nullopt;
    return clang_Cursor_isNull(*object) == 0;
}

// libclang exposes the declaration of a type-id but also reports the
// same TypeRef for T*, T[N], etc. Only top-level cv and reference
// qualifiers leave the observed type unchanged. Identity comes from Clang.
std::optional<CXCursor> named_class(CXCursor query, CXCursor reference) {
    const auto type = clang_getCanonicalType(clang_getCursorType(reference));
    if (type.kind != CXType_Record)
        return std::nullopt;
    const auto unit = clang_Cursor_getTranslationUnit(query);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(query), &tokens, &count);
    bool direct = false;
    for (unsigned i = 2; i + 1 < count; ++i) {
        if (clang_getTokenKind(tokens[i]) == CXToken_Identifier &&
            clang_equalLocations(clang_getTokenLocation(unit, tokens[i]), clang_getCursorLocation(reference))) {
            direct = true;
            continue;
        }
        const auto token = take(clang_getTokenSpelling(unit, tokens[i]));
        if (token != "const" && token != "volatile" && token != "&" && token != "&&") {
            direct = false;
            break;
        }
    }
    clang_disposeTokens(unit, tokens, count);
    if (!direct)
        return std::nullopt;
    return clang_getCanonicalCursor(clang_getTypeDeclaration(type));
}

// SPEC: EXPR-031. Whether `operand` is the expression `query` observes, which
// stands directly after the parenthesis, and not one within the type it names,
// as the `x` of `typeid(decltype(x))`.
bool observes(CXCursor query, CXCursor operand) {
    const auto unit = clang_Cursor_getTranslationUnit(query);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(query), &tokens, &count);
    const bool direct = count > 2 && clang_equalLocations(clang_getTokenLocation(unit, tokens[2]),
                                                          clang_getRangeStart(clang_getCursorExtent(operand))) != 0;
    clang_disposeTokens(unit, tokens, count);
    return direct;
}

// Only a polymorphic glvalue evaluates its operand. For a nonpolymorphic
// class the static type is observed even through an unevaluated dereference.
std::optional<CXCursor> observed_class(CXCursor argument) {
    argument = strip_parens(argument);
    if (clang_getCursorKind(argument) != CXCursor_CXXTypeidExpr)
        return std::nullopt;
    const auto parts = children_of(argument);
    if (parts.size() == 1 && clang_getCursorKind(parts.front()) == CXCursor_TypeRef)
        return named_class(argument, parts.front());
    if (parts.size() != 1 || !clang_isExpression(clang_getCursorKind(parts.front())) ||
        !observes(argument, parts.front()))
        return std::nullopt;
    const auto operand = strip_parens(parts.front());
    const auto type = clang_getCanonicalType(clang_getCursorType(parts.front()));
    if (type.kind != CXType_Record)
        return std::nullopt;
    const auto definition = clang_getCursorDefinition(clang_getTypeDeclaration(type));
    if (clang_Cursor_isNull(definition) || !clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)))
        return std::nullopt;
    BaseWalk walk;
    if (!declares_virtual(definition) && !walk_bases(type, kMaxBaseDepth, walk) && !walk.polymorphic)
        return clang_getCanonicalCursor(definition);
    if (!same_class(type, clang_getCanonicalType(clang_getCursorType(operand))))
        return std::nullopt;
    const auto origin = live_origin(operand);
    if (!origin || clang_Cursor_isNull(*origin))
        return std::nullopt;
    return clang_getCanonicalCursor(clang_getTypeDeclaration(clang_getCanonicalType(clang_getCursorType(*origin))));
}

} // namespace

std::optional<bool> type_identity_comparison(CXCursor cursor) {
    // A contextual pointer-to-bool conversion or an explicit bool cast
    // observes the same nullness. Never replace a pointer value itself.
    const auto kind = clang_getCursorKind(cursor);
    if ((kind == CXCursor_UnexposedExpr || kind == CXCursor_CXXStaticCastExpr || kind == CXCursor_UnaryOperator) &&
        clang_getCanonicalType(clang_getCursorType(cursor)).kind == CXType_Bool) {
        const bool negate = kind == CXCursor_UnaryOperator;
        if (negate && clang_getCursorUnaryOperatorKind(cursor) != CXUnaryOperator_LNot)
            return std::nullopt;
        if (const auto operand = sole_expression(cursor))
            if (const auto present = dynamic_pointer_present(*operand))
                return *present != negate;
        return std::nullopt;
    }
    if (clang_getCursorKind(cursor) == CXCursor_BinaryOperator) {
        const auto op = clang_getCursorBinaryOperatorKind(cursor);
        if (op != CXBinaryOperator_EQ && op != CXBinaryOperator_NE)
            return std::nullopt;
        const auto sides = children_of(cursor);
        if (sides.size() != 2)
            return std::nullopt;
        for (unsigned side = 0; side < 2; ++side) {
            if (clang_getCursorKind(strip_parens(sides[side])) != CXCursor_CXXNullPtrLiteralExpr)
                continue;
            if (const auto present = dynamic_pointer_present(strip_parens(sides[1 - side])))
                return *present == (op == CXBinaryOperator_NE);
        }
        return std::nullopt;
    }
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr || clang_Cursor_getNumArguments(cursor) != 2)
        return std::nullopt;
    const auto method = clang_getCursorReferenced(cursor);
    if (clang_getCursorKind(method) != CXCursor_CXXMethod ||
        !clang_Location_isInSystemHeader(clang_getCursorLocation(method)) ||
        !sums::is_standard_class(clang_getCursorType(clang_getCursorSemanticParent(method)), "type_info"))
        return std::nullopt;
    const auto op = take(clang_getCursorSpelling(method));
    if (op != "operator==" && op != "operator!=")
        return std::nullopt;
    const auto left = observed_class(clang_Cursor_getArgument(cursor, 0));
    const auto right = observed_class(clang_Cursor_getArgument(cursor, 1));
    if (!left || !right || clang_Cursor_isNull(*left) || clang_Cursor_isNull(*right))
        return std::nullopt;
    return (clang_equalCursors(*left, *right) != 0) == (op == "operator==");
}

// The object the downcast `cast` designates part of, when the cast is defined
// (C++ [expr.static.cast]/2, [expr.dynamic.cast]/9): the object it converts,
// beneath its conversions to bases, is of the class cast to or of one deriving
// from it, so its dynamic type, that class or one deriving from it, is too. The
// cast then designates that object, or its subobject of the class cast to.
// Nothing otherwise, which refused_casts.cpp refuses by name: undefined where
// the object is a most-derived object (`most_derived_object`), whose dynamic
// type is its own class, and not known here where it is not.
std::optional<CXCursor> downcast_origin(CXCursor cast) {
    const std::optional<CXCursor> operand = downcast_operand(cast);
    if (!operand.has_value()) {
        return std::nullopt;
    }
    const CXCursor origin = beneath_upcasts(*operand);
    const CXType target = class_type(clang_getCursorType(cast));
    const CXType object = class_type(clang_getCursorType(origin));
    if (!same_class(object, target) &&
        !derives_from(object, clang_getCanonicalCursor(clang_getTypeDeclaration(target)), kMaxBaseDepth)) {
        return std::nullopt;
    }
    return origin;
}

// A base carries state that `record_fields` does not report, so a record with
// one is not decomposed by its members alone. Asking the type matters for the
// same reason: an instantiation exposes no base-specifier cursor either, so a
// cursor walk would report a derived specialization as having no base and would
// silently model it as its own members (AGENTS.md 8).
bool record_has_base(CXType record) {
    unsigned bases = 0;
    clang_visitCXXBaseClasses(
        clang_getCanonicalType(record),
        [](CXCursor, CXClientData data) {
            ++*static_cast<unsigned*>(data);
            return CXVisit_Break;
        },
        &bases);
    return bases != 0;
}

} // namespace cppl::clangbridge::detail::bridge
