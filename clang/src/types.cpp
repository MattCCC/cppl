#include "types.hpp"

#include "access.hpp"
#include "bit_fields.hpp"
#include "call_objects.hpp"
#include "collect.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "defaulted_members.hpp"
#include "domains.hpp"
#include "enumerations.hpp"
#include "implementation_entities.hpp"
#include "library_arguments.hpp"
#include "library_destruction.hpp"
#include "library_functions.hpp"
#include "places.hpp"
#include "product_types.hpp"
#include "refinement_scope.hpp"
#include "refinements.hpp"
#include "written_types.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// How the Clang bridge models a resolved type: its representation, the
// standard sequences it admits and why it refuses the rest, enumerators at the
// underlying type's width, whether destroying an object runs code of the
// program, and how a diagnostic names a declaration, a location and an
// expression this implementation does not model.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::record_fields;
using bridge::record_has_base;
using bridge::take;

namespace {

// How `wchar_t` is resolved for the parse converting types on this thread.
std::optional<WideCharacter>& wide_character() {
    thread_local std::optional<WideCharacter> current;
    return current;
}

// Whether `float` and `double` are modeled for the parse converting types on
// this thread: the target and the options the driver compiles with make them
// IEC 559 binary32 and binary64 with no excess precision, no contraction and
// nothing relaxing IEEE 754 (SPEC.md FLOAT-004). Refused until a parse says.
FloatingTarget& floating_target() {
    thread_local FloatingTarget target;
    return target;
}

// The width of an integer type of `size` bytes, or 0 for none modeled.
std::uint16_t integer_width(long long size) {
    return size > 0 && size <= 8 ? static_cast<std::uint16_t>(size * 8) : std::uint16_t{0};
}

// Whether a builtin libclang does not name, `char8_t`, is the type.
bool is_char8(CXType canonical) {
    return canonical.kind == CXType_Unexposed &&
           take(clang_getTypeSpelling(clang_getUnqualifiedType(canonical))) == "char8_t";
}

// Whether a record declares a destructor it neither defaults nor deletes: user
// code that runs where an object's lifetime ends. An instantiation may not
// expose its members as cursors, so the template it was instantiated from is
// asked too.
bool has_user_provided_destructor(CXCursor definition) {
    const auto declares = [](CXCursor record) {
        bool found = false;
        clang_visitChildren(
            record,
            [](CXCursor child, CXCursor, CXClientData data) {
                if (clang_getCursorKind(child) == CXCursor_Destructor && !first_defaulted(child) &&
                    clang_CXXMethod_isDeleted(child) == 0) {
                    *static_cast<bool*>(data) = true;
                    return CXChildVisit_Break;
                }
                return CXChildVisit_Continue;
            },
            &found);
        return found;
    };
    if (clang_Cursor_isNull(definition) != 0) {
        return false;
    }
    const CXCursor primary = clang_getSpecializedCursorTemplate(definition);
    return declares(definition) || (clang_Cursor_isNull(primary) == 0 && declares(primary));
}

bool modeled_element(CXType element);

// [variant.dtor] makes destruction trivial when every alternative has
// trivial destruction. Library implementation bases can still contain
// destructor declarations. Apply the guarantee only to a resolved library
// specialization whose alternatives are all modeled built-in scalars.
bool scalar_variant(CXType type, CXCursor definition) {
    if (library_kind(definition) != source::RepresentationKind::Variant ||
        !clang_Location_isInSystemHeader(clang_getCursorLocation(definition)))
        return false;
    const int count = clang_Type_getNumTemplateArguments(type);
    for (int i = 0; i < count; ++i) {
        if (!modeled_element(clang_Type_getTemplateArgumentAsType(type, static_cast<unsigned>(i))))
            return false;
    }
    return count > 0;
}

// Whether destroying an object of `record` runs code of the program's: a
// user-provided destructor of the class, of a base, or of a member's class, at
// any depth.
bool destruction_runs_user_code(CXCursor record, unsigned depth = 0) {
    std::size_t remaining = 4096;
    const auto walk = [&](const auto& self, CXType written, unsigned level) -> bool {
        if (remaining == 0 || level > kMaxExpressionDepth)
            return true;
        --remaining;
        auto type = clang_getCanonicalType(written);
        if (type.kind == CXType_ConstantArray) {
            const auto count = clang_getArraySize(type);
            return count < 0 || (count != 0 && self(self, clang_getArrayElementType(type), level + 1));
        }
        if (type.kind == CXType_Invalid)
            return true;
        if (type.kind != CXType_Record)
            return false;
        const auto definition = clang_getCursorDefinition(clang_getTypeDeclaration(type));
        if (clang_Cursor_isNull(definition))
            return true;
        if (scalar_variant(type, definition))
            return false;
        if (has_user_provided_destructor(definition))
            return true;
        std::vector<CXCursor> parts;
        clang_visitCXXBaseClasses(
            type,
            [](CXCursor base, CXClientData data) {
                auto& out = *static_cast<std::vector<CXCursor>*>(data);
                out.push_back(base);
                return out.size() >= 4096 ? CXVisit_Break : CXVisit_Continue;
            },
            &parts);
        if (parts.size() >= remaining)
            return true;
        clang_Type_visitFields(
            type,
            [](CXCursor field, CXClientData data) {
                auto& out = *static_cast<std::vector<CXCursor>*>(data);
                out.push_back(field);
                return out.size() >= 4096 ? CXVisit_Break : CXVisit_Continue;
            },
            &parts);
        if (parts.size() >= remaining)
            return true;
        return std::ranges::any_of(parts,
                                   [&](CXCursor part) { return self(self, clang_getCursorType(part), level + 1); });
    };
    return walk(walk, clang_getCursorType(record), depth);
}

// Whether `record` or a base of it, at any depth, has a destructor the program
// provides. An incomplete class or an unbounded hierarchy counts as one.
bool hierarchy_provides_destructor(CXType record, unsigned depth = 0) {
    const CXCursor definition = clang_getCursorDefinition(clang_getTypeDeclaration(clang_getCanonicalType(record)));
    if (clang_Cursor_isNull(definition) != 0 || depth > kMaxExpressionDepth || has_user_provided_destructor(definition))
        return true;
    struct Scan {
        bool provided;
        unsigned depth;
    } scan{.provided = false, .depth = depth};
    clang_visitCXXBaseClasses(
        clang_getCanonicalType(record),
        [](CXCursor base, CXClientData data) {
            auto& state = *static_cast<Scan*>(data);
            state.provided = hierarchy_provides_destructor(clang_getCursorType(base), state.depth + 1);
            return state.provided ? CXVisit_Break : CXVisit_Continue;
        },
        &scan);
    return scan.provided;
}

// The width in bits of the target's `std::size_t`, which is every modeled
// sequence's `size_type`, or 0 when the target does not report one.
//
// Clang reports the target's pointer width, and `size_t` has that width on every
// target this implementation compiles for. That correspondence is not assumed
// where it matters: each length observation checks that the type Clang gave
// the `size()` call is exactly the modeled one, and refuses it otherwise.
unsigned size_width(CXCursor anywhere) {
    CXTargetInfo target = clang_getTranslationUnitTargetInfo(clang_Cursor_getTranslationUnit(anywhere));
    if (target == nullptr) {
        return 0;
    }
    const int width = clang_TargetInfo_getPointerWidth(target);
    clang_TargetInfo_dispose(target);
    return width == 32 || width == 64 ? static_cast<unsigned>(width) : 0U;
}

// The modeled length of a sequence: the target's `std::size_t`.
Type length_type(CXCursor anywhere) {
    Type length;
    const unsigned width = size_width(anywhere);
    if (width == 0U) {
        return length;
    }
    length.kind = TypeKind::Int;
    length.width = static_cast<std::uint16_t>(width);
    length.is_signed = false;
    length.spelling = "std::size_t";
    return length;
}

// Whether an element type is one a modeled sequence may hold: a built-in
// integer, `bool`, or a floating type the target models, whatever
// cv-qualification the view adds (RFC 0020 §1). Anything else would give an
// element place a value no version could state.
bool modeled_element(CXType element) {
    switch (clang_getCanonicalType(element).kind) {
        case CXType_Bool:
        case CXType_Char_S:
        case CXType_SChar:
        case CXType_Short:
        case CXType_Int:
        case CXType_Long:
        case CXType_LongLong:
        case CXType_Char_U:
        case CXType_UChar:
        case CXType_UShort:
        case CXType_UInt:
        case CXType_ULong:
        case CXType_ULongLong:
            return clang_isVolatileQualifiedType(clang_getCanonicalType(element)) == 0;
        case CXType_Float:
        case CXType_Double:
            return clang_isVolatileQualifiedType(clang_getCanonicalType(element)) == 0 &&
                   convert_type(element).kind == TypeKind::Float;
        default:
            return false;
    }
}

// Why a specialization of a modeled sequence is not one this implementation
// models, if it is not (RFC 0020 §1). Each condition is what the library
// summaries are stated for: a standard allocator, character traits of `char`,
// a dynamic extent, and scalar elements. `std::vector<bool>` is excluded by
// name: its `operator[]` returns a proxy object, not an element.
std::optional<std::string> sequence_refusal(CXType canonical, CXCursor declaration, source::RepresentationKind kind) {
    using K = source::RepresentationKind;
    if (clang_Type_getNumTemplateArguments(canonical) < 1) {
        return "its template arguments are not resolved";
    }
    const CXType element = clang_Type_getTemplateArgumentAsType(canonical, 0);
    if (kind == K::Vector) {
        if (clang_Type_getNumTemplateArguments(canonical) != 2 ||
            !is_standard_template(clang_Type_getTemplateArgumentAsType(canonical, 1), "allocator")) {
            return "a vector with an allocator other than std::allocator is not modeled";
        }
        const CXType allocated = clang_Type_getTemplateArgumentAsType(
            clang_getCanonicalType(clang_Type_getTemplateArgumentAsType(canonical, 1)), 0);
        if (clang_equalTypes(clang_getCanonicalType(allocated), clang_getCanonicalType(element)) == 0) {
            return "a vector whose allocator allocates another type is not modeled";
        }
        if (clang_getCanonicalType(element).kind == CXType_Bool) {
            return "std::vector<bool> is not modeled: its operator[] yields a proxy object rather than an element";
        }
    }
    if (kind == K::String) {
        const CXType character = clang_getCanonicalType(element);
        if (clang_Type_getNumTemplateArguments(canonical) != 3 ||
            (character.kind != CXType_Char_S && character.kind != CXType_Char_U) ||
            !is_standard_template(clang_Type_getTemplateArgumentAsType(canonical, 1), "char_traits") ||
            !is_standard_template(clang_Type_getTemplateArgumentAsType(canonical, 2), "allocator")) {
            return "only std::string, std::basic_string<char> with the standard traits and allocator, is modeled";
        }
    }
    if (kind == K::StringView) {
        const auto character = clang_getCanonicalType(element);
        const auto traits = clang_Type_getTemplateArgumentAsType(canonical, 1);
        if (clang_Type_getNumTemplateArguments(canonical) != 2 ||
            (character.kind != CXType_Char_S && character.kind != CXType_Char_U) ||
            !is_standard_template(traits, "char_traits") ||
            !clang_equalTypes(character, clang_getCanonicalType(
                                             clang_Type_getTemplateArgumentAsType(clang_getCanonicalType(traits), 0))))
            return "only std::string_view with standard character traits is modeled";
    }
    if (kind == K::Span) {
        // `std::dynamic_extent` is the largest value of `std::size_t`. A span
        // of static extent states its length in its type; it is not modeled.
        const unsigned width = size_width(declaration);
        const unsigned long long dynamic =
            width >= 64U ? std::numeric_limits<unsigned long long>::max() : (1ULL << width) - 1ULL;
        if (width == 0U || clang_Type_getNumTemplateArguments(canonical) != 2 ||
            clang_Cursor_getTemplateArgumentKind(declaration, 1) != CXTemplateArgumentKind_Integral ||
            clang_Cursor_getTemplateArgumentUnsignedValue(declaration, 1) != dynamic) {
            return "only a span of dynamic extent is modeled";
        }
    }
    if (!modeled_element(element)) {
        return "its element type '" + take(clang_getTypeSpelling(element)) +
               "' is not modeled: a modeled sequence holds built-in integers, floating values or bool";
    }
    return std::nullopt;
}

} // namespace

// The destructor `record` declares that it neither defaults nor deletes, if it
// declares one: user code that runs where an object's lifetime ends.
std::optional<CXCursor> provided_destructor(CXCursor record) {
    const CXCursor definition = clang_getCursorDefinition(record);
    if (clang_Cursor_isNull(definition) != 0) {
        return std::nullopt;
    }
    std::optional<CXCursor> found;
    clang_visitChildren(
        definition,
        [](CXCursor child, CXCursor, CXClientData data) {
            if (clang_getCursorKind(child) == CXCursor_Destructor && !first_defaulted(child) &&
                clang_CXXMethod_isDeleted(child) == 0) {
                *static_cast<std::optional<CXCursor>*>(data) = child;
                return CXChildVisit_Break;
            }
            return CXChildVisit_Continue;
        },
        &found);
    return found;
}

// The base or member of `record` whose destruction runs code of the program's,
// which destroying an object of `record` runs after its own destructor's body
// (C++ [class.dtor]), if there is one. When bases are planned independently,
// inspect every member rather than stopping at the first nontrivial base.
bool requires_program_destruction(CXType type) {
    type = clang_getCanonicalType(type);
    for (unsigned depth = 0; type.kind == CXType_ConstantArray; ++depth) {
        if (depth >= kMaxPlaceDepth)
            return true;
        type = clang_getCanonicalType(clang_getArrayElementType(type));
    }
    return type.kind == CXType_Record && destruction_runs_user_code(clang_getTypeDeclaration(type));
}

// Whether destroying an object of `type` may run a destructor the program
// provides. A standard library class modeled runs only its payloads' or its
// elements', whatever its own destructor does (TRUST.md TCB-LIB-002,
// TCB-LIB-014), and one that owns what it is instantiated with only that of
// those types (library_destruction.cpp); any other class whose destructor is
// provided counts as one.
bool destroys_program_object(CXType type, unsigned depth) {
    using K = source::RepresentationKind;
    type = clang_getCanonicalType(type);
    for (; type.kind == CXType_ConstantArray; type = clang_getCanonicalType(clang_getArrayElementType(type))) {
        if (++depth > kMaxPlaceDepth) {
            return true;
        }
    }
    if (type.kind != CXType_Record || !requires_program_destruction(type)) {
        return false;
    }
    if (depth > kMaxPlaceDepth) {
        return true;
    }
    if (const std::optional<bool> library =
            library_destruction(type, [&](CXType part) { return destroys_program_object(part, depth + 1); })) {
        return *library;
    }
    const CXCursor declaration = clang_getTypeDeclaration(type);
    const K kind = library_kind(declaration);
    if (source::is_sequence(kind)) {
        return sequence_refusal(type, declaration, kind).has_value();
    }
    if (kind != K::Record) {
        const int arguments = clang_Type_getNumTemplateArguments(type);
        for (int at = 0; at < arguments; ++at) {
            if (destroys_program_object(clang_Type_getTemplateArgumentAsType(type, static_cast<unsigned>(at)),
                                        depth + 1)) {
                return true;
            }
        }
        return arguments < 1;
    }
    if (has_user_provided_destructor(clang_getCursorDefinition(declaration))) {
        return true;
    }
    std::vector<CXType> parts;
    clang_visitCXXBaseClasses(
        type,
        [](CXCursor base, CXClientData data) {
            static_cast<std::vector<CXType>*>(data)->push_back(clang_getCursorType(base));
            return CXVisit_Continue;
        },
        &parts);
    clang_Type_visitFields(
        type,
        [](CXCursor field, CXClientData data) {
            static_cast<std::vector<CXType>*>(data)->push_back(clang_getCursorType(field));
            return CXVisit_Continue;
        },
        &parts);
    return clang_Cursor_isNull(clang_getCursorDefinition(declaration)) != 0 ||
           std::ranges::any_of(parts, [&](CXType part) { return destroys_program_object(part, depth + 1); });
}

std::optional<std::string> destroyed_part(CXCursor record, bool include_bases) {
    const CXCursor definition = clang_getCursorDefinition(record);
    if (clang_Cursor_isNull(definition) != 0) {
        return std::nullopt;
    }
    std::vector<CXCursor> parts;
    clang_visitChildren(
        definition,
        [](CXCursor child, CXCursor, CXClientData data) {
            const CXCursorKind kind = clang_getCursorKind(child);
            if (kind == CXCursor_FieldDecl || kind == CXCursor_CXXBaseSpecifier) {
                static_cast<std::vector<CXCursor>*>(data)->push_back(child);
            }
            return CXChildVisit_Continue;
        },
        &parts);
    for (const CXCursor part : parts) {
        if (!include_bases && clang_getCursorKind(part) == CXCursor_CXXBaseSpecifier)
            continue;
        CXType type = clang_getCanonicalType(clang_getCursorType(part));
        while (type.kind == CXType_ConstantArray) {
            type = clang_getCanonicalType(clang_getArrayElementType(type));
        }
        if (type.kind == CXType_Record && destruction_runs_user_code(clang_getTypeDeclaration(type))) {
            return std::string(clang_getCursorKind(part) == CXCursor_CXXBaseSpecifier ? "base '" : "member '") +
                   take(clang_getCursorSpelling(part)) + "'";
        }
    }
    return std::nullopt;
}

// Where a cursor stands, as a diagnostic names it.
std::string describe_location(CXCursor at) {
    const source::SourceLocation where = presumed_location(clang_getCursorLocation(at));
    return where.file + ":" + std::to_string(where.line);
}

// The model a class template of the standard library's has, for a
// specialization the library gives. One the program writes out is a class of
// the program's, whatever it is named (TRUST.md TCB-LIB-002).
source::RepresentationKind library_kind(CXCursor declaration) {
    using K = source::RepresentationKind;
    CXCursor primary = clang_getSpecializedCursorTemplate(declaration);
    if (clang_Cursor_isNull(primary))
        return K::Record;
    primary = clang_getCanonicalCursor(primary);
    CXCursor parent = bridge::enclosing_scope(primary);
    while (clang_getCursorKind(parent) == CXCursor_Namespace && clang_Cursor_isInlineNamespace(parent))
        parent = bridge::enclosing_scope(parent);
    if (clang_getCursorKind(parent) != CXCursor_Namespace || take(clang_getCursorSpelling(parent)) != "std" ||
        clang_getCursorKind(bridge::enclosing_scope(parent)) != CXCursor_TranslationUnit)
        return K::Record;
    // This is declaration identity in the canonical standard namespace, not a
    // spelling of a source type. Alias expansion and substitution precede it.
    const std::string name = take(clang_getCursorSpelling(primary));
    // The standard sequences verified code may use (RFC 0020 §1). Which
    // specializations of them are modeled is decided with their arguments, in
    // `sequence_refusal`.
    const K kind = name == "variant"             ? K::Variant
                   : name == "optional"          ? K::Optional
                   : name == "expected"          ? K::Expected
                   : name == "pair"              ? K::Pair
                   : name == "tuple"             ? K::Tuple
                   : name == "array"             ? K::StdArray
                   : name == "vector"            ? K::Vector
                   : name == "basic_string"      ? K::String
                   : name == "basic_string_view" ? K::StringView
                   : name == "span"              ? K::Span
                                                 : K::Record;
    return kind == K::Record || library_entity(declaration) ? kind : K::Record;
}

// Whether `type`, canonical, is a specialization the library gives of its class
// template `name` (inline namespaces are transparent, as in `library_kind`).
bool is_standard_template(CXType type, std::string_view name) {
    const CXCursor declaration = clang_getTypeDeclaration(clang_getCanonicalType(type));
    CXCursor primary = clang_getSpecializedCursorTemplate(declaration);
    if (clang_Cursor_isNull(primary) != 0) {
        return false;
    }
    primary = clang_getCanonicalCursor(primary);
    return take(clang_getCursorSpelling(primary)) == name && in_std(primary) && library_entity(declaration);
}

// The same 64-bit pattern an integer literal of the underlying type carries.
// libclang's signed accessor sign-extends from the enumeration's own width, so an
// unsigned enumerator with its top bit set would otherwise arrive negative.
std::int64_t enumerator_value(CXCursor enumerator, bool underlying_is_signed) {
    if (underlying_is_signed)
        return clang_getEnumConstantDeclValue(enumerator);
    return static_cast<std::int64_t>(clang_getEnumConstantDeclUnsignedValue(enumerator));
}

// The refinements a record's members name, so a refined member's predicate
// reaches the member's own modeled type (SPEC.md 17.6).
//
// Clang canonicalizes a member's `Positive` to `int` exactly as it does a
// local's, so without this a declared refined member would be modeled as its
// base type and its construction would owe nothing. Passing the known
// refinements down is what lets the aggregate write path generate the member's
// obligation from the member's declared type, at the one site every write
// already uses.
Type convert_type(CXType type, unsigned depth, ReferenceModel references, const RefinementScope* known,
                  DestructorModel destructors) {
    CXType canonical = clang_getCanonicalType(type);
    if (canonical.kind == CXType_LValueReference || canonical.kind == CXType_RValueReference) {
        if (references != ReferenceModel::Referent) {
            Type reference;
            reference.spelling = take(clang_getTypeSpelling(canonical));
            return reference;
        }
        canonical = clang_getCanonicalType(clang_getPointeeType(canonical));
        if (canonical.kind == CXType_ConstantArray) {
            // REFINE-055. The element belongs to the written referent. Asking
            // for the element of a reference itself gives CXType_Invalid.
            type = reference_value_type(type);
        }
    }

    Type converted;
    converted.spelling = take(clang_getTypeSpelling(canonical));
    if (depth > 32)
        return converted;

    // A volatile glvalue is read for its effect, not for a value that is a
    // function of anything CPPL models, so it is not a modeled type at all
    // (AGENTS.md 11). `const` is not such a qualifier: it constrains writes,
    // and the value read is the ordinary one.
    if (clang_isVolatileQualifiedType(canonical) != 0) {
        return converted;
    }

    // Layout is asked only of built-in integer types, which always have one.
    long long size = 0;
    switch (canonical.kind) {
        case CXType_Void:
            converted.kind = TypeKind::Void;
            break;
        case CXType_Pointer: {
            converted.kind = TypeKind::Value;
            converted.representation.identity = "pointer:" + converted.spelling;
            converted.representation.name = converted.spelling;
            converted.representation.kind = source::RepresentationKind::Pointer;
            Type state;
            state.kind = TypeKind::Bool;
            state.spelling = "bool";
            converted.projections.push_back(state);
            break;
        }
        case CXType_ConstantArray:
        case CXType_Record: {
            if (canonical.kind == CXType_Record) {
                if (auto collection = collection_type(type, depth, known))
                    return std::move(*collection);
            }
            using K = source::RepresentationKind;
            const bool array = canonical.kind == CXType_ConstantArray;
            const CXCursor declaration = clang_getTypeDeclaration(canonical);
            const CXCursor definition = clang_getCursorDefinition(declaration);
            converted.kind = TypeKind::Value;
            auto& model = converted.representation;
            model.name = converted.spelling;
            model.identity = array ? "array:" + converted.spelling : take(clang_getCursorUSR(declaration));
            model.kind = array ? K::Array : library_kind(declaration);
            if (model.identity.empty()) {
                converted.kind = TypeKind::Unsupported;
                break;
            }
            // A modeled sequence is an abstract value with one observation, its
            // length (RFC 0020 §2). Its data members are the library's private
            // layout and are never read (TRUST.md TCB-LIB-002), and it has no
            // structural state model, so `cases` and `decompose` refuse it.
            if (source::is_sequence(model.kind)) {
                if (auto refusal = sequence_refusal(canonical, declaration, model.kind)) {
                    model.rejection = std::move(*refusal);
                    break;
                }
                Type length = length_type(declaration);
                if (length.kind != TypeKind::Int) {
                    model.rejection = "the target does not report the width of std::size_t";
                    break;
                }
                converted.projections.push_back(std::move(length));
                break;
            }
            if (!array && model.kind == K::Record && clang_Cursor_isNull(definition)) {
                model.rejection = "proof decomposition unavailable for incomplete type";
                break;
            }
            const auto component = [&](CXType child, std::string name, CXCursor origin, bool accessible = true) {
                const auto nested_lifetime =
                    (array || model.kind == K::Record) ? destructors : DestructorModel::Refused;
                Type resolved = convert_type(child, depth + 1, ReferenceModel::Opaque, known, nested_lifetime);
                if (resolved.kind == TypeKind::Unsupported) {
                    model.rejection = "component '" + name + "' has an unmodeled type '" + resolved.spelling + "'";
                    return;
                }
                // A member's or element's declared refinement belongs to that
                // storage's type, so every crossing into it owes the predicate
                // (SPEC.md 17.6). An array element's refinement is the element
                // type's own, which is why the origin need not be a field.
                if (known != nullptr) {
                    // One written inside the member's type is the base type in
                    // the specialization, and no storage here would state it.
                    if (clang_getCursorKind(origin) == CXCursor_FieldDecl) {
                        if (const auto refined =
                                refined_library_argument(origin, LibraryTemplates::Contents, known->aliases)) {
                            // An erased predicate is a refusal of the type itself. Leaving
                            // a partial list of projections would change the field indices.
                            converted.kind = TypeKind::Unsupported;
                            model.rejection =
                                "component '" + name + "': " + refined_template_argument_refusal(*refined);
                            return;
                        }
                    }
                    auto member_refinements = refinements_of(origin, child, *known);
                    if (!member_refinements) {
                        model.rejection = "component '" + name + "' has " + member_refinements.error().message;
                        return;
                    }
                    resolved.refinements = std::move(*member_refinements);
                }
                // A bit-field holds the values of its width (bit_fields.cpp).
                if (clang_getCursorKind(origin) == CXCursor_FieldDecl) {
                    std::expected<Type, std::string> storage = bit_field_type(origin, resolved);
                    if (!storage) {
                        model.rejection = std::move(storage.error());
                        return;
                    }
                    resolved = std::move(*storage);
                }
                converted.projections.push_back(std::move(resolved));
                model.components.push_back(
                    {std::move(name), presumed_location(clang_getCursorLocation(origin)), accessible});
            };
            if (array || model.kind == K::StdArray) {
                long long count = array ? clang_getArraySize(canonical) : -1;
                // Take the element type from the written array type, not the
                // canonical one: canonicalizing discards the alias a refinement
                // is named by, and the element's predicate would be lost with
                // it (SPEC.md 17.3).
                CXType element =
                    array ? written_array_element(type) : clang_Type_getTemplateArgumentAsType(canonical, 0);
                if (array && element.kind == CXType_Invalid && known != nullptr && !known->empty()) {
                    converted.kind = TypeKind::Unsupported;
                    model.rejection = "the written array element type could not be resolved";
                    break;
                }
                if (array && element.kind == CXType_Invalid)
                    element = clang_getArrayElementType(canonical);
                if (!array && clang_Cursor_getTemplateArgumentKind(declaration, 1) == CXTemplateArgumentKind_Integral)
                    count = clang_Cursor_getTemplateArgumentValue(declaration, 1);
                if (count < 0 || count > 256) {
                    model.rejection = "array extent is unavailable or exceeds the proof resource limit";
                    break;
                }
                // With zero elements the component walk cannot reject an
                // unsupported element type (SPEC: STDMODEL-010).
                if (!array && count == 0 && !modeled_element(element)) {
                    model.rejection = "zero-extent std::array needs a modeled scalar element type";
                    break;
                }
                // A refinement written as `std::array`'s element type is the
                // base type in the specialization, and no content invariant is
                // modeled for an array: reading one as the base type would
                // accept writes the declaration says it refuses, so it is
                // refused instead (SPEC.md STDMODEL-020).
                if (!array && known != nullptr) {
                    const auto stated = array_element_refinements(type, *known);
                    if (!stated || !stated->empty()) {
                        model.rejection = stated ? "its element type is written as the refinement '" +
                                                       stated->front().name +
                                                       "', which std::array does not state; a built-in array of "
                                                       "that refinement has refined elements (SPEC.md STDMODEL-020)"
                                                 : "it has " + stated.error().message;
                        break;
                    }
                }
                for (long long i = 0; i < count; ++i)
                    component(element, std::to_string(i), declaration);
            } else if (model.kind != K::Record) {
                const int count = clang_Type_getNumTemplateArguments(canonical);
                if (count < 0 || count > 64) {
                    model.rejection = "template arguments are unresolved or exceed the proof resource limit";
                    break;
                }
                // A refinement written as a component's type is the base type in
                // the specialization, as an array's element type is.
                if (source::is_product(model.kind) && known != nullptr) {
                    if (auto refined = refined_component(type, *known)) {
                        model.rejection = std::move(*refined);
                        break;
                    }
                }
                if (model.kind == K::Variant) {
                    Type tag;
                    tag.kind = TypeKind::Int;
                    tag.width = 64;
                    tag.is_signed = false;
                    tag.spelling = "unsigned long long";
                    converted.projections.push_back(tag);
                } else if (model.kind == K::Optional || model.kind == K::Expected) {
                    converted.projections.push_back(boolean_type());
                }
                for (int i = 0; i < count; ++i) {
                    CXType argument = clang_Type_getTemplateArgumentAsType(canonical, static_cast<unsigned>(i));
                    if (model.kind == K::Expected && i == 0 && argument.kind == CXType_Void) {
                        Type empty;
                        empty.kind = TypeKind::Value;
                        empty.spelling = "void";
                        empty.representation.identity = "unit";
                        converted.projections.push_back(empty);
                        model.components.push_back({"value", {}, true});
                    } else {
                        component(argument, model.kind == K::Pair ? (i == 0 ? "first" : "second") : std::to_string(i),
                                  declaration);
                    }
                }
            } else {
                if (clang_getCursorKind(definition) == CXCursor_UnionDecl) {
                    model.rejection = "a union requires an independently justified active-member model";
                    break;
                }
                // The members of the bases a record decomposes into are its
                // own first ones (`record_fields`); any other base holds
                // storage they leave out (SPEC.md CLASS-015).
                if (record_has_base(canonical)) {
                    if (std::expected<std::vector<CXType>, std::string> base = bridge::base_decomposition(canonical);
                        !base) {
                        model.rejection = "its base subobject is not modeled: " + base.error() + " (SPEC.md CLASS-015)";
                        break;
                    }
                }
                // A value conversion, reference, copy or temporary must not
                // bypass destruction of a base merely because its fields
                // have a valid product representation. Scoped lowering may
                // use that representation only when it schedules the entire
                // destruction plan before introducing the local.
                // A member whose class the program destroys is a component of
                // its own, refused where it is converted.
                if (destructors == DestructorModel::Refused && hierarchy_provides_destructor(canonical)) {
                    model.rejection = "it or a base of it has a user-provided destructor, which runs where an object's "
                                      "lifetime ends and is modeled only where it is verified and the object is a "
                                      "local a block declares (SPEC.md CLASS-005, CLASS-015)";
                    break;
                }
                const auto fields = record_fields(canonical);
                for (std::size_t ordinal = 0; ordinal < fields.size(); ++ordinal) {
                    const auto field = fields[ordinal];
                    const auto before = model.components.size();
                    component(clang_getCursorType(field), bridge::field_spelling(canonical, fields, ordinal), field,
                              clang_getCXXAccessSpecifier(field) == CX_CXXPublic);
                    if (model.components.size() == before)
                        model.omitted_fields.push_back(ordinal);
                }
                if (model.rejection.empty() && library_record(definition) &&
                    std::ranges::any_of(model.components, [](const auto& held) { return !held.accessible; })) {
                    model.rejection = "it is a class of the library, whose private members are the library's own";
                }
            }
            break;
        }
        case CXType_Enum: {
            // An enumeration holds a value of its underlying type. A scoped one,
            // or an unscoped one with a fixed underlying type, holds exactly that
            // type's values; an unscoped one without a fixed type holds those of
            // the narrowest integer type holding its enumerators, and is that
            // type (enumerations.cpp, [dcl.enum]/8). One whose declaration does
            // not show which is read as the whole underlying type, which asks
            // more, never less. Its enumerators are its named states either way
            // (SPEC.md 20.1).
            // The two the projector declares for `@Z` and `@N` stand for the
            // integers instead, the integer type of width 0 (domains.cpp).
            if (const std::optional<bool> natural = mathematical_domain(canonical)) {
                converted.kind = TypeKind::Int;
                converted.width = 0;
                converted.is_signed = !*natural;
                converted.spelling = *natural ? "@N" : "@Z";
                break;
            }
            const CXCursor declaration = clang_getTypeDeclaration(canonical);
            const CXCursor definition = clang_getCursorDefinition(declaration);
            const bool opaque_enumeration = clang_Cursor_isNull(definition) != 0;
            if (opaque_enumeration)
                break;
            const Type underlying = convert_type(clang_getEnumDeclIntegerType(declaration));
            // Bool-backed and wide enums remain outside this initial model.
            if (underlying.kind != TypeKind::Int)
                break;
            std::vector<Enumerator> enumerators;
            for (const CXCursor& child : children_of(definition)) {
                if (clang_getCursorKind(child) != CXCursor_EnumConstantDecl)
                    continue;
                enumerators.push_back(
                    Enumerator{take(clang_getCursorSpelling(child)), enumerator_value(child, underlying.is_signed)});
            }
            converted.kind = underlying.kind;
            converted.width = underlying.width;
            converted.is_signed = underlying.is_signed;
            if (const std::optional<bool> fixed = fixed_underlying_type(declaration); fixed && !*fixed) {
                const UnfixedValues values = unfixed_values(definition, underlying.is_signed);
                converted.width = values.width;
                converted.is_signed = values.is_signed;
            }
            converted.representation.identity = take(clang_getCursorUSR(declaration));
            converted.representation.name = take(clang_getTypeSpelling(canonical));
            converted.representation.enumerators = std::move(enumerators);
            converted.representation.kind = source::RepresentationKind::ScopedEnum;
            break;
        }
        case CXType_Bool:
            converted.kind = TypeKind::Bool;
            break;

        case CXType_Char_S:
        case CXType_SChar:
        case CXType_Short:
        case CXType_Int:
        case CXType_Long:
        case CXType_LongLong:
            size = clang_Type_getSizeOf(canonical);
            if (size > 0 && size <= 8) {
                converted.kind = TypeKind::Int;
                converted.is_signed = true;
                converted.width = static_cast<std::uint16_t>(size * 8);
            }
            break;

        case CXType_Char_U:
        case CXType_UChar:
        case CXType_UShort:
        case CXType_UInt:
        case CXType_ULong:
        case CXType_ULongLong:
        // C++ gives `char16_t` and `char32_t` the representation of the
        // unsigned `uint_least16_t` and `uint_least32_t`, and `char8_t` that of
        // `unsigned char`, on every target; Clang gives the width
        // ([basic.fundamental]).
        case CXType_Char16:
        case CXType_Char32:
            size = clang_Type_getSizeOf(canonical);
            if (size > 0 && size <= 8) {
                converted.kind = TypeKind::Int;
                converted.is_signed = false;
                converted.width = static_cast<std::uint16_t>(size * 8);
            }
            break;

        // `float` and `double` are binary32 and binary64 only where the
        // driver's target and options make them so (SPEC.md FLOAT-004), and
        // the analysis must lay them out alike. No other floating type is.
        case CXType_Float:
        case CXType_Double:
            size = clang_Type_getSizeOf(canonical);
            if (!floating_target().modeled) {
                converted.representation.rejection = floating_target().refusal;
            } else if ((canonical.kind == CXType_Float && size == 4) ||
                       (canonical.kind == CXType_Double && size == 8)) {
                converted.kind = TypeKind::Float;
                converted.width = static_cast<std::uint16_t>(size * 8);
            } else {
                converted.representation.rejection = "the analysis does not lay '" + converted.spelling +
                                                     "' out as IEC 559 binary32 or binary64 (SPEC.md FLOAT-004)";
            }
            break;
        case CXType_LongDouble:
        case CXType_Half:
        case CXType_Float16:
        case CXType_Float128:
        case CXType_BFloat16:
        case CXType_Ibm128:
            converted.representation.rejection = "only 'float' and 'double' are modeled floating types, as IEC 559 "
                                                 "binary32 and binary64 (SPEC.md FLOAT-004)";
            break;

        // Whether `wchar_t` is signed is the target's, and only the driver
        // says it; the analysis must give it the width the driver does.
        case CXType_WChar:
            if (const std::optional<WideCharacter>& wide = wide_character();
                wide && integer_width(clang_Type_getSizeOf(canonical)) != 0 &&
                integer_width(clang_Type_getSizeOf(canonical)) == wide->width) {
                converted.kind = TypeKind::Int;
                converted.is_signed = wide->is_signed;
                converted.width = wide->width;
            }
            break;

        default:
            if (is_char8(canonical) && integer_width(clang_Type_getSizeOf(canonical)) != 0) {
                converted.kind = TypeKind::Int;
                converted.is_signed = false;
                converted.width = integer_width(clang_Type_getSizeOf(canonical));
            }
            break;
    }

    return converted;
}

WideCharacterScope::WideCharacterScope(const std::optional<WideCharacter>& wide)
    : previous_(std::exchange(wide_character(), wide)) {}

WideCharacterScope::~WideCharacterScope() {
    wide_character() = previous_;
}

FloatingTargetScope::FloatingTargetScope(FloatingTarget target)
    : current_(floating_target()),
      previous_(std::exchange(current_, std::move(target))) {}

FloatingTargetScope::~FloatingTargetScope() {
    current_ = std::move(previous_);
}

std::string qualified_name_of(CXCursor cursor) {
    std::vector<std::string> parts;
    parts.push_back(take(clang_getCursorSpelling(cursor)));
    // A Law declared in a class is a member of it under a name ordinary C++
    // cannot write, which only the projector declares: it is named as its
    // author named it (compiler/frontend/src/class_laws.cpp).
    if (constexpr std::string_view law = "__cppl_law_"; parts.front().starts_with(law)) {
        parts.front().erase(0, law.size());
    }

    CXCursor parent = clang_getCursorSemanticParent(cursor);
    while (!clang_Cursor_isNull(parent) && clang_getCursorKind(parent) != CXCursor_TranslationUnit &&
           !clang_isInvalid(clang_getCursorKind(parent))) {
        std::string name = take(clang_getCursorSpelling(parent));
        // A library keeps its versions apart in an inline namespace of a
        // reserved name, `std::__1`, that no program writes.
        const bool version = clang_getCursorKind(parent) == CXCursor_Namespace &&
                             clang_Cursor_isInlineNamespace(parent) != 0 && name.starts_with("__");
        if (!name.empty() && !version) {
            parts.push_back(std::move(name));
        }
        const CXCursor next = clang_getCursorSemanticParent(parent);
        if (clang_equalCursors(next, parent) != 0) {
            break;
        }
        parent = next;
    }

    std::string qualified;
    for (auto& part : std::views::reverse(parts)) {
        if (!qualified.empty()) {
            qualified += "::";
        }
        qualified += part;
    }
    return qualified;
}

Expr unsupported_expression(CXCursor cursor, std::string reason) {
    Expr expr;
    expr.type = convert_type(clang_getCursorType(cursor));
    expr.location = presumed_location(clang_getCursorLocation(cursor));
    expr.node = Unsupported{std::move(reason)};
    return expr;
}

} // namespace cppl::clangbridge::detail
