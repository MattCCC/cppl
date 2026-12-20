#include "refused_casts.hpp"

#include "places.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <array>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// Casts and byte views in a verified body (SPEC.md T.12, T.17, T.24, Annex
// Z.22 to Z.24). None is modeled. A pointer or reference a cast forms to
// another type proves nothing of the alignment, provenance or type access of
// what it designates; removing `const` grants no permission to write; a
// downcast owes a dynamic type no fact here states; and an object's bytes are
// not its value. Each is refused by name where the body uses it, reached or
// not, rather than by whatever its result is then used as: a local of a type
// that is not modeled, or a dereference of storage the lowering cannot
// identify. Arithmetic, enumeration and `void` casts, and a cast to the type
// its operand already has, are modeled where they are lowered.
namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::take;

// SPEC: EXPR-024, CONSTRUCT-066, CONSTRUCT-067. Clang reports the referred
// type of a glvalue. A const reference to exactly the same integer object
// reads its current version. Never expose an address or a write capability.
std::optional<CXCursor> integer_reference_source(CXCursor cast) {
    const auto kind = clang_getCursorKind(cast);
    if (kind != CXCursor_CXXConstCastExpr && kind != CXCursor_CXXReinterpretCastExpr)
        return std::nullopt;
    const CXType target = clang_getCanonicalType(clang_getCursorType(cast));
    if (!clang_isConstQualifiedType(target) || clang_isVolatileQualifiedType(target) || target.kind < CXType_Bool ||
        target.kind > CXType_Int128)
        return std::nullopt;
    std::optional<CXCursor> named;
    for (const CXCursor child : bridge::children_of(cast)) {
        if (!clang_isExpression(clang_getCursorKind(child)))
            continue;
        const CXCursor operand = bridge::strip_parens(child);
        const CXType origin = clang_getCanonicalType(clang_getCursorType(operand));
        if (named || clang_getCursorKind(operand) != CXCursor_DeclRefExpr || clang_isVolatileQualifiedType(origin) ||
            !clang_equalTypes(clang_getUnqualifiedType(origin), clang_getUnqualifiedType(target)))
            return std::nullopt;
        named = operand;
    }
    return named;
}

namespace {

// The functions that copy, compare or set an object's bytes or reinterpret
// them as another type, declared at global scope or in std.
constexpr auto kByteViews = std::to_array<std::string_view>({
    "bit_cast",
    "memcmp",
    "memcpy",
    "memmove",
    "memset",
    "__builtin_memcmp",
    "__builtin_memcpy",
    "__builtin_memmove",
    "__builtin_memset",
});

// How many bases deep a downcast's classes are compared.
constexpr unsigned kMaxBaseDepth = 64;

std::string line_of(CXCursor cursor) {
    return std::to_string(presumed_location(clang_getCursorLocation(cursor)).line);
}

std::string spelling_of(CXType type) {
    return take(clang_getTypeSpelling(type));
}

// Whether `declaration` is declared at global scope or in namespace std,
// through whatever inline namespaces and `extern "C"` blocks it is declared
// in, as a C library function and a compiler builtin are.
bool global_or_std(CXCursor declaration) {
    CXCursor parent = clang_getCursorSemanticParent(declaration);
    while (clang_getCursorKind(parent) == CXCursor_LinkageSpec ||
           (clang_getCursorKind(parent) == CXCursor_Namespace && clang_Cursor_isInlineNamespace(parent) != 0)) {
        parent = clang_getCursorSemanticParent(parent);
    }
    if (clang_getCursorKind(parent) == CXCursor_TranslationUnit) {
        return true;
    }
    return clang_getCursorKind(parent) == CXCursor_Namespace && take(clang_getCursorSpelling(parent)) == "std" &&
           clang_getCursorKind(bridge::enclosing_scope(parent)) == CXCursor_TranslationUnit;
}

// Whether the class `derived` has `base` among its bases, at any depth.
bool derives_from(CXCursor derived, CXCursor base, unsigned depth) {
    if (depth > kMaxBaseDepth) {
        return false;
    }
    const CXCursor definition = clang_getCursorDefinition(derived);
    if (clang_Cursor_isNull(definition) != 0) {
        return false;
    }
    for (const CXCursor child : bridge::children_of(definition)) {
        if (clang_getCursorKind(child) != CXCursor_CXXBaseSpecifier) {
            continue;
        }
        const CXCursor direct =
            clang_getCanonicalCursor(clang_getTypeDeclaration(clang_getCanonicalType(clang_getCursorType(child))));
        if (clang_equalCursors(direct, base) != 0 || derives_from(direct, base, depth + 1)) {
            return true;
        }
    }
    return false;
}

// The class a type names, looked through one pointer, when it names one.
std::optional<CXCursor> class_of(CXType type) {
    type = clang_getCanonicalType(type);
    if (type.kind == CXType_Pointer) {
        type = clang_getCanonicalType(clang_getPointeeType(type));
    }
    if (type.kind != CXType_Record) {
        return std::nullopt;
    }
    return clang_getCanonicalCursor(clang_getTypeDeclaration(type));
}

bool is_pointer(CXType type) {
    const CXTypeKind kind = clang_getCanonicalType(type).kind;
    return kind == CXType_Pointer || kind == CXType_MemberPointer || kind == CXType_NullPtr ||
           kind == CXType_BlockPointer || kind == CXType_ObjCObjectPointer;
}

bool is_array(CXType type) {
    const CXTypeKind kind = type.kind;
    return kind == CXType_ConstantArray || kind == CXType_IncompleteArray || kind == CXType_VariableArray ||
           kind == CXType_DependentSizedArray;
}

// Whether `target` lacks a const or volatile `source` has, on the object or on
// an array's elements.
bool drops_qualifier(CXType source, CXType target) {
    source = clang_getCanonicalType(source);
    target = clang_getCanonicalType(target);
    for (unsigned depth = 0; depth < kMaxBaseDepth; ++depth) {
        if ((clang_isConstQualifiedType(source) != 0 && clang_isConstQualifiedType(target) == 0) ||
            (clang_isVolatileQualifiedType(source) != 0 && clang_isVolatileQualifiedType(target) == 0)) {
            return true;
        }
        if (!is_array(source) || !is_array(target)) {
            return false;
        }
        source = clang_getCanonicalType(clang_getElementType(source));
        target = clang_getCanonicalType(clang_getElementType(target));
    }
    return true;
}

// What a cast's written type is read as. libclang gives a cast the type of
// the expression it forms, which for a cast to a reference is the type
// referred to, so whether the written type is a reference is read from its
// tokens and from what the names among them declare.
enum class Written : std::uint8_t { Value, Reference, Unread };

// The keywords a written type may hold that leave it read: none of them forms
// a reference or names a type by another expression or declaration.
constexpr auto kTypeKeywords = std::to_array<std::string_view>({
    "_BitInt", "__int128", "bool",     "char",  "char16_t", "char32_t", "char8_t",     "class",
    "const",   "double",   "enum",     "float", "int",      "long",     "short",       "signed",
    "struct",  "union",    "unsigned", "void",  "volatile", "wchar_t",  "static_cast",
});

// Whether `location` is where its text is written, not inside a macro's
// expansion, whose tokens the written text does not show.
bool written_here(CXSourceLocation location) {
    CXFile expanded_in = nullptr;
    CXFile spelled_in = nullptr;
    unsigned expanded = 0;
    unsigned spelled = 0;
    clang_getExpansionLocation(location, &expanded_in, nullptr, nullptr, &expanded);
    clang_getSpellingLocation(location, &spelled_in, nullptr, nullptr, &spelled);
    return expanded_in != nullptr && spelled_in != nullptr && clang_File_isEqual(expanded_in, spelled_in) != 0 &&
           expanded == spelled;
}

unsigned offset_of(CXSourceLocation location) {
    unsigned offset = 0;
    clang_getFileLocation(location, nullptr, nullptr, nullptr, &offset);
    return offset;
}

// What the type a name among a cast's written tokens declares is read as.
Written named(CXCursor reference) {
    if (clang_getCursorKind(reference) == CXCursor_NamespaceRef) {
        return Written::Value;
    }
    if (clang_getCursorKind(reference) != CXCursor_TypeRef) {
        return Written::Unread;
    }
    const CXTypeKind kind = clang_getCanonicalType(clang_getCursorType(reference)).kind;
    if (kind == CXType_LValueReference || kind == CXType_RValueReference) {
        return Written::Reference;
    }
    return kind == CXType_Unexposed || kind == CXType_Invalid ? Written::Unread : Written::Value;
}

// What the type `cast` is written to is read as: a reference where a token of
// it forms one or a name in it declares one, and unread where it is written
// in a macro's expansion or holds a token this does not read, such as a name
// of a template parameter, a template or a macro, or `decltype`.
Written written_type(CXCursor cast, CXCursor operand) {
    const CXSourceRange extent = clang_getCursorExtent(cast);
    if (!written_here(clang_getRangeStart(extent)) || !written_here(clang_getRangeEnd(extent))) {
        return Written::Unread;
    }
    const CXSourceRange inner = clang_getCursorExtent(operand);
    const unsigned inner_begin = offset_of(clang_getRangeStart(inner));
    const unsigned inner_end = offset_of(clang_getRangeEnd(inner));
    std::vector<std::pair<std::pair<unsigned, unsigned>, Written>> names;
    for (const CXCursor child : bridge::children_of(cast)) {
        if (clang_isReference(clang_getCursorKind(child)) != 0) {
            const CXSourceRange range = clang_getCursorExtent(child);
            names.push_back(
                {{offset_of(clang_getRangeStart(range)), offset_of(clang_getRangeEnd(range))}, named(child)});
        }
    }
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(cast);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, extent, &tokens, &count);
    Written written = count == 0 ? Written::Unread : Written::Value;
    bool reference = false;
    for (unsigned index = 0; index < count; ++index) {
        const unsigned at = offset_of(clang_getTokenLocation(unit, tokens[index]));
        if (at >= inner_begin && at < inner_end) {
            continue;
        }
        const std::string spelling = take(clang_getTokenSpelling(unit, tokens[index]));
        switch (clang_getTokenKind(tokens[index])) {
            case CXToken_Punctuation:
                reference = reference || spelling == "&" || spelling == "&&";
                break;
            case CXToken_Keyword:
                if (std::ranges::find(kTypeKeywords, spelling) == kTypeKeywords.end()) {
                    written = Written::Unread;
                }
                break;
            case CXToken_Identifier: {
                const auto name = std::ranges::find_if(
                    names, [&](const auto& entry) { return at >= entry.first.first && at < entry.first.second; });
                const Written read = name == names.end() ? Written::Unread : name->second;
                reference = reference || read == Written::Reference;
                if (read == Written::Unread) {
                    written = Written::Unread;
                }
                break;
            }
            default:
                break;
        }
    }
    clang_disposeTokens(unit, tokens, count);
    return reference ? Written::Reference : written;
}

// Why the downcast `cast` is not one whose object is known to be of the
// class it converts to (`downcast_origin`): it converts a pointer; the object
// it converts is reached through a reference, a pointer or `this`, so it may
// be a base subobject of an object of any class deriving from its own; or it
// is a most-derived object of a class that is not the target and does not
// derive from it, so the cast's behavior is undefined (C++
// [expr.static.cast]/2, [expr.dynamic.cast]/9).
std::string unknown_dynamic_type(CXCursor cast) {
    const std::optional<CXCursor> operand = bridge::downcast_operand(cast);
    if (!operand.has_value()) {
        return " of a pointer: the dynamic type it requires of the object pointed to is not modeled (SPEC.md "
               "DEFINEDBEHAVIOR-017)";
    }
    const CXCursor origin = bridge::beneath_upcasts(*operand);
    if (!bridge::most_derived_object(origin)) {
        return " of an object that may be a base subobject of an object of any class deriving from its own: its "
               "dynamic type, which the cast requires to be the target class or one deriving from it, is not known "
               "here (SPEC.md DEFINEDBEHAVIOR-017)";
    }
    return " of an object whose dynamic type is '" + spelling_of(clang_getCursorType(origin)) +
           "', which is not the target class and does not derive from it: the cast's behavior is undefined (SPEC.md "
           "DEFINEDBEHAVIOR-017)";
}

// Why a dynamic_cast is refused, if it is. A conversion to a reference to a
// base of the operand's class tests nothing and is the derived-to-base
// conversion ([expr.dynamic.cast]/5); one to a reference to a class deriving
// from the operand's is defined where the object's dynamic type is known to be
// that class or to derive from it (`downcast_origin`), and is then that
// object. Anything else tests a dynamic type this implementation does not
// know: a conversion of a pointer, whose result is null where the test fails,
// one to a class the dynamic type does not derive from, which throws
// `std::bad_cast`, and one of an object whose dynamic type is not known.
std::optional<std::string> dynamic_cast_refusal(CXCursor cast) {
    const std::string at = "a dynamic_cast at line " + line_of(cast);
    std::optional<CXCursor> operand;
    for (const CXCursor child : bridge::children_of(cast)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            operand = child;
        }
    }
    if (!operand.has_value()) {
        return at + ": its operand is not one this implementation reads (SPEC.md DEFINEDBEHAVIOR-017)";
    }
    const CXType source = clang_getCursorType(*operand);
    const CXType target = clang_getCursorType(cast);
    if (is_pointer(source) || is_pointer(target)) {
        return at + " converts a pointer, whose result is null where the dynamic type it tests is not the one "
                    "named: the dynamic type of an object pointed to is not modeled (SPEC.md DEFINEDBEHAVIOR-017)";
    }
    const std::optional<CXCursor> source_class = class_of(source);
    const std::optional<CXCursor> target_class = class_of(target);
    if (source_class.has_value() && target_class.has_value() &&
        (clang_equalCursors(*source_class, *target_class) != 0 || derives_from(*source_class, *target_class, 0))) {
        return std::nullopt;
    }
    if (bridge::downcast_origin(cast).has_value()) {
        return std::nullopt;
    }
    const std::optional<CXCursor> downcast = bridge::downcast_operand(cast);
    if (downcast.has_value() && bridge::most_derived_object(bridge::beneath_upcasts(*downcast))) {
        return at + " converts an object whose dynamic type is '" +
               spelling_of(clang_getCursorType(bridge::beneath_upcasts(*downcast))) +
               "', which is not the target class and does not derive from it, so it throws std::bad_cast, and an "
               "exception is not modeled (SPEC.md DEFINEDBEHAVIOR-017, EXCEPT-001)";
    }
    return at + ": the object it converts may be a base subobject of an object of any class deriving from its "
                "own, so the dynamic type it tests is not known here (SPEC.md DEFINEDBEHAVIOR-017)";
}

// Why a static, C-style or functional cast is refused, if it is: a downcast;
// a conversion to or from a pointer that is not to the type its operand
// already has; a reference to storage of another type, as a reinterpret_cast
// forms; or one that removes const or volatile, as a const_cast does. A cast
// to a reference whose operand is converted first binds a temporary of the
// type it refers to, and so has that type as its operand.
std::optional<std::string> converting_cast(CXCursor cast) {
    const CXType target = clang_getCursorType(cast);
    if (clang_getCanonicalType(target).kind == CXType_Void) {
        return std::nullopt;
    }
    std::optional<CXCursor> operand;
    for (const CXCursor child : bridge::children_of(cast)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            operand = child;
        }
    }
    if (!operand.has_value()) {
        return std::nullopt;
    }
    const CXType source = clang_getCursorType(*operand);
    const std::string from = "a cast from '" + spelling_of(source) + "' to ";
    const std::string at = " at line " + line_of(cast);
    const std::optional<CXCursor> source_class = class_of(source);
    const std::optional<CXCursor> target_class = class_of(target);
    if (source_class.has_value() && target_class.has_value() && derives_from(*target_class, *source_class, 0)) {
        if (bridge::downcast_origin(cast).has_value()) {
            return std::nullopt;
        }
        return from + "'" + spelling_of(target) + "'" + at + ", a downcast" + unknown_dynamic_type(cast);
    }
    const bool same = clang_equalTypes(clang_getUnqualifiedType(clang_getCanonicalType(source)),
                                       clang_getUnqualifiedType(clang_getCanonicalType(target))) != 0;
    const bool pointer = is_pointer(source) || is_pointer(target);
    const bool dropping = drops_qualifier(source, target);
    const std::string another = ", which forms a pointer to, or a value from, storage of another type: it proves no "
                                "alignment, provenance or type access (SPEC.md DEFINEDBEHAVIOR-012, EDGECASE-023)";
    if (!dropping && same) {
        return std::nullopt;
    }
    if (!dropping && pointer) {
        return from + "'" + spelling_of(target) + "'" + at + another;
    }
    const Written written = written_type(cast, *operand);
    const bool reference = written == Written::Reference;
    const std::string to = (reference ? "a reference to '" : "'") + spelling_of(target) + "'" + at;
    const std::string unread = ", whose written type is not read here, so it may form a reference that ";
    if (dropping && written != Written::Value) {
        return from + to + (reference ? ", which " : unread) +
               "removes const or volatile from the object it refers to: removing const grants no permission to "
               "write the object (SPEC.md EDGECASE-022)";
    }
    if (same) {
        return std::nullopt;
    }
    if (pointer) {
        return from + to + another;
    }
    if (written == Written::Value ||
        (source_class.has_value() && target_class.has_value() && derives_from(*source_class, *target_class, 0))) {
        return std::nullopt;
    }
    return from + to + (reference ? ", which binds a reference" : unread + "is bound") +
           " to storage of another type: it proves no alignment, provenance or type access (SPEC.md "
           "DEFINEDBEHAVIOR-012, EDGECASE-023)";
}

// Why a cursor is refused, if it is one of the casts, a typeid or a byte view.
std::optional<std::string> refusal_of(CXCursor cursor) {
    switch (clang_getCursorKind(cursor)) {
        case CXCursor_CXXReinterpretCastExpr:
            return "a reinterpret_cast at line " + line_of(cursor) +
                   ": the pointer or reference it forms proves no alignment, provenance or type access "
                   "(SPEC.md DEFINEDBEHAVIOR-012, EDGECASE-023)";
        case CXCursor_CXXConstCastExpr:
            return "a const_cast at line " + line_of(cursor) +
                   ": removing const grants no permission to write the object (SPEC.md EDGECASE-022)";
        case CXCursor_CXXDynamicCastExpr:
            return dynamic_cast_refusal(cursor);
        case CXCursor_CXXTypeidExpr:
            return "a typeid at line " + line_of(cursor) +
                   ": the std::type_info object it yields, which identifies a type, the dynamic type of a "
                   "polymorphic object's included, is not modeled (SPEC.md EXPR-025)";
        case CXCursor_BuiltinBitCastExpr:
            return "a bit cast at line " + line_of(cursor) +
                   ": an object's bytes are not its value (SPEC.md DEFINEDBEHAVIOR-024, EDGECASE-024)";
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXFunctionalCastExpr:
            return converting_cast(cursor);
        case CXCursor_DeclRefExpr: {
            const CXCursor named = clang_getCursorReferenced(cursor);
            const CXCursorKind kind = clang_getCursorKind(named);
            if (kind != CXCursor_FunctionDecl && kind != CXCursor_FunctionTemplate) {
                return std::nullopt;
            }
            const std::string name = take(clang_getCursorSpelling(named));
            if (std::ranges::find(kByteViews, name) == kByteViews.end() || !global_or_std(named)) {
                return std::nullopt;
            }
            return "it calls '" + name + "' at line " + line_of(cursor) +
                   ", which reads or writes an object's bytes: an object's bytes are not its value (SPEC.md "
                   "DEFINEDBEHAVIOR-024, EDGECASE-024)";
        }
        default:
            return std::nullopt;
    }
}

struct Scan {
    const std::string* prefix = nullptr;
    std::optional<std::string> refusal;
};

CXChildVisitResult visit(CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
    auto& scan = *static_cast<Scan*>(data);
    // Code an unsafe block holds is not verified code (SPEC.md 26).
    if (unsafe_marker_of(cursor, *scan.prefix).has_value()) {
        return CXChildVisit_Continue;
    }
    if (integer_reference_source(cursor))
        return CXChildVisit_Recurse;
    if (bridge::type_identity_comparison(cursor).has_value())
        return CXChildVisit_Continue;
    if (clang_getCursorKind(cursor) == CXCursor_MemberRefExpr &&
        clang_getCursorKind(clang_getCursorReferenced(cursor)) == CXCursor_FieldDecl) {
        const auto children = bridge::children_of(cursor);
        if (children.size() == 1 && bridge::base_pointer_origin(children.front()))
            return CXChildVisit_Continue;
    }
    if (std::optional<std::string> refusal = refusal_of(cursor)) {
        scan.refusal = std::move(refusal);
        return CXChildVisit_Break;
    }
    return CXChildVisit_Recurse;
}

} // namespace

std::optional<std::string> refused_cast(CXCursor body, const std::string& prefix) {
    Scan scan{.prefix = &prefix};
    clang_visitChildren(body, visit, &scan);
    return scan.refusal;
}

std::optional<CXCursor> named_reference_source(CXCursor cast) {
    if (clang_getCursorKind(cast) != CXCursor_CXXStaticCastExpr)
        return std::nullopt;
    std::optional<CXCursor> source;
    for (const CXCursor child : bridge::children_of(cast)) {
        if (!clang_isExpression(clang_getCursorKind(child)))
            continue;
        const auto operand = bridge::strip_parens(child);
        if (source || clang_getCursorKind(operand) != CXCursor_DeclRefExpr ||
            written_type(cast, child) != Written::Reference ||
            !clang_equalTypes(clang_getCanonicalType(clang_getCursorType(cast)),
                              clang_getCanonicalType(clang_getCursorType(operand))))
            return std::nullopt;
        source = operand;
    }
    return source;
}

bool casts_to_value(CXCursor cast) {
    for (const CXCursor child : bridge::children_of(cast)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            return written_type(cast, child) == Written::Value;
        }
    }
    return false;
}

} // namespace cppl::clangbridge::detail
