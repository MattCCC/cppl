#include "refused_casts.hpp"

#include "places.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <array>
#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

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
           clang_getCursorKind(clang_getCursorSemanticParent(parent)) == CXCursor_TranslationUnit;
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

// Why a static, C-style or functional cast is refused, if it is: a downcast,
// or a conversion to or from a pointer that is not to the type its operand
// already has.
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
    const std::string from =
        "a cast from '" + spelling_of(source) + "' to '" + spelling_of(target) + "' at line " + line_of(cast);
    const std::optional<CXCursor> source_class = class_of(source);
    const std::optional<CXCursor> target_class = class_of(target);
    if (source_class.has_value() && target_class.has_value() && derives_from(*target_class, *source_class, 0)) {
        return from + ", a downcast: the dynamic type it requires of the object is not modeled (SPEC.md "
                      "DEFINEDBEHAVIOR-017)";
    }
    if (!is_pointer(source) && !is_pointer(target)) {
        return std::nullopt;
    }
    if (clang_equalTypes(clang_getUnqualifiedType(clang_getCanonicalType(source)),
                         clang_getUnqualifiedType(clang_getCanonicalType(target))) != 0) {
        return std::nullopt;
    }
    return from + ", which forms a pointer to, or a value from, storage of another type: it proves no alignment, "
                  "provenance or type access (SPEC.md DEFINEDBEHAVIOR-012, EDGECASE-023)";
}

// Why a cursor is refused, if it is one of the casts or byte views.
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
            return "a dynamic_cast at line " + line_of(cursor) +
                   ": the dynamic type it tests is not modeled (SPEC.md DEFINEDBEHAVIOR-017)";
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

} // namespace cppl::clangbridge::detail
