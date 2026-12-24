#include "assumed_storage.hpp"

#include "asserting_attributes.hpp"
#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <cctype>
#include <clang-c/CXString.h>
#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

// Two promises a type makes of storage. `__restrict` has the compiler assume
// that what one pointer or reference designates is reached by no other name, so
// it may move a read before the write of another. An alias may state a better
// alignment than the type it stands for has, and an alias of a pointer
// `align_value`: C++ sees one type on either side of a conversion between the
// two, and every access through the alias is compiled for the better alignment
// (SPEC.md DECLCOVER-021, DEFINEDBEHAVIOR-011).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

// Whether `spelling` has `word` where no identifier goes on before or after it.
bool has_word(std::string_view spelling, std::string_view word) {
    const auto continues = [](char at) {
        return std::isalnum(static_cast<unsigned char>(at)) != 0 || at == '_';
    };
    for (std::size_t at = spelling.find(word); at != std::string_view::npos; at = spelling.find(word, at + 1)) {
        const std::size_t end = at + word.size();
        if ((at == 0 || !continues(spelling[at - 1])) && (end == spelling.size() || !continues(spelling[end]))) {
            return true;
        }
    }
    return false;
}

// Whether storage of the type `designated`, as it is written, is taken to be
// aligned better than storage of the type itself. An incomplete type and a
// function have no alignment, and state none.
bool better_aligned(CXType designated) {
    const long long own = clang_Type_getAlignOf(clang_getCanonicalType(designated));
    return own > 0 && clang_Type_getAlignOf(designated) > own;
}

std::string better_alignment_of(CXType designated) {
    const std::string own = take(clang_getTypeSpelling(clang_getUnqualifiedType(clang_getCanonicalType(designated))));
    return "'" + take(clang_getTypeSpelling(clang_getUnqualifiedType(designated))) + "', an alias aligned to " +
           std::to_string(clang_Type_getAlignOf(designated)) + " bytes where '" + own + "' is aligned to " +
           std::to_string(clang_Type_getAlignOf(clang_getCanonicalType(designated)));
}

} // namespace

bool restrict_qualified(CXCursor declaration) {
    return has_word(take(clang_getTypeSpelling(clang_getCanonicalType(clang_getCursorType(declaration)))),
                    "__restrict");
}

std::optional<std::string> assumed_alignment(CXType written) {
    std::vector<CXType> open{written};
    for (unsigned step = 0; !open.empty(); ++step) {
        const CXType type = open.back();
        open.pop_back();
        if (step > kMaxExpressionDepth) {
            return "a type nested too deeply to be followed";
        }
        // An `auto` that is not deduced yet, as in the pattern of a generic
        // lambda, is given as its own pointee: it designates nothing so far.
        if (const CXType designated = clang_getPointeeType(type);
            designated.kind != CXType_Invalid && clang_equalTypes(designated, type) == 0) {
            if (better_aligned(designated)) {
                return better_alignment_of(designated);
            }
            open.push_back(designated);
            continue;
        }
        if (const CXType element = clang_getArrayElementType(type); element.kind != CXType_Invalid) {
            open.push_back(element);
            continue;
        }
        if (const CXType result = clang_getResultType(type); result.kind != CXType_Invalid) {
            open.push_back(result);
            for (int at = 0; at < clang_getNumArgTypes(type); ++at) {
                open.push_back(clang_getArgType(type, static_cast<unsigned>(at)));
            }
            continue;
        }
        if (type.kind == CXType_Elaborated) {
            open.push_back(clang_Type_getNamedType(type));
            continue;
        }
        CXCursor declaration = clang_getTypeDeclaration(type);
        if (clang_getCursorKind(declaration) == CXCursor_TypeAliasTemplateDecl) {
            // What the pattern designates may be the argument, whose alignment
            // is gone where Clang substitutes it.
            for (int at = 0; at < clang_Type_getNumTemplateArguments(type); ++at) {
                const CXType argument = clang_Type_getTemplateArgumentAsType(type, static_cast<unsigned>(at));
                if (argument.kind == CXType_Invalid) {
                    continue;
                }
                if (better_aligned(argument)) {
                    return better_alignment_of(argument);
                }
                open.push_back(argument);
            }
            const std::vector<CXCursor> parts = children_of(declaration);
            const auto alias = std::ranges::find(parts, CXCursor_TypeAliasDecl, clang_getCursorKind);
            if (alias == parts.end()) {
                continue;
            }
            declaration = *alias;
        }
        const CXType underlying = clang_getTypedefDeclUnderlyingType(declaration);
        if (underlying.kind == CXType_Invalid) {
            continue;
        }
        if (has_attribute(declaration, "align_value")) {
            return "'" + take(clang_getCursorSpelling(declaration)) + "', an alias with the attribute 'align_value'";
        }
        open.push_back(underlying);
    }
    return std::nullopt;
}

std::string unproven_alignment() {
    return ", and nothing proves the alignment the compiler assumes by it; name the type itself (SPEC.md "
           "DECLCOVER-021, DEFINEDBEHAVIOR-011)";
}

namespace {

struct Scan {
    const std::string* prefix = nullptr;
    std::optional<std::string> refusal = std::nullopt;
};

// What an object `declaration` declares promises by its qualifier or attribute.
std::optional<std::string> promised_by(CXCursor declaration) {
    const CXCursorKind kind = clang_getCursorKind(declaration);
    if (kind != CXCursor_VarDecl && kind != CXCursor_ParmDecl && kind != CXCursor_FieldDecl) {
        return std::nullopt;
    }
    const std::string name = take(clang_getCursorSpelling(declaration));
    if (restrict_qualified(declaration)) {
        return "it uses '" + name +
               "', whose qualifier '__restrict' asserts that no other name reaches the object, which the compiler "
               "assumes and nothing proves; remove the qualifier (SPEC.md DECLCOVER-021)";
    }
    if (has_attribute(declaration, "align_value")) {
        return "it uses '" + name + "', a pointer with the attribute 'align_value'" + unproven_alignment();
    }
    return std::nullopt;
}

CXChildVisitResult visit(CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
    auto& scan = *static_cast<Scan*>(data);
    // Code an unsafe block holds is not verified code (SPEC.md 26).
    if (unsafe_marker_of(cursor, *scan.prefix).has_value()) {
        return CXChildVisit_Continue;
    }
    for (const CXCursor named : {cursor, clang_getCursorReferenced(cursor)}) {
        if (clang_Cursor_isNull(named) != 0) {
            continue;
        }
        scan.refusal = promised_by(named);
        if (scan.refusal.has_value()) {
            return CXChildVisit_Break;
        }
        if (const std::optional<std::string> alias = assumed_alignment(clang_getCursorType(named))) {
            scan.refusal = "it designates storage at line " +
                           std::to_string(bridge::presumed_location(clang_getCursorLocation(cursor)).line) + " by " +
                           *alias + unproven_alignment();
            return CXChildVisit_Break;
        }
    }
    return CXChildVisit_Recurse;
}

} // namespace

std::optional<std::string> assumed_storage(CXCursor body, const std::string& prefix) {
    Scan scan{.prefix = &prefix};
    clang_visitChildren(body, visit, &scan);
    return scan.refusal;
}

} // namespace cppl::clangbridge::detail
