#include "library_arguments.hpp"

#include "collect.hpp"
#include "cppl/clang/bridge.hpp"
#include "places.hpp"
#include "refinements.hpp"

#include <algorithm>
#include <array>
#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// A refinement written as a template argument is its base type in the
// specialization, so an `optional<Index>` holds any value of the base type and
// nothing charges the predicate of what it is given (SPEC.md STDMODEL-020). It
// is refused where it is written, as a pair's, a tuple's and an array's is.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

bool is_alias(CXCursorKind kind) {
    return kind == CXCursor_TypeAliasDecl || kind == CXCursor_TypedefDecl || kind == CXCursor_TypeAliasTemplateDecl;
}

// Whether `cursor` is declared in namespace `std`, its inline namespaces
// included.
bool in_standard_library(CXCursor cursor) {
    CXCursor scope = clang_getCursorSemanticParent(cursor);
    while (clang_getCursorKind(scope) == CXCursor_Namespace && clang_Cursor_isInlineNamespace(scope) != 0) {
        scope = clang_getCursorSemanticParent(scope);
    }
    return clang_getCursorKind(scope) == CXCursor_Namespace && take(clang_getCursorSpelling(scope)) == "std";
}

bool holds_argument(std::string_view name, LibraryTemplates refused) {
    static constexpr std::array<std::string_view, 4> sums{"optional", "variant", "expected", "make_optional"};
    static constexpr std::array<std::string_view, 6> scalar_arguments{"unique_ptr",  "shared_ptr",  "weak_ptr",
                                                                      "make_unique", "make_shared", "in_range"};
    static constexpr std::array<std::string_view, 4> sequences{"vector", "basic_string", "span", "basic_string_view"};
    static constexpr std::array<std::string_view, 5> products{"pair", "tuple", "array", "make_pair", "make_tuple"};
    return std::ranges::contains(sums, name) || std::ranges::contains(scalar_arguments, name) ||
           (refused != LibraryTemplates::Sums && std::ranges::contains(sequences, name)) ||
           (refused == LibraryTemplates::Every && std::ranges::contains(products, name));
}

// The refinement the type `declaration` names is, or is written with, through
// aliases. A class ends the walk: a member it declares at a refinement is
// charged where the class is constructed.
std::optional<std::string> named_refinement(CXCursor declaration, const std::vector<Selection::Refinement>& known,
                                            unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return "unresolved alias chain";
    }
    const auto entry = std::ranges::find(known, physical_offset(declaration), &Selection::Refinement::alias_offset);
    if (entry != known.end()) {
        return entry->name;
    }
    const CXCursorKind kind = clang_getCursorKind(declaration);
    if (!is_alias(kind) && kind != CXCursor_VarDecl && kind != CXCursor_ParmDecl && kind != CXCursor_FieldDecl) {
        return std::nullopt;
    }
    const CXCursor initializer = clang_Cursor_getVarDeclInitializer(declaration);
    for (const CXCursor child : children_of(declaration)) {
        if (clang_Cursor_isNull(initializer) == 0 && clang_equalCursors(child, initializer) != 0) {
            break;
        }
        const CXCursorKind named = clang_getCursorKind(child);
        if (named == CXCursor_TypeRef || named == CXCursor_TemplateRef || named == CXCursor_TypeAliasDecl) {
            const CXCursor next = named == CXCursor_TypeAliasDecl ? child : clang_getCursorReferenced(child);
            if (auto refinement = named_refinement(next, known, depth + 1)) {
                return refinement;
            }
        }
    }
    return std::nullopt;
}

} // namespace

// The references a declaration or an expression holds directly stand in the
// order they are written, so a template stands before its arguments.
std::optional<RefinedTemplateArgument> refined_library_argument(CXCursor cursor, LibraryTemplates refused,
                                                                const std::vector<Selection::Refinement>& known,
                                                                bool nested, unsigned depth) {
    if (known.empty() || depth > kMaxExpressionDepth) {
        return std::nullopt;
    }
    const bool expression = clang_isExpression(clang_getCursorKind(cursor)) != 0;
    std::optional<std::string> holder;
    const auto enter = [&](CXCursor named) {
        const std::string name = take(clang_getCursorSpelling(named));
        if (!holder.has_value() && in_standard_library(named) &&
            holds_argument(name, nested ? LibraryTemplates::Every : refused)) {
            holder = "std::" + name;
        }
        nested = true;
    };
    if (expression) {
        // `std::make_optional<Index>(x)` names the function and its argument.
        const CXCursor referenced = clang_getCursorReferenced(cursor);
        if (clang_getCursorKind(cursor) == CXCursor_DeclRefExpr && clang_Cursor_isNull(referenced) == 0) {
            const CXCursor primary = clang_getSpecializedCursorTemplate(referenced);
            if (clang_Cursor_isNull(primary) == 0) {
                enter(primary);
            }
        }
    }
    const CXCursor initializer = clang_Cursor_getVarDeclInitializer(cursor);
    for (const CXCursor child : bridge::written_children_of(cursor)) {
        if (clang_Cursor_isNull(initializer) == 0 && clang_equalCursors(child, initializer) != 0) {
            break;
        }
        const CXCursorKind kind = clang_getCursorKind(child);
        // Outside an expression, whose operands stand here too, a name is read
        // only by `decltype`.
        const bool deduced = kind == CXCursor_DeclRefExpr && !expression;
        if (kind != CXCursor_TemplateRef && kind != CXCursor_TypeRef && !deduced) {
            continue;
        }
        const CXCursor named = clang_getCursorReferenced(child);
        if (holder.has_value()) {
            if (auto refinement = named_refinement(named, known, 0)) {
                return RefinedTemplateArgument{std::move(*refinement), *holder};
            }
        }
        if (is_alias(clang_getCursorKind(named))) {
            // An alias of such a specialization hides it, and an alias
            // template its class from the arguments that follow. No type tells
            // what the pattern of an alias template names, so a refinement
            // there is refused whatever holds it.
            CXCursor alias = named;
            const bool pattern = clang_getCursorKind(named) == CXCursor_TypeAliasTemplateDecl;
            if (pattern) {
                for (const CXCursor part : children_of(named)) {
                    if (clang_getCursorKind(part) == CXCursor_TypeAliasDecl) {
                        alias = part;
                    }
                }
                for (const CXCursor part : children_of(alias)) {
                    if (clang_getCursorKind(part) == CXCursor_TemplateRef) {
                        enter(clang_getCursorReferenced(part));
                    }
                }
            }
            if (auto hidden = refined_library_argument(alias, refused, known, nested || pattern, depth + 1)) {
                return hidden;
            }
        } else if (kind == CXCursor_TemplateRef) {
            enter(named);
        }
    }
    return std::nullopt;
}

// A vector local states its elements, and a span local, a parameter or a result
// that is a sequence, and a pair, a tuple or an array are refused by the rules
// of their own, which read the declared type. What a pointer or a reference
// local designates, and what an expression constructs, no such rule reads.
std::optional<RefinedTemplateArgument> refined_library_use(CXCursor cursor,
                                                           const std::vector<Selection::Refinement>& known) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (clang_isExpression(kind) != 0) {
        return refined_library_argument(cursor, LibraryTemplates::Every, known);
    }
    const CXTypeKind declared = clang_getCanonicalType(clang_getCursorType(cursor)).kind;
    const bool reference = declared == CXType_LValueReference || declared == CXType_RValueReference;
    const bool designates = declared == CXType_Pointer || (reference && kind == CXCursor_VarDecl);
    return refined_library_argument(cursor, designates ? LibraryTemplates::Every : LibraryTemplates::Sums, known);
}

} // namespace cppl::clangbridge::detail
