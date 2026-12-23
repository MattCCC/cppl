#include "asserting_attributes.hpp"

#include "call_objects.hpp"
#include "collect.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "places.hpp"
#include "refinements.hpp"

#include <algorithm>
#include <array>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// Attributes Clang compiles a function by, and its calls, as if a fact held of
// it: `noreturn`, that it never returns; `const` and `pure`, what it reads and
// writes; `nonnull` and the rest, what its pointers are. No obligation states
// the fact, and the program is undefined, or compiled to compute another
// value, where it does not hold (SPEC.md DECLCOVER-021). An attribute that
// asserts nothing, such as `nodiscard` or `noinline`, is preserved.
namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::take;

namespace {

constexpr std::array<std::string_view, 8> kAsserting{"noreturn", "_Noreturn",      "nonnull",     "returns_nonnull",
                                                     "malloc",   "assume_aligned", "alloc_align", "alloc_size"};

// The name an attribute is written by, without its scope, its arguments and
// the underscores it may be wrapped in. libclang names the kind of `const` and
// `pure` alone.
std::string attribute_name(CXCursor attribute) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(attribute);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(attribute), &tokens, &count);
    std::string name;
    for (unsigned at = 0; at < count; ++at) {
        std::string token = take(clang_getTokenSpelling(unit, tokens[at]));
        if (token == "(" || token == "," || token == "]") {
            break;
        }
        if (token != "::") {
            name = std::move(token);
        }
    }
    clang_disposeTokens(unit, tokens, count);
    if (name.size() > 4 && name.starts_with("__") && name.ends_with("__")) {
        name = name.substr(2, name.size() - 4);
    }
    return name;
}

Diagnostic refused_assertion(const std::string& name, const std::string& function, CXCursor at) {
    return {Severity::Error, Category::UnsupportedSemantics,
            "attribute '" + name + "' on " + function +
                " asserts a fact the compiler assumes and nothing proves; remove the attribute (SPEC.md DECLCOVER-021)",
            presumed_location(clang_getCursorLocation(at))};
}

// The first asserting attribute `declaration` or a parameter of it has.
std::optional<std::string> asserting_attribute(CXCursor declaration) {
    // The GNU spelling of `noreturn` is part of the function's type, which
    // prints it last.
    if (take(clang_getTypeSpelling(clang_getCanonicalType(clang_getCursorType(declaration))))
            .ends_with("__attribute__((noreturn))")) {
        return "noreturn";
    }
    std::optional<std::string> found;
    clang_visitChildren(
        declaration,
        [](CXCursor child, CXCursor, CXClientData data) {
            auto& result = *static_cast<std::optional<std::string>*>(data);
            const CXCursorKind kind = clang_getCursorKind(child);
            if (kind == CXCursor_ParmDecl) {
                return CXChildVisit_Recurse;
            }
            if (kind == CXCursor_ConstAttr) {
                result = "const";
            } else if (kind == CXCursor_PureAttr) {
                result = "pure";
            } else if (kind == CXCursor_UnexposedAttr) {
                std::string name = attribute_name(child);
                if (std::ranges::find(kAsserting, name) != kAsserting.end()) {
                    result = std::move(name);
                }
            }
            return result.has_value() ? CXChildVisit_Break : CXChildVisit_Continue;
        },
        &found);
    return found;
}

// The attributes inside a verified body that no statement of it shows: an
// asserting one on the call operator of a closure the body calls, which is no
// declaration of the unit's own, and `cleanup` on a variable, which calls a
// function where the variable's scope ends.
std::vector<Diagnostic> body_refusals(CXCursor function) {
    std::vector<Diagnostic> refusals;
    clang_visitChildren(
        function,
        [](CXCursor cursor, CXCursor, CXClientData data) {
            auto& found = *static_cast<std::vector<Diagnostic>*>(data);
            const CXCursorKind kind = clang_getCursorKind(cursor);
            if (kind == CXCursor_CallExpr) {
                const CXCursor callee = clang_getCursorReferenced(cursor);
                const bool closure = clang_getCursorKind(callee) == CXCursor_CXXMethod &&
                                     closure_record(clang_getCursorSemanticParent(callee));
                if (const std::optional<std::string> name = closure ? asserting_attribute(callee) : std::nullopt) {
                    found.push_back(refused_assertion(*name, "the closure called here", cursor));
                }
            }
            if (kind == CXCursor_UnexposedAttr && attribute_name(cursor) == "cleanup") {
                found.push_back({Severity::Error, Category::UnsupportedSemantics,
                                 "attribute 'cleanup' calls a function where the variable's scope ends, which is not "
                                 "modeled; call the function explicitly (SPEC.md DECLCOVER-021)",
                                 presumed_location(clang_getCursorLocation(cursor))});
            }
            return CXChildVisit_Recurse;
        },
        &refusals);
    return refusals;
}

// Whether `declaration` stands in a file other than the unit's own text, which
// the offsets of a selection are in: a header may declare another function at
// an offset the unit's text has a verified one at.
bool in_another_file(CXCursor declaration) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(declaration);
    CXFile own = clang_getFile(unit, take(clang_getTranslationUnitSpelling(unit)).c_str());
    CXFile file = nullptr;
    clang_getFileLocation(clang_getCursorLocation(declaration), &file, nullptr, nullptr, nullptr);
    return file != nullptr && own != nullptr && clang_File_isEqual(file, own) == 0;
}

} // namespace

std::vector<Diagnostic> asserting_attribute_refusals(const Collector& collector) {
    // A specialization is verified through the template marked `verified`, and
    // every redeclaration through the function they declare.
    const auto marked = [&](CXCursor function) {
        const Selection& selection = *collector.selection;
        const std::optional<CXCursor> primary = specialized_template(function);
        const CXCursor stated = primary.has_value() ? stated_declaration(*primary, selection) : function;
        return std::ranges::contains(selection.verified_offsets, physical_offset(stated)) && !in_another_file(stated);
    };
    std::vector<CXCursor> declarations = collector.functions;
    declarations.insert(declarations.end(), collector.selected.begin(), collector.selected.end());
    std::vector<CXCursor> verified;
    for (const CXCursor declaration : declarations) {
        if (marked(declaration)) {
            verified.push_back(clang_getCanonicalCursor(declaration));
        }
    }
    std::vector<Diagnostic> refusals;
    for (const CXCursor declaration : declarations) {
        const CXCursor canonical = clang_getCanonicalCursor(declaration);
        if (std::ranges::none_of(verified, [&](CXCursor known) { return clang_equalCursors(known, canonical) != 0; })) {
            continue;
        }
        const std::optional<std::string> name = asserting_attribute(declaration);
        if (!name.has_value()) {
            continue;
        }
        Diagnostic refusal =
            refused_assertion(*name, "verified function '" + bridge::qualified_name_of(declaration) + "'", declaration);
        if (std::ranges::none_of(refusals,
                                 [&](const Diagnostic& known) { return known.location == refusal.location; })) {
            refusals.push_back(std::move(refusal));
        }
    }
    for (const CXCursor function : collector.selected) {
        if (marked(function)) {
            for (Diagnostic& refusal : body_refusals(function)) {
                refusals.push_back(std::move(refusal));
            }
        }
    }
    return refusals;
}

} // namespace cppl::clangbridge::detail
