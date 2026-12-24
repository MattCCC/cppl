#include "symbol_refusals.hpp"

#include "collect.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/clang/library_symbols.hpp"
#include "implementation_entities.hpp"
#include "places.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// A function the compiler knows by its symbol runs as the library's, whatever
// the program defines under that symbol, and the compiler calls some functions
// where the source calls none: `= {}` for a large class calls `bzero` on macOS
// and `memset` elsewhere, `new` calls `operator new`. No contract of such a
// function describes what a call of it does, and no contract at all describes a
// program whose own calls it takes over. So a unit with C++L neither defines a
// function or an object under such a symbol nor has a contract of one, wherever
// the function is defined (SPEC.md DECLCOVER-031).
//
// The symbol decides, not the name: a member, a function of internal linkage and
// a C++ function have symbols of their own, and an assembler label gives any
// function any symbol. What a system header defines is the library's own.
//
// A function of the standard library's that the program specializes, a member of
// a class of its included, is called by the library's other functions as the
// original would be.
namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::take;

namespace {

struct Symbol {
    // As the object file names it, or without the prefix the target gives every
    // name of C, where `target`, the target's triple, is empty.
    std::string text;
    SymbolOrigin origin = SymbolOrigin::Mangled;
    std::string target;
};

bool is_function(CXCursor declaration) {
    const CXCursorKind kind = clang_getCursorKind(declaration);
    return kind == CXCursor_FunctionDecl || kind == CXCursor_CXXMethod || kind == CXCursor_Constructor ||
           kind == CXCursor_Destructor || kind == CXCursor_ConversionFunction || kind == CXCursor_FunctionTemplate;
}

// Whether `declaration` is of a variable of static or thread storage duration,
// the instantiation of a variable template included, which libclang does not
// expose as a variable. libclang takes any cursor it is asked about for a
// declaration, and would read a base specifier as one.
bool is_global_variable(CXCursor declaration) {
    return clang_isDeclaration(clang_getCursorKind(declaration)) != 0 &&
           clang_Cursor_hasVarDeclGlobalStorage(declaration) == 1;
}

bool in_system_header(CXCursor declaration) {
    return clang_Location_isInSystemHeader(clang_getCursorLocation(declaration)) != 0;
}

std::string target_of(CXCursor declaration) {
    CXTargetInfo target = clang_getTranslationUnitTargetInfo(clang_Cursor_getTranslationUnit(declaration));
    if (target == nullptr) {
        return {};
    }
    std::string triple = take(clang_TargetInfo_getTriple(target));
    clang_TargetInfo_dispose(target);
    return triple;
}

std::optional<std::string> label_of(CXCursor declaration) {
    std::optional<std::string> label;
    clang_visitChildren(
        declaration,
        [](CXCursor child, CXCursor, CXClientData data) {
            if (clang_getCursorKind(child) != CXCursor_AsmLabelAttr) {
                return CXChildVisit_Continue;
            }
            *static_cast<std::optional<std::string>*>(data) = take(clang_getCursorSpelling(child));
            return CXChildVisit_Break;
        },
        &label);
    return label;
}

// Whether a function has C language linkage, which Clang's USR shows by naming
// no parameter type.
bool has_c_linkage(CXCursor function) {
    const std::string usr = take(clang_getCursorUSR(function));
    return !usr.empty() && usr.find('#') == std::string::npos;
}

// A declaration as Clang writes it, without its body. It shows the attributes
// that libclang does not expose, also one a macro of another file wrote.
std::string printed(CXCursor declaration) {
    CXPrintingPolicy policy = clang_getCursorPrintingPolicy(declaration);
    clang_PrintingPolicy_setProperty(policy, CXPrintingPolicy_TerseOutput, 1);
    std::string text = take(clang_getCursorPrettyPrinted(declaration, policy));
    clang_PrintingPolicy_dispose(policy);
    return text;
}

// Whether `text` has `word`, which no letter, digit or underscore adjoins.
bool has_word(std::string_view text, std::string_view word) {
    constexpr std::string_view kPart = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz";
    for (std::size_t at = text.find(word); at != std::string_view::npos; at = text.find(word, at + 1)) {
        const std::size_t end = at + word.size();
        if ((at == 0 || !kPart.contains(text[at - 1])) && (end == text.size() || !kPart.contains(text[end]))) {
            return true;
        }
    }
    return false;
}

// Whether the object file names `declaration`, of internal linkage, by its plain
// name beside the mangled one. Clang names a `static` entity so that a language
// linkage block first declares and the attribute `used` marks, for assembly to
// refer to, and the compiler's own calls of that name then reach it.
bool named_plainly(CXCursor declaration) {
    if (clang_getCursorLinkage(declaration) != CXLinkage_Internal) {
        return false;
    }
    CXCursor scope = clang_getCursorSemanticParent(clang_getCanonicalCursor(declaration));
    while (clang_getCursorKind(scope) == CXCursor_Namespace) {
        scope = clang_getCursorSemanticParent(scope);
    }
    return clang_getCursorKind(scope) == CXCursor_LinkageSpec && has_word(printed(declaration), "used");
}

// Whether `declaration` is a template or stands in one, a generic lambda
// included, so that it has no symbol of its own. Clang shows the partial
// specialization of a variable template as a variable, and marks its USR.
bool is_pattern(CXCursor declaration) {
    for (CXCursor scope = declaration; clang_isDeclaration(clang_getCursorKind(scope)) != 0;
         scope = clang_getCursorSemanticParent(scope)) {
        const CXCursorKind kind = clang_getCursorKind(scope);
        if (kind == CXCursor_FunctionTemplate || kind == CXCursor_ClassTemplate ||
            kind == CXCursor_ClassTemplatePartialSpecialization) {
            return true;
        }
    }
    return is_global_variable(declaration) && take(clang_getCursorUSR(declaration)).find("@VP>") != std::string::npos;
}

// Whether `symbol` is what C++ mangles a declaration named `name` to, which
// writes the name into it: `_ZN1n5countE`, `?count@n@@3HA`. The variable of a
// structured binding has no name, and Clang spells it by its parts: `[a, b]`.
bool mangles(const std::string& symbol, const std::string& name) {
    return name.empty() || name.starts_with('[') ||
           symbol.find(std::to_string(name.size()) + name) != std::string::npos || symbol.starts_with("?" + name + "@");
}

// The symbol of a function or variable, or nothing where C++ mangles it and it
// is none the compiler's tables have.
std::optional<Symbol> symbol_of(CXCursor declaration) {
    if (std::optional<std::string> label = label_of(declaration)) {
        return Symbol{std::move(*label), SymbolOrigin::Labelled, target_of(declaration)};
    }
    if (is_pattern(declaration)) {
        return std::nullopt;
    }
    std::string name = take(clang_getCursorSpelling(declaration));
    if (named_plainly(declaration)) {
        return Symbol{std::move(name), SymbolOrigin::Named, {}};
    }
    SymbolOrigin origin = SymbolOrigin::Mangled;
    if (is_function(declaration)) {
        if (has_c_linkage(declaration)) {
            origin = SymbolOrigin::Named;
        } else if (!name.starts_with("operator new") && !name.starts_with("operator delete") && name != "terminate") {
            // Of the functions C++ mangles, the compiler calls the allocation
            // functions of the global scope and `std::terminate` alone.
            return std::nullopt;
        }
    }
    std::string text = take(clang_Cursor_getMangling(declaration));
    // A variable of the global scope has its name for its symbol, unless a
    // pragma gave it another.
    if (is_global_variable(declaration) && !mangles(text, name)) {
        origin = SymbolOrigin::Named;
    }
    return Symbol{std::move(text), origin, target_of(declaration)};
}

constexpr const char* kAnotherName = "give it another name or C++ linkage";
constexpr const char* kAnotherUnit = "define it in a translation unit without C++L";

// Whether the program writes out a specialization of a function template of the
// standard library's, or of one member of a class template of its, which C++
// lets it do for no member and only before C++20 for a function
// ([namespace.std]). No model then says what the library's other functions do,
// which call it. `std::swap` of a class or an enumeration is looked for where a
// model exchanges two values (`overloads`).
bool replaces_library_function(CXCursor declaration) {
    const CXCursor pattern = clang_getSpecializedCursorTemplate(declaration);
    const CXCursorKind scope = clang_getCursorKind(clang_getCursorSemanticParent(declaration));
    const bool member = scope == CXCursor_StructDecl || scope == CXCursor_ClassDecl;
    if (clang_Cursor_isNull(pattern) != 0 || (!member && !is_function(declaration)) || !library_entity(pattern) ||
        library_entity(declaration)) {
        return false;
    }
    const CXTypeKind given = clang_getCanonicalType(clang_Cursor_getTemplateArgumentType(declaration, 0)).kind;
    return take(clang_getCursorSpelling(declaration)) != "swap" || (given != CXType_Record && given != CXType_Enum);
}

// What a declaration's symbol is taken for, or nothing where the symbol is the
// program's to give.
std::optional<TakenDefinition> taken(CXCursor declaration) {
    const std::optional<Symbol> symbol = symbol_of(declaration);
    if (!symbol.has_value()) {
        return std::nullopt;
    }
    const bool function = is_function(declaration);
    const OwnedSymbol owned = symbol_owner(symbol->text, symbol->target, symbol->origin);
    // From a symbol the compiler only knows it infers what a function does, and
    // nothing of a variable.
    if (owned.owner != SymbolOwner::Program && (function || owned.owner != SymbolOwner::Library)) {
        const char* remedy = kAnotherName;
        if (symbol->origin == SymbolOrigin::Labelled) {
            remedy = "give it another assembler label";
        } else if (!function) {
            remedy = "give it another name, or declare it 'static' or in a namespace";
        } else if (symbol->origin == SymbolOrigin::Mangled) {
            remedy = kAnotherUnit;
        }
        return TakenDefinition{declaration, describe(owned), remedy};
    }
    // Clang looks for its library builtins by the name, whatever the label.
    if (const std::string name = take(clang_getCursorSpelling(declaration));
        function && has_c_linkage(declaration) && library_builtin(name)) {
        return TakenDefinition{declaration,
                               "the compiler takes a function declared as '" + name +
                                   "' with C linkage for the library's, whatever its symbol",
                               kAnotherName};
    }
    return std::nullopt;
}

// Whether an attribute of a declaration that defines nothing makes it another
// name of a definition, or a function a resolver selects.
bool aliased(CXCursor declaration) {
    const std::string text = printed(declaration);
    return text.find("alias(\"") != std::string::npos || text.find("ifunc(\"") != std::string::npos;
}

// Whether `found` has a declaration of what `declaration` declares.
bool known(const std::vector<TakenDefinition>& found, CXCursor declaration) {
    return std::ranges::any_of(found, [canonical = clang_getCanonicalCursor(declaration)](const TakenDefinition& one) {
        return clang_equalCursors(clang_getCanonicalCursor(one.declaration), canonical) != 0;
    });
}

struct Walk {
    const Selection* selection = nullptr;
    std::vector<TakenDefinition> found;
};

// Whether `declaration` gives the unit a definition: it is one, it names one, or
// it is of internal linkage, for no other unit then defines what it declares.
bool gives_definition(CXCursor declaration) {
    return clang_isCursorDefinition(declaration) != 0 || clang_getCursorLinkage(declaration) == CXLinkage_Internal ||
           aliased(declaration);
}

// Each function and variable the program defines, wherever it stands: in a
// namespace, a class, a friend declaration, the body of a function or an
// initializer. A definition has the label of any declaration before it, and
// Clang ignores one that follows it; the attribute `used` shows on the
// declaration alone that has it.
CXChildVisitResult program_definition(CXCursor cursor, CXCursor parent, CXClientData data) {
    auto& walk = *static_cast<Walk*>(data);
    const bool declares = is_function(cursor) || is_global_variable(cursor);
    if ((declares || clang_getCursorKind(parent) == CXCursor_TranslationUnit) && in_system_header(cursor)) {
        return CXChildVisit_Continue;
    }
    if (declares && generated_name(cursor, *walk.selection)) {
        return CXChildVisit_Continue;
    }
    if (clang_isDeclaration(clang_getCursorKind(cursor)) != 0 && replaces_library_function(cursor)) {
        if (!known(walk.found, cursor)) {
            walk.found.push_back({cursor,
                                  "it specializes what the standard library gives, whose other functions call it, and "
                                  "nothing proves that it does what the library's does ([namespace.std])",
                                  "write a function of the program's own instead"});
        }
        return CXChildVisit_Recurse;
    }
    if (!declares) {
        return CXChildVisit_Recurse;
    }
    std::optional<TakenDefinition> one = taken(cursor);
    if (one.has_value() && gives_definition(cursor) && !known(walk.found, cursor)) {
        walk.found.push_back(std::move(*one));
    }
    return CXChildVisit_Recurse;
}

} // namespace

std::optional<std::vector<TakenDefinition>> taken_definitions(CXIndex index, CXTranslationUnit unit,
                                                              const Selection& selection) {
    Walk walk{&selection, {}};
    if (!visit_declarations(index, unit, program_definition, &walk)) {
        return std::nullopt;
    }
    return std::move(walk.found);
}

std::vector<Diagnostic> symbol_refusals(CXIndex index, CXTranslationUnit unit, const Collector& collector) {
    std::vector<Diagnostic> refusals;
    const auto refuse = [&](const std::string& what, const TakenDefinition& found, const std::string& remedy) {
        refusals.push_back({Severity::Error, Category::UnsupportedSemantics,
                            what + " '" + bridge::qualified_name_of(found.declaration) +
                                "' has a symbol that is not the program's to give: " + found.clause + "; " + remedy +
                                " (SPEC.md DECLCOVER-031)",
                            presumed_location(clang_getCursorLocation(found.declaration))});
    };
    std::vector<TakenDefinition> verified;
    for (const CXCursor function : verified_declarations(collector)) {
        std::optional<TakenDefinition> one = taken(function);
        if (one.has_value() && !known(verified, function)) {
            refuse("verified function", *one, one->remedy);
            verified.push_back(std::move(*one));
        }
    }
    const std::optional<std::vector<TakenDefinition>> defined = taken_definitions(index, unit, *collector.selection);
    if (!defined.has_value()) {
        refusals.push_back({Severity::Error,
                            Category::UnsupportedSemantics,
                            "Clang could not enumerate the definitions of the unit (SPEC.md DECLCOVER-031)",
                            {}});
        return refusals;
    }
    for (const TakenDefinition& found : *defined) {
        if (known(verified, found.declaration)) {
            continue;
        }
        refuse(is_function(found.declaration) ? "function" : "variable", found,
               found.remedy == kAnotherName ? found.remedy + ", or " + kAnotherUnit : found.remedy);
    }
    return refusals;
}

} // namespace cppl::clangbridge::detail
