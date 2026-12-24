#include "cppl/clang/library_symbols.hpp"
#include "cppl/clang/resource_program.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <string_view>

// Names a program may not give its own declarations (SPEC.md MEM-052,
// MEM-058).
//
// [extern.names]/3-4 reserve each name the C standard library declares with
// external linkage, at namespace scope in the global namespace and as a
// function signature of either language linkage, and [extern.names]/1 each
// object name it declares. A program declaring one there is undefined
// ([reserved.names.general]), whatever its linkage; a compiler may give such
// a declaration the library function's meaning, as Clang does, in C++, to one
// with C language linkage (which `resource_reserved` refuses by its linkage).
// libclang reports no builtin (its C API has no counterpart of
// `FunctionDecl::getBuiltinID`), so the lowering refuses by name, whatever
// the signature and linkage: a function, or an unscoped enumerator, at
// global namespace scope, through linkage specifications, inline and unnamed
// namespaces, whose name is in the table of library_symbols.hpp. A member, a
// function of a named namespace of the program's and a local are not reserved
// by it.
//
// [lex.name]/3 reserves every identifier that contains a double underscore or
// begins with an underscore and an uppercase letter, for any use, and every
// one that begins with an underscore in the global namespace; a program using
// one otherwise is ill-formed, no diagnostic required (C++17: undefined,
// [reserved.names]/2).
namespace cppl::clangbridge::detail {

using bridge::take;

namespace {

bool identifier(std::string_view name) {
    return !name.empty() && std::ranges::all_of(name, [](char c) {
        return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_';
    });
}

// Whether `declaration` is declared at namespace scope in the global
// namespace, or in a scope whose names unqualified lookup finds as the
// global namespace's: a linkage specification, an export declaration, an
// inline or an unnamed namespace, an unscoped enumeration ([namespace.def],
// [namespace.unnamed], [dcl.enum]).
bool global_namespace_scope(CXCursor declaration) {
    for (CXCursor parent = clang_getCursorSemanticParent(declaration); clang_Cursor_isNull(parent) == 0;
         parent = clang_getCursorSemanticParent(parent)) {
        switch (clang_getCursorKind(parent)) {
            case CXCursor_TranslationUnit:
                return true;
            case CXCursor_LinkageSpec:
            case CXCursor_UnexposedDecl:
                break;
            case CXCursor_Namespace:
                if (clang_Cursor_isInlineNamespace(parent) == 0 && clang_Cursor_isAnonymous(parent) == 0) {
                    return false;
                }
                break;
            case CXCursor_EnumDecl:
                if (clang_EnumDecl_isScoped(parent) != 0) {
                    return false;
                }
                break;
            default:
                return false;
        }
    }
    return false;
}

// What one declaration of a function says of its returning.
struct Returning {
    // It is declared `noreturn`: by the attribute `[[noreturn]]` or
    // `_Noreturn`, which libclang exposes by its tokens alone, or by the GNU
    // attribute, which Clang makes part of its type.
    bool never = false;
    // It has an attribute whose tokens could not be read: one a macro defined
    // in another file expands to, since libclang reads no tokens across
    // files. What such an attribute declares is not known, `noreturn` among
    // what it may.
    bool unread = false;
};

Returning returning(CXCursor function) {
    Returning found;
    const CXType type = clang_getCanonicalType(clang_getCursorType(function));
    if (take(clang_getTypeSpelling(type)).find("noreturn") != std::string::npos) {
        found.never = true;
        return found;
    }
    clang_visitChildren(
        function,
        [](CXCursor child, CXCursor, CXClientData data) {
            if (clang_isAttribute(clang_getCursorKind(child)) == 0) {
                return CXChildVisit_Continue;
            }
            auto* said = static_cast<Returning*>(data);
            CXTranslationUnit unit = clang_Cursor_getTranslationUnit(child);
            CXToken* tokens = nullptr;
            unsigned count = 0;
            clang_tokenize(unit, clang_getCursorExtent(child), &tokens, &count);
            if (count == 0) {
                said->unread = true;
            }
            for (unsigned index = 0; index < count; ++index) {
                const std::string spelling = take(clang_getTokenSpelling(unit, tokens[index]));
                if (spelling == "noreturn" || spelling == "_Noreturn" || spelling == "__noreturn__") {
                    said->never = true;
                }
            }
            if (tokens != nullptr) {
                clang_disposeTokens(unit, tokens, count);
            }
            return CXChildVisit_Continue;
        },
        &found);
    return found;
}

// Why `function` may not be defined or, where `called`, called as the
// resource program follows functions: this declaration of it or its first
// declares it `noreturn`, or has an attribute the lowering could not read,
// which may; or it is `main`, which a program may not use. None where it may.
std::optional<std::string> unusable_as(CXCursor function, bool called) {
    const Returning own = returning(function);
    const Returning first = returning(clang_getCanonicalCursor(function));
    if (own.never || first.never) {
        return std::string("it is declared 'noreturn', and returning from it is undefined ([dcl.attr.noreturn]), "
                           "while the resource program follows every function and call as returning");
    }
    if (own.unread || first.unread) {
        return std::string("it has an attribute a macro defined in another file expands to, which the lowering "
                           "could not read and which may declare it 'noreturn'; returning from a function declared "
                           "so is undefined ([dcl.attr.noreturn]), while the resource program follows every function "
                           "and call as returning");
    }
    if (called && clang_getCursorKind(function) == CXCursor_FunctionDecl &&
        take(clang_getCursorSpelling(function)) == "main" && global_namespace_scope(function)) {
        return std::string("the function 'main' shall not be used within a program ([basic.start.main])");
    }
    return std::nullopt;
}

} // namespace

std::optional<ResourceRefusal> resource_definition_refusal(CXCursor definition) {
    if (const std::optional<std::string> reserved = resource_reserved(definition)) {
        return resource_refusal(definition, "MEM-052",
                                "a function reserved to the implementation is not modeled by the resource program: " +
                                    *reserved);
    }
    if (const std::optional<std::string> unusable = unusable_as(definition, false)) {
        return resource_refusal(definition, "MEM-052",
                                "this function is not modeled by the resource program: " + *unusable);
    }
    return std::nullopt;
}

std::optional<std::string> resource_callee_refusal(std::string_view what, CXCursor named, CXCursor definition) {
    if (const std::optional<std::string> reserved = resource_reserved(definition)) {
        return "a call of " + std::string(what) + ", a function reserved to the implementation (" + *reserved +
               "), is not modeled by the resource program";
    }
    // A declaration after the definition may add the GNU attribute, which
    // the calls it precedes are compiled by ([dcl.attr.noreturn]/2 speaks of
    // the declarations before the call): `named` is the one the call found.
    std::optional<std::string> unusable = unusable_as(definition, true);
    if (!unusable.has_value() && clang_Cursor_isNull(named) == 0) {
        unusable = unusable_as(named, true);
    }
    if (unusable.has_value()) {
        return "a call of " + std::string(what) + " is not modeled by the resource program: " + *unusable;
    }
    return std::nullopt;
}

std::optional<std::string> resource_reserved_name(CXCursor declaration) {
    std::string name = take(clang_getCursorSpelling(declaration));
    if (clang_getCursorKind(declaration) == CXCursor_Destructor && name.starts_with('~')) {
        name.erase(0, 1);
    }
    if (!identifier(name)) {
        return std::nullopt;
    }
    if (name.find("__") != std::string::npos ||
        (name.size() > 1 && name[0] == '_' && name[1] >= 'A' && name[1] <= 'Z')) {
        return "its name '" + name +
               "' contains a double underscore or begins with an underscore and an uppercase letter, which C++ "
               "reserves to the implementation for any use ([lex.name])";
    }
    if (!global_namespace_scope(declaration)) {
        return std::nullopt;
    }
    if (name.starts_with('_')) {
        return "its name '" + name +
               "' begins with an underscore, which C++ reserves to the implementation in the global namespace "
               "([lex.name])";
    }
    if (c_library_name(name)) {
        return "its name '" + name +
               "' is one the C standard library declares, which C++ reserves to the implementation at global "
               "namespace scope whatever the signature ([extern.names])";
    }
    return std::nullopt;
}

} // namespace cppl::clangbridge::detail
