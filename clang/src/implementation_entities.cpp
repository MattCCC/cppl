#include "implementation_entities.hpp"

#include "call_objects.hpp"
#include "places.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <string>
#include <string_view>

// Which declarations are the implementation's own. That one stands in a system
// header does not say so: a build names the directories of its dependencies with
// `-isystem`, and a header calls itself one with `#pragma GCC system_header`. The
// names C++ keeps for the implementation do.
//
// - Namespace `std` ([namespace.std]). A program adds nothing to it but a
//   specialization of a template of the library's, for a type of the program's
//   own. So a specialization written out there is the library's only where each
//   declaration its arguments name is, and where each template parameter of a
//   partial one has a reserved name: a library has to reserve every name it
//   uses. An instantiation is judged by the definition it is instantiated from,
//   one the program names (`template class std::vector<Own>;`) as any other.
// - A name that begins with two underscores, or with an underscore and a capital
//   letter ([lex.name], [reserved.names]): of a namespace (`__gnu_cxx`), or of a
//   declaration outside every namespace.
//
// A function of the C library's ([extern.names]) has a name of its own, which no
// rule on the form of a name tells; nor does the name of any type of its. They are
// not known here, and what holds for a declaration of the program's holds for
// them.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

// Deeper than any scope a header the bridge reads nests.
constexpr unsigned kMaxScopes = 64;

bool reserved_name(std::string_view name) {
    return name.starts_with("__") || (name.size() > 1 && name[0] == '_' && name[1] >= 'A' && name[1] <= 'Z');
}

bool implementation_namespace(std::string_view name) {
    return name == "std" || reserved_name(name);
}

bool absent(CXCursor cursor) {
    return clang_Cursor_isNull(cursor) != 0 || clang_isInvalid(clang_getCursorKind(cursor)) != 0;
}

bool declares_class(CXCursor cursor) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    return kind == CXCursor_StructDecl || kind == CXCursor_ClassDecl || kind == CXCursor_UnionDecl ||
           kind == CXCursor_ClassTemplate || kind == CXCursor_ClassTemplatePartialSpecialization;
}

bool same_place(CXCursor lhs, CXCursor rhs) {
    return clang_equalLocations(clang_getCursorLocation(lhs), clang_getCursorLocation(rhs)) != 0;
}

// Whether everything the template arguments and the parameters in `identity` name
// stands in a namespace of the implementation's. Clang's identity of a declaration
// (its USR) names each class and enumeration after a `$` and each template and
// value after a `>` or a `#`, from its outermost scope in: `$@N@std@S@allocator`,
// `$@S@tm`. A class of the global scope is not the library's, whatever its name
// (`std::default_delete<FILE>`), but for the multibyte state of the C library, for
// which the library specializes its own templates, and in the signature of a
// function for any with a reserved name, as the library's hold (`__locale_struct`).
bool names_implementation_alone(std::string_view identity, bool function) {
    constexpr std::string_view kMarks = "$>#";
    constexpr std::string_view kNamespace = "@N@";
    for (std::size_t at = identity.find_first_of(kMarks); at != std::string_view::npos;
         at = identity.find_first_of(kMarks, at + 1)) {
        std::string_view named = identity.substr(at + 1);
        if (identity[at] != '$' && !named.starts_with('@')) {
            continue; // the number of arguments, a template parameter or a built-in type
        }
        const bool scoped = named.starts_with(kNamespace);
        // The name stands after the mark of its kind, between two `@`.
        const std::size_t kind = named.find('@', 1);
        named = kind == std::string_view::npos ? std::string_view() : named.substr(kind + 1);
        const std::string_view name = named.substr(0, named.find_first_of("@#$>"));
        if (scoped ? !implementation_namespace(name) : name != "__mbstate_t" && !(function && reserved_name(name))) {
            return false;
        }
    }
    return true;
}

// Whether `specialization`, which the text writes out, is one the library gives.
// Only in `std` may others give one, so only there do the names of its template
// parameters tell: an extension of the library's in a namespace of its own
// (`__gnu_pbds`) names them as it likes.
bool library_specialization(CXCursor specialization) {
    // A member function is written out for the arguments of its class.
    const CXCursor scope = clang_getCursorSemanticParent(specialization);
    const bool function = !declares_class(specialization);
    const bool member = function && declares_class(scope);
    const std::string identity = take(clang_getCursorUSR(member ? scope : specialization));
    if (!names_implementation_alone(identity, function && !member)) {
        return false;
    }
    return !identity.starts_with("c:@N@std@") || std::ranges::all_of(children_of(specialization), [](CXCursor child) {
        const CXCursorKind kind = clang_getCursorKind(child);
        return (kind != CXCursor_TemplateTypeParameter && kind != CXCursor_NonTypeTemplateParameter &&
                kind != CXCursor_TemplateTemplateParameter) ||
               reserved_name(take(clang_getCursorSpelling(child)));
    });
}

// What `declaration` is defined as, or itself where the unit does not define it.
CXCursor definition_of(CXCursor declaration) {
    const CXCursor definition = clang_getCursorDefinition(declaration);
    return absent(definition) ? declaration : definition;
}

// Whether an explicit instantiation names the class `cursor`. libclang places it
// where that is written, as it places a specialization the text writes out, but
// its member functions are made from the template's.
bool explicitly_instantiated(CXCursor cursor) {
    if (!declares_class(cursor) || absent(clang_getSpecializedCursorTemplate(cursor))) {
        return false;
    }
    bool made = false;
    clang_visitCXXMethods(
        clang_getCursorType(cursor),
        [](CXCursor method, CXClientData data) {
            if (absent(clang_getSpecializedCursorTemplate(method))) {
                return CXVisit_Continue;
            }
            *static_cast<bool*>(data) = true;
            return CXVisit_Break;
        },
        &made);
    return made;
}

} // namespace

bool library_entity(CXCursor declaration) {
    const CXCursor given = definition_of(declaration);
    CXCursor outermost = given;
    for (unsigned depth = 0; depth < kMaxScopes; ++depth) {
        const CXCursor scope = clang_getCursorSemanticParent(outermost);
        if (!declares_class(scope)) {
            break;
        }
        outermost = scope;
    }
    return declared_in_std(outermost) && implementation_entity(given);
}

bool implementation_entity(CXCursor declaration) {
    if (clang_Location_isInSystemHeader(clang_getCursorLocation(declaration)) == 0 &&
        !explicitly_instantiated(declaration)) {
        return false;
    }
    std::string outermost;
    bool in_namespace = false;
    CXCursor scope = declaration;
    for (unsigned depth = 0; depth < kMaxScopes; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(scope);
        if (absent(scope)) {
            return false;
        }
        if (kind == CXCursor_TranslationUnit) {
            return in_namespace ? implementation_namespace(outermost) : reserved_name(outermost);
        }
        if (kind == CXCursor_Namespace) {
            in_namespace = true;
            outermost = take(clang_getCursorSpelling(scope));
        } else if (kind != CXCursor_LinkageSpec) {
            const CXCursor pattern = clang_getSpecializedCursorTemplate(scope);
            // An instantiation reports the place of what it is made from, or of
            // the definition of that, and shows none of its arguments.
            if (!absent(pattern) &&
                (same_place(scope, pattern) || same_place(scope, clang_getCanonicalCursor(pattern)) ||
                 same_place(scope, clang_getCursorDefinition(pattern)) || explicitly_instantiated(scope))) {
                return implementation_entity(definition_of(pattern));
            }
            if (!absent(pattern) && !library_specialization(scope)) {
                return false;
            }
            in_namespace = false;
            outermost = take(clang_getCursorSpelling(scope));
        }
        // A friend a class defines is a member of the namespace around the class,
        // and belongs to whoever wrote the class.
        const CXCursor inside = clang_getCursorLexicalParent(scope);
        scope = declares_class(inside) ? inside : clang_getCursorSemanticParent(scope);
    }
    return false;
}

} // namespace cppl::clangbridge::detail
