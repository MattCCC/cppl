#include "written_types.hpp"

#include "library_functions.hpp"
#include "places.hpp"
#include "sequences.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <iterator>
#include <optional>
#include <string>

// What a type designates or holds as it is written: the alias a refinement is
// named by stands there and is gone from the canonical type (SPEC.md 17, 18).
// libclang does not lead from every spelling to what it names, and each reader
// says so where it does not, since a refinement could be missed there.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;
using bridge::written_children_of;

namespace {

// The name `written` gives the template it is spelled as a specialization of,
// without its scope. Empty where it is spelled as none.
std::string template_name(CXType written) {
    std::string spelling = take(clang_getTypeSpelling(written));
    const auto open = spelling.find('<');
    spelling.resize(open == std::string::npos ? 0 : open);
    const auto last = spelling.find_last_of(" :");
    return last == std::string::npos ? spelling : spelling.substr(last + 1);
}

} // namespace

// REFINE-015. For an alias template whose carrier is a record or enum,
// clang_getTypeDeclaration may return the carrier's declaration, even
// though the written type still has the alias's template arguments.
// Recover the actual TemplateRef from the type's owner. Spelling only
// filters out references to other templates (including nested arguments).
// Identity, the argument list and the alias chain are checked as usual.
std::optional<CXCursor> written_family(CXCursor owner, CXType written, CXCursor declaration,
                                       std::optional<CXCursor> occurrence) {
    if (written.kind != CXType_Unexposed || clang_Type_getNumTemplateArguments(written) < 0 ||
        !clang_isDeclaration(clang_getCursorKind(declaration)) ||
        clang_getCursorKind(declaration) == CXCursor_TypeAliasTemplateDecl)
        return declaration;
    const std::string head = template_name(written);
    if (head.empty())
        return declaration;
    std::optional<CXCursor> selected;
    if (!clang_Cursor_isNull(owner)) {
        for (const auto child : written_children_of(owner)) {
            if (clang_getCursorKind(child) != CXCursor_TemplateRef || take(clang_getCursorSpelling(child)) != head)
                continue;
            const auto target = clang_getCursorReferenced(child);
            // Distinct namespaces may use the same short name for two
            // families in one map. Only this argument's alias can match.
            if (occurrence && clang_getCursorKind(target) == CXCursor_TypeAliasTemplateDecl &&
                !clang_equalLocations(clang_getCursorLocation(child), clang_getCursorLocation(*occurrence)))
                continue;
            if (clang_Cursor_isNull(target) || (selected && !clang_equalCursors(*selected, target)))
                return std::nullopt;
            selected = target;
        }
    }
    if (selected && clang_getCursorKind(*selected) == CXCursor_TypeAliasTemplateDecl)
        return selected;
    // A real class specialization names its own template. Never silently
    // use a different underlying record if the alias reference is missing.
    if (head != take(clang_getCursorSpelling(declaration)) ||
        clang_Type_getNumTemplateArguments(clang_getCanonicalType(written)) < 0)
        return std::nullopt;
    return declaration;
}

// Whether `written` has the name of its canonical type, as a substituted
// template parameter does, and so names no refinement. A using-declaration may
// name a refinement that is called what its base type is called, so the names
// are compared in full.
bool spelled_canonically(CXType written) {
    const CXType canonical = clang_getCanonicalType(written);
    if (take(clang_getTypeSpelling(written)) != take(clang_getTypeSpelling(canonical)))
        return false;
    const CXCursor declaration = clang_getTypeDeclaration(canonical);
    if (clang_getCursorKind(declaration) == CXCursor_NoDeclFound)
        return true;
    CXPrintingPolicy policy = clang_getCursorPrintingPolicy(declaration);
    const bool same = take(clang_getFullyQualifiedName(written, policy, 1)) ==
                      take(clang_getFullyQualifiedName(canonical, policy, 1));
    clang_PrintingPolicy_dispose(policy);
    return same;
}

// Stop at the array, before resolving aliases of its element. Those aliases
// carry the predicates a write or an argument crossing owes (REFINE-055).
CXType written_array_element(CXType written) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        if (written.kind == CXType_ConstantArray)
            return clang_getArrayElementType(written);
        if (written.kind == CXType_Elaborated) {
            written = clang_Type_getNamedType(written);
            continue;
        }
        const auto underlying = clang_getTypedefDeclUnderlyingType(clang_getTypeDeclaration(written));
        if (underlying.kind == CXType_Invalid)
            return clang_getArrayElementType(spelled_canonically(written) ? clang_getCanonicalType(written) : written);
        written = underlying;
    }
    return CXType{CXType_Invalid, {nullptr, nullptr}};
}

namespace {

// The argument the pattern of `alias_template` points to, `T*` or `const T*`,
// in its specialization `written`. That pattern names no type but the
// parameter, so only the argument may name a refinement.
CXType pointed_argument(CXType written, CXCursor alias_template, CXCursor alias) {
    const auto named = children_of(alias);
    const auto parts = children_of(alias_template);
    const auto parameter = std::ranges::find_if(parts, [&](CXCursor part) {
        return named.size() == 1 && clang_equalCursors(part, clang_getCursorReferenced(named.front())) != 0;
    });
    return parameter == parts.end() ? CXType{CXType_Invalid, {nullptr, nullptr}}
                                    : clang_Type_getTemplateArgumentAsType(
                                          written, static_cast<unsigned>(std::distance(parts.begin(), parameter)));
}

} // namespace

// What the pointer type `written` designates, as it is written where aliases
// and alias templates lead: that spelling carries the predicates a write
// through the pointer owes (SPEC.md 17.3). A type that is not a pointer, or
// one spelled so that a refinement could be missed, gives an invalid type.
CXType written_pointee(CXType written) {
    constexpr CXType kUnfollowed{CXType_Invalid, {nullptr, nullptr}};
    const CXType canonical = clang_getCanonicalType(written);
    if (canonical.kind != CXType_Pointer)
        return kUnfollowed;
    const CXType designated = clang_getPointeeType(canonical);
    CXType argument = kUnfollowed;
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        if (const CXType pointee = clang_getPointeeType(written); pointee.kind != CXType_Invalid) {
            if (clang_equalTypes(clang_getCanonicalType(pointee), designated) != 0)
                return pointee;
            // A pattern that depends on its parameter. What it adds to the
            // argument is `const` at most.
            const bool substituted = argument.kind != CXType_Invalid &&
                                     clang_isVolatileQualifiedType(designated) == 0 &&
                                     clang_equalTypes(clang_getUnqualifiedType(clang_getCanonicalType(argument)),
                                                      clang_getUnqualifiedType(designated)) != 0;
            return substituted ? argument : kUnfollowed;
        }
        CXCursor declaration = clang_getTypeDeclaration(written);
        argument = kUnfollowed;
        if (clang_getCursorKind(declaration) == CXCursor_TypeAliasTemplateDecl) {
            const auto parts = children_of(declaration);
            const auto alias = std::ranges::find(parts, CXCursor_TypeAliasDecl, clang_getCursorKind);
            if (alias == parts.end())
                return kUnfollowed;
            argument = pointed_argument(written, declaration, *alias);
            declaration = *alias;
        }
        const CXType underlying = clang_getTypedefDeclUnderlyingType(declaration);
        if (underlying.kind == CXType_Invalid)
            return spelled_canonically(written) ? designated : kUnfollowed;
        written = underlying;
    }
    return kUnfollowed;
}

// The first argument of the class template `written` is, or refers to, a
// specialization of: the element type of a sequence or an array.
CXType first_argument(CXType written) {
    return clang_Type_getTemplateArgumentAsType(clang_getNonReferenceType(clang_getCanonicalType(written)), 0);
}

namespace {

// What the specialization `written` of `alias_template` gives for `named`,
// `const` aside, where that is a parameter of the template, or its pack, whose
// first argument this is. Nothing otherwise.
std::optional<CXType> given_for(CXCursor alias_template, CXType named, CXType written) {
    const auto canonical = [](CXType type) {
        return take(clang_getTypeSpelling(clang_getUnqualifiedType(clang_getCanonicalType(type))));
    };
    const std::string spelling = canonical(named);
    unsigned at = 0;
    for (const CXCursor parameter : children_of(alias_template)) {
        const CXCursorKind kind = clang_getCursorKind(parameter);
        if (kind == CXCursor_TemplateTypeParameter) {
            const std::string own = canonical(clang_getCursorType(parameter));
            if (spelling == own || spelling == own + "...")
                return clang_Type_getTemplateArgumentAsType(written, at);
        } else if (kind != CXCursor_NonTypeTemplateParameter && kind != CXCursor_TemplateTemplateParameter) {
            continue;
        }
        ++at;
    }
    return std::nullopt;
}

// Whether `spelled` is the canonical type `element`, to which an alias template
// may add `const`.
bool spells(CXType spelled, CXType element) {
    if (spelled.kind == CXType_Invalid)
        return false;
    const CXType canonical = clang_getCanonicalType(spelled);
    return clang_isVolatileQualifiedType(canonical) == clang_isVolatileQualifiedType(element) &&
           clang_equalTypes(clang_getUnqualifiedType(canonical), clang_getUnqualifiedType(element)) != 0;
}

// The variable, parameter or member `expression` names, with the type it is
// declared to have.
std::optional<WrittenType> named_object(CXCursor expression) {
    const CXCursorKind kind = clang_getCursorKind(expression);
    const CXCursor named = clang_getCursorReferenced(expression);
    const CXCursorKind declared = clang_getCursorKind(named);
    if ((kind != CXCursor_DeclRefExpr && kind != CXCursor_MemberRefExpr) ||
        (declared != CXCursor_VarDecl && declared != CXCursor_ParmDecl && declared != CXCursor_FieldDecl))
        return std::nullopt;
    return WrittenType{named, clang_getCursorType(named)};
}

// The expression whose type `owner` has where it writes that as `auto` or as
// `decltype(E)`, whose `E` stands before every other expression of `owner`.
std::optional<CXCursor> typed_by(CXCursor owner, CXType written) {
    if (written.kind == CXType_Auto) {
        const CXCursor initializer = clang_Cursor_getVarDeclInitializer(owner);
        return clang_Cursor_isNull(initializer) != 0 ? std::nullopt : std::optional{initializer};
    }
    if (!take(clang_getTypeSpelling(clang_getUnqualifiedType(written))).starts_with("decltype("))
        return std::nullopt;
    const auto parts = written_children_of(owner);
    const auto operand =
        std::ranges::find_if(parts, [](CXCursor part) { return clang_isExpression(clang_getCursorKind(part)) != 0; });
    return operand == parts.end() ? std::nullopt : std::optional{*operand};
}

// What the library returns of operands that are no objects of a class. It may
// compute how that is spelled, but only a template argument could name a
// refinement of it, and that is refused (library_arguments.cpp).
std::optional<WrittenType> made_by_library(CXCursor call, CXType written) {
    for (int at = 0; at < clang_Cursor_getNumArguments(call); ++at) {
        const CXCursor operand = clang_Cursor_getArgument(call, static_cast<unsigned>(at));
        if (clang_getCanonicalType(clang_getCursorType(operand)).kind == CXType_Record)
            return std::nullopt;
    }
    return WrittenType{clang_getNullCursor(), clang_getCanonicalType(written)};
}

// Where the type of `value`, which is `written`, is spelled: the object it names,
// copies or moves, the type it constructs an object by, or the result of the
// function it calls ([dcl.type.auto.deduct], [dcl.type.decltype]).
std::optional<WrittenType> spelled_at(CXCursor value, CXType written) {
    value = bridge::strip_parens(value);
    // The scope of a name stands before it, as the type of a construction does.
    if (const auto object = named_object(value))
        return object;
    if (const auto parts = written_children_of(value);
        !parts.empty() && clang_isReference(clang_getCursorKind(parts.front())) != 0)
        return WrittenType{value, clang_getCursorType(value)};
    if (clang_getCursorKind(value) != CXCursor_CallExpr)
        return std::nullopt;
    const CXCursor callee = clang_getCursorReferenced(value);
    const CXCursorKind kind = clang_getCursorKind(callee);
    if (kind == CXCursor_FunctionDecl || kind == CXCursor_CXXMethod)
        return in_std(callee) ? made_by_library(value, written)
                              : std::optional{WrittenType{callee, clang_getCursorResultType(callee)}};
    if (kind != CXCursor_Constructor || clang_Cursor_getNumArguments(value) != 1)
        return std::nullopt;
    const CXCursor copied = clang_Cursor_getArgument(value, 0);
    return named_object(bridge::strip_parens(moved_operand_of(copied).value_or(copied)));
}

} // namespace

// Where the type is written that `written`, which `owner` writes as `auto` or as
// `decltype(E)`, stands for. Nothing for any other type and for an expression
// that does not lead there.
std::optional<WrittenType> computed_from(CXCursor owner, CXType written) {
    const auto value = typed_by(owner, written);
    return value ? spelled_at(*value, written) : std::nullopt;
}

// The same argument as it is spelled where aliases and alias templates lead,
// which keeps the alias a refinement is named by. Clang canonicalizes
// `std::vector<Positive>` to `std::vector<int>`, the runtime type, and loses it.
//
// The arguments of an alias template are its own and not the class's, and
// libclang gives the class for such a type, so only `owner`, the declaration
// that writes the type, leads to the alias template. Without one its
// specialization gives the canonical argument, and a refinement it hides is
// refused where it is written (library_arguments.cpp). An invalid type where the
// spelling is not followed.
//
// The owner given with it writes the element as an argument of the template
// that its own type is a specialization of. That need not be `owner`: an alias
// template may name the element itself, whatever its arguments are.
WrittenType written_element_type(CXCursor owner, CXType written) {
    const WrittenType kUnfollowed{clang_getNullCursor(), {CXType_Invalid, {nullptr, nullptr}}};
    const CXType element = first_argument(written);
    const WrittenType canonical{clang_getNullCursor(), element};
    for (unsigned step = 0; step < kMaxExpressionDepth && element.kind != CXType_Invalid; ++step) {
        if (written.kind == CXType_LValueReference || written.kind == CXType_RValueReference) {
            written = clang_getPointeeType(written);
            continue;
        }
        if (written.kind == CXType_Elaborated) {
            written = clang_Type_getNamedType(written);
            continue;
        }
        if (const auto origin = computed_from(owner, written)) {
            owner = origin->owner;
            written = origin->type;
            continue;
        }
        const CXCursor declaration = clang_getTypeDeclaration(written);
        // A substituted template parameter leads to no declaration, and
        // `decltype` of an expression to none either.
        if (clang_getCursorKind(declaration) == CXCursor_NoDeclFound)
            return spelled_canonically(written) ? canonical : kUnfollowed;
        const auto family = written_family(owner, written, declaration, std::nullopt);
        if (family && clang_getCursorKind(*family) == CXCursor_TypeAliasTemplateDecl) {
            const auto parts = children_of(*family);
            const auto alias = std::ranges::find(parts, CXCursor_TypeAliasDecl, clang_getCursorKind);
            if (alias == parts.end())
                return kUnfollowed;
            // The pattern spells the element, or the parameter that is it.
            const WrittenType named = written_element_type(*alias, clang_getTypedefDeclUnderlyingType(*alias));
            const auto given =
                named.type.kind == CXType_Invalid ? std::nullopt : given_for(*family, named.type, written);
            const WrittenType held = given ? WrittenType{owner, *given} : named;
            return spells(held.type, element) ? held : kUnfollowed;
        }
        const CXType underlying = clang_getTypedefDeclUnderlyingType(declaration);
        if (underlying.kind != CXType_Invalid) {
            owner = declaration;
            written = underlying;
            continue;
        }
        // Only a type spelled with the name of the class has the arguments of it.
        const CXType argument = clang_Type_getTemplateArgumentAsType(written, 0);
        if (family && template_name(written) == take(clang_getCursorSpelling(declaration)) && spells(argument, element))
            return {owner, argument};
        return clang_Cursor_isNull(owner) != 0 ? canonical : kUnfollowed;
    }
    return kUnfollowed;
}

} // namespace cppl::clangbridge::detail
