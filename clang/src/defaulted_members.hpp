#pragma once

#include "places.hpp"
#include "types.hpp"

#include <clang-c/Index.h>

namespace cppl::clangbridge::detail {

// [dcl.fct.def.default]: explicitly defaulted on the first declaration is
// not user-provided. A later '= default' is user-provided and value-
// initialization need not zero the object before calling it.
inline bool first_defaulted(CXCursor member) {
    const auto first = clang_getCanonicalCursor(member);
    if (clang_Cursor_isNull(first) || !clang_CXXMethod_isDefaulted(first) || clang_CXXMethod_isDeleted(first))
        return false;
    // Check the *first declaration's spelling*, not a property potentially
    // inherited from a later redeclaration. Macro-generated or unavailable
    // spelling is refused unless Clang exposes the actual '= default' tokens.
    const auto unit = clang_Cursor_getTranslationUnit(first);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(first), &tokens, &count);
    struct Cleanup {
        CXTranslationUnit unit;
        CXToken* tokens;
        unsigned count;
        ~Cleanup() {
            clang_disposeTokens(unit, tokens, count);
        }
    } cleanup{unit, tokens, count};
    if (count < 2 || count > 4096 || tokens == nullptr)
        return false;
    for (unsigned i = 1; i < count; ++i) {
        if (clang_getTokenKind(tokens[i]) != CXToken_Keyword ||
            bridge::take(clang_getTokenSpelling(unit, tokens[i])) != "default")
            continue;
        if (bridge::take(clang_getTokenSpelling(unit, tokens[i - 1])) == "=")
            return true;
    }
    return false;
}

// The only admitted explicit default constructor has no parameters, is
// non-user-provided and is not deleted. A class that declares no constructor
// is left to Clang's implicit default-constructor resolution. Templates are
// refused: they can participate in overload selection after substitution.
inline bool memberwise_default(CXType record) {
    const auto definition = clang_getCursorDefinition(clang_getTypeDeclaration(clang_getCanonicalType(record)));
    if (clang_Cursor_isNull(definition))
        return false;
    bool declares = false;
    bool defaulted = false;
    for (const auto member : bridge::children_of(definition)) {
        const auto kind = clang_getCursorKind(member);
        if (kind == CXCursor_FunctionTemplate && clang_getTemplateCursorKind(member) == CXCursor_Constructor)
            return false;
        if (kind != CXCursor_Constructor)
            continue;
        declares = true;
        if (!clang_CXXConstructor_isDefaultConstructor(member))
            continue;
        if (defaulted || clang_Cursor_getNumArguments(member) != 0 || !first_defaulted(member))
            return false;
        defaulted = true;
    }
    return !declares || defaulted;
}

inline bool user_constructor(CXType record) {
    const auto definition = clang_getCursorDefinition(clang_getTypeDeclaration(clang_getCanonicalType(record)));
    if (clang_Cursor_isNull(definition))
        return true;
    for (const auto member : bridge::children_of(definition)) {
        const auto kind = clang_getCursorKind(member);
        if (kind == CXCursor_FunctionTemplate && clang_getTemplateCursorKind(member) == CXCursor_Constructor)
            return true;
        if (kind == CXCursor_Constructor && !clang_CXXMethod_isDeleted(member) && !first_defaulted(member))
            return true;
    }
    return false;
}

// A structural model alone cannot authorize an implicit constructor call.
// This query is used at the entrances to memberwise/aggregate initialization;
// it deliberately rejects a class with any effectful base constructor even
// when a particular C++ overload might select a defaulted one.
inline bool effectful_base_construction(CXType record, unsigned depth = 0) {
    if (depth >= 32)
        return true;
    struct Scan {
        bool effectful = false;
        unsigned depth = 0;
    } scan{false, depth};
    clang_visitCXXBaseClasses(
        clang_getCanonicalType(record),
        [](CXCursor base, CXClientData data) {
            auto& state = *static_cast<Scan*>(data);
            const auto type = clang_getCursorType(base);
            if (user_constructor(type) || effectful_base_construction(type, state.depth + 1)) {
                state.effectful = true;
                return CXVisit_Break;
            }
            return CXVisit_Continue;
        },
        &scan);
    return scan.effectful;
}

inline bool user_destructor(CXType record) {
    const auto canonical = clang_getCanonicalType(record);
    if (canonical.kind != CXType_Record)
        return false;
    const auto definition = clang_getCursorDefinition(clang_getTypeDeclaration(canonical));
    if (clang_Cursor_isNull(definition))
        return true;
    const auto has_body = [](CXCursor declaration) {
        for (const auto member : bridge::children_of(declaration)) {
            if (clang_getCursorKind(member) == CXCursor_Destructor && !clang_CXXMethod_isDeleted(member) &&
                !first_defaulted(member))
                return true;
        }
        return false;
    };
    if (has_body(definition))
        return true;
    const auto primary = clang_getSpecializedCursorTemplate(definition);
    return !clang_Cursor_isNull(primary) && has_body(primary);
}

// Like construction, destruction of a base cannot be inferred merely from
// the fact that its fields occur in the record's representation. This query
// is independent of the order/shape of those fields. It is conservative for
// incomplete classes, and its visit budget covers the whole hierarchy.
inline bool effectful_base_destruction(CXType record) {
    bool effectful = false;
    clang_visitCXXBaseClasses(
        clang_getCanonicalType(record),
        [](CXCursor base, CXClientData data) {
            if (requires_program_destruction(clang_getCursorType(base))) {
                *static_cast<bool*>(data) = true;
                return CXVisit_Break;
            }
            return CXVisit_Continue;
        },
        &effectful);
    return effectful;
}

} // namespace cppl::clangbridge::detail
