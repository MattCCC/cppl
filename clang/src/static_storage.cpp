#include "static_storage.hpp"

#include "places.hpp"

#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <optional>
#include <string>

namespace cppl::clangbridge::detail {

using bridge::take;

namespace {

// Whether `constexpr` is written among a declaration's specifiers, before its
// name.
bool constexpr_written(CXCursor declaration) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(declaration);
    unsigned name_offset = 0;
    clang_getFileLocation(clang_getCursorLocation(declaration), nullptr, nullptr, nullptr, &name_offset);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(declaration), &tokens, &count);
    bool written = false;
    for (unsigned index = 0; index < count && !written; ++index) {
        unsigned offset = 0;
        clang_getFileLocation(clang_getTokenLocation(unit, tokens[index]), nullptr, nullptr, nullptr, &offset);
        written = offset < name_offset && take(clang_getTokenSpelling(unit, tokens[index])) == "constexpr";
    }
    clang_disposeTokens(unit, tokens, count);
    return written;
}

} // namespace

// A local of static storage a verified body may declare is a constant C++
// initializes before anything reads it: `constexpr`, so that C++ itself checks
// its initializer is a constant expression and nothing runs where it is
// declared ([basic.start.static], [stmt.dcl]), of a type each read takes as the
// value Clang computes (expressions.cpp). Anything else keeps its value from
// one call to the next, where any code with access to it, another thread's
// included, may change it (SPEC.md CONSTRUCT-106, E.19, CONCUR-002).
std::optional<std::string> static_local_refusal(CXCursor declaration, const std::string& name) {
    const std::string local = "local '" + name + "' has static storage";
    if (clang_getCursorTLSKind(declaration) != CXTLS_None) {
        return "thread-local '" + name + "' is not modeled";
    }
    const CXType declared = clang_getCursorType(declaration);
    if (clang_isConstQualifiedType(declared) == 0 || clang_isVolatileQualifiedType(declared) != 0) {
        return local + " and is not a constant: it keeps its value from one call to the next, and any code with "
                       "access to it, another thread's included, may change it, so no value read from it is stable "
                       "without a thread model, which is not modeled (SPEC.md E.19, CONCUR-002, CONSTRUCT-106)";
    }
    const CXType canonical = clang_getCanonicalType(declared);
    if ((canonical.kind < CXType_Bool || canonical.kind > CXType_Int128) && canonical.kind != CXType_Enum) {
        return local + " and type '" + take(clang_getTypeSpelling(declared)) +
               "'; a constant of static storage is modeled for an integer, 'bool' or an enumeration only "
               "(SPEC.md CONSTRUCT-106)";
    }
    if (!constexpr_written(declaration)) {
        return local + " and is 'const' but not 'constexpr': only a 'constexpr' declaration has C++ check that its "
                       "initializer is a constant expression, so that nothing runs where it is declared and every "
                       "read is that value; declare it 'constexpr' (SPEC.md CONSTRUCT-106)";
    }
    return std::nullopt;
}

// A variable of static or thread storage that is not a constant may be changed
// by any code with access to it, another thread's included, so a value read
// from it is stable only under a thread model C++L does not have yet. A
// constant, `const` and not `volatile`, is read as its value (expressions.cpp).
std::optional<std::string> shared_storage_refusal(CXCursor variable) {
    if (clang_getCursorKind(variable) != CXCursor_VarDecl || clang_Cursor_hasVarDeclGlobalStorage(variable) == 0) {
        return std::nullopt;
    }
    const CXType declared = clang_getCursorType(variable);
    if (clang_isConstQualifiedType(declared) != 0 && clang_isVolatileQualifiedType(declared) == 0) {
        return std::nullopt;
    }
    const bool thread = clang_getCursorTLSKind(variable) != CXTLS_None;
    return "'" + take(clang_getCursorSpelling(variable)) + "' has " + (thread ? "thread" : "static") +
           " storage and is not a constant: any code with access to it may change it, another thread's included, so "
           "no value read from it is stable without a thread model, which is not modeled (SPEC.md " +
           (thread ? "E.20" : "E.19") + ", CONCUR-002, CONSTRUCT-10" + (thread ? "7" : "8") + ")";
}

} // namespace cppl::clangbridge::detail
