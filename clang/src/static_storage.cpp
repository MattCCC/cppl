#include "static_storage.hpp"

#include "cppl/clang/ast.hpp"
#include "domains.hpp"
#include "places.hpp"
#include "types.hpp"

#include <clang-c/Index.h>
#include <optional>
#include <string>

namespace cppl::clangbridge::detail {

using bridge::take;

// A local of static storage a verified body may declare is a constant C++
// initializes before anything reads it: its initializer is one C++ checks to
// be a constant expression, `constexpr` or a literal (initializer_is_checked,
// the check of a namespace-scope constant), so nothing runs where it is
// declared ([basic.start.static], [stmt.dcl]), and it has a type each read
// takes as the value Clang computes (expressions.cpp). Anything else keeps its
// value from one call to the next, where any code with access to it, another
// thread's included, may change it (SPEC.md CONSTRUCT-106, E.19, CONCUR-002).
std::optional<std::string> static_local_refusal(CXCursor declaration, const std::string& name) {
    const std::string local = "local '" + name + "' has static storage";
    const CXType declared = clang_getCursorType(declaration);
    if (clang_isConstQualifiedType(declared) == 0 || clang_isVolatileQualifiedType(declared) != 0) {
        return local + " and is not a constant: it keeps its value from one call to the next, and any code with "
                       "access to it, another thread's included, may change it, so no value read from it is stable "
                       "without a thread model, which is not modeled (SPEC.md E.19, CONCUR-002, CONSTRUCT-106)";
    }
    const CXType canonical = clang_getCanonicalType(declared);
    if ((canonical.kind < CXType_Bool || canonical.kind > CXType_Int128) && canonical.kind != CXType_Enum &&
        convert_type(declared).kind != TypeKind::Float) {
        return local + " and type '" + take(clang_getTypeSpelling(declared)) +
               "'; a constant of static storage is modeled for an integer, a floating value, 'bool' or an enumeration "
               "only (SPEC.md CONSTRUCT-106)";
    }
    if (!initializer_is_checked(declaration)) {
        return local + " and an initializer that is neither 'constexpr' nor a literal, so C++ does not check that it "
                       "is a constant expression, and code may run where it is declared; declare it 'constexpr' "
                       "(SPEC.md CONSTRUCT-106)";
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

std::optional<std::string> hidden_effect_in(CXCursor body, unsigned depth) {
    if (clang_getCursorKind(body) == CXCursor_CXXNewExpr || clang_getCursorKind(body) == CXCursor_CXXDeleteExpr)
        return "it changes an object lifetime through new or delete (SPEC.md PURE-002)";
    if (clang_getCursorKind(body) == CXCursor_GCCAsmStmt)
        return "it executes inline assembly (SPEC.md PURE-002, CONSTRUCT-104)";
    if (clang_getCursorKind(body) == CXCursor_VarDecl && clang_getCursorTLSKind(body) != CXTLS_None) {
        return "it declares thread-local '" + take(clang_getCursorSpelling(body)) + "'";
    }
    if (depth > kMaxExpressionDepth) {
        return std::string("it nests deeper than the bridge reads");
    }
    for (const CXCursor child : bridge::written_children_of(body)) {
        if (std::optional<std::string> found = hidden_effect_in(child, depth + 1)) {
            return found;
        }
    }
    return std::nullopt;
}

} // namespace cppl::clangbridge::detail
