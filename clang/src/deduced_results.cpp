#include "deduced_results.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "places.hpp"
#include "refinements.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <string>
#include <utility>
#include <vector>

// A return type deduced from `auto` (C++ [dcl.spec.auto]). The contract's
// `result` is a value of the function's return type, so the declaration that
// states the contract has to name it. Which type that is, Clang decides from
// the definition; here it is only read and spelled.
namespace cppl::clangbridge::detail {

using bridge::take;

namespace {

// The type `type` points or refers to, through every level, and itself where
// it does neither.
CXType innermost(CXType type) {
    while (type.kind == CXType_Pointer || type.kind == CXType_LValueReference || type.kind == CXType_RValueReference) {
        type = clang_getCanonicalType(clang_getPointeeType(type));
    }
    return type;
}

// Whether `type` is declared in a function's body, where no other function
// finds it by any name.
bool local_to_a_function(CXType type) {
    for (CXCursor scope = clang_getTypeDeclaration(type);
         clang_Cursor_isNull(scope) == 0 && clang_isDeclaration(clang_getCursorKind(scope)) != 0;
         scope = clang_getCursorSemanticParent(scope)) {
        const CXCursorKind kind = clang_getCursorKind(scope);
        if (kind == CXCursor_FunctionDecl || kind == CXCursor_CXXMethod || kind == CXCursor_FunctionTemplate ||
            kind == CXCursor_ConversionFunction || kind == CXCursor_Constructor || kind == CXCursor_Destructor) {
            return true;
        }
    }
    return false;
}

// The name of the canonical type `type`, every class and enumeration in it
// qualified from the global namespace, so that it means the same wherever it
// is written.
std::string qualified_spelling(CXType type, CXCursor function) {
    CXPrintingPolicy policy = clang_getCursorPrintingPolicy(function);
    std::string spelling = take(clang_getFullyQualifiedName(type, policy, 1));
    clang_PrintingPolicy_dispose(policy);
    return spelling;
}

} // namespace

std::vector<DeducedResult> deduced_results(const std::vector<CXCursor>& functions, const Selection& selection) {
    std::vector<DeducedResult> found;
    if (selection.deduced_offsets.empty()) {
        return found;
    }
    for (const CXCursor function : functions) {
        const std::size_t offset = physical_offset(function);
        if (!std::ranges::contains(selection.deduced_offsets, offset)) {
            continue;
        }
        const CXType type = clang_getCanonicalType(clang_getCursorResultType(function));
        const CXType inner = innermost(type);
        // Clang leaves the placeholder where no definition deduces it.
        if (inner.kind == CXType_Auto || inner.kind == CXType_Invalid) {
            continue;
        }
        DeducedResult result;
        result.analysis_offset = offset;
        result.is_void = type.kind == CXType_Void;
        result.spelling = qualified_spelling(type, function);
        // A lambda's type, an unnamed class's, and a declarator such as a
        // pointer to a function's are printed with parentheses, and none is a
        // name a parameter can be declared with.
        result.nameable =
            !result.spelling.empty() && result.spelling.find('(') == std::string::npos && !local_to_a_function(inner);
        found.push_back(std::move(result));
    }
    return found;
}

} // namespace cppl::clangbridge::detail
