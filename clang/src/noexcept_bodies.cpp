#include "noexcept_bodies.hpp"

#include "function_try.hpp"
#include "library_functions.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// A verified function declared not to throw (SPEC.md 33, T.26, Annex Z.34).
// An exception that reaches the end of such a function does not leave it: the
// program ends through std::terminate. A path that throws owes no
// postcondition, which is right for a function an exception leaves and wrong
// for one it cannot, so the two are not mixed. A `throw` in such a body, and a
// call of a function that is neither declared not to throw nor verified, are
// refused by name, reached or not, but inside a `try` block whose `catch (...)`
// catches each. A verified callee is called where its own body shows that no
// exception leaves it: the normal postcondition does not show it (SPEC.md
// EXCEPTCONCUR-002).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

namespace {

// Whether `function` is declared not to throw: `noexcept`, `noexcept(true)`,
// `throw()` or the `nothrow` of a declaration Clang knows. A computed
// specification is taken to be non-throwing for the function whose body is
// checked, which refuses more, and to be potentially throwing for a callee,
// which also refuses more.
bool declared_non_throwing(CXCursor function, bool computed) {
    switch (clang_getCursorExceptionSpecificationType(function)) {
        case CXCursor_ExceptionSpecificationKind_BasicNoexcept:
        case CXCursor_ExceptionSpecificationKind_DynamicNone:
        case CXCursor_ExceptionSpecificationKind_NoThrow:
            return true;
        case CXCursor_ExceptionSpecificationKind_ComputedNoexcept:
            return computed;
        default:
            return false;
    }
}

bool is_function(CXCursorKind kind) {
    return kind == CXCursor_FunctionDecl || kind == CXCursor_CXXMethod || kind == CXCursor_Constructor ||
           kind == CXCursor_ConversionFunction || kind == CXCursor_FunctionTemplate;
}

struct Scan {
    const std::string* prefix = nullptr;
    const std::vector<std::size_t>* verified = nullptr;
    CXCursor declaration = clang_getNullCursor();
    std::string function;
    std::optional<std::string> refusal;
};

std::string line_of(CXCursor cursor) {
    return std::to_string(presumed_location(clang_getCursorLocation(cursor)).line);
}

CXChildVisitResult visit(CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
    auto& scan = *static_cast<Scan*>(data);
    if (scan.refusal.has_value()) {
        return CXChildVisit_Break;
    }
    const CXCursorKind kind = clang_getCursorKind(cursor);
    // Code an unsafe block holds is not verified code (SPEC.md 26); what the
    // projector declared is a clause, not code that runs; and the operand of
    // `noexcept` or `sizeof` is not evaluated.
    if (unsafe_marker_of(cursor, *scan.prefix).has_value() || kind == CXCursor_UnaryExpr ||
        (kind == CXCursor_VarDecl && !scan.prefix->empty() &&
         take(clang_getCursorSpelling(cursor)).starts_with(*scan.prefix))) {
        return CXChildVisit_Continue;
    }
    if (scan_caught(scan.declaration, cursor, visit, data)) {
        return CXChildVisit_Continue;
    }
    const std::string ends = "' is declared not to throw: an exception reaching its end would end the program "
                             "through std::terminate, which is not an exit any path models (SPEC.md "
                             "DEFINEDBEHAVIOR-026, EXCEPTCONCUR-002)";
    if (kind == CXCursor_CXXThrowExpr) {
        scan.refusal = "it throws at line " + line_of(cursor) + ", and '" + scan.function + ends;
        return CXChildVisit_Break;
    }
    if (kind == CXCursor_CallExpr) {
        const CXCursor callee = clang_getCursorReferenced(cursor);
        if (clang_Cursor_isNull(callee) == 0 && is_function(clang_getCursorKind(callee)) &&
            !declared_non_throwing(callee, false) && !value_call(cursor).has_value() &&
            (scan.verified == nullptr ||
             !std::ranges::contains(*scan.verified, physical_offset(clang_getCanonicalCursor(callee))))) {
            scan.refusal = "it calls '" + take(clang_getCursorSpelling(callee)) + "' at line " + line_of(cursor) +
                           ", which is not declared not to throw, and '" + scan.function + ends;
            return CXChildVisit_Break;
        }
    }
    return CXChildVisit_Recurse;
}

} // namespace

bool scan_caught(CXCursor function, CXCursor statement, CXCursorVisitor visitor, CXClientData data) {
    const std::vector<CXCursor> parts =
        clang_getCursorKind(statement) == CXCursor_CXXTryStmt ? children_of(statement) : std::vector<CXCursor>{};
    if (parts.size() < 2 || throws_again(function, statement)) {
        return false;
    }
    const std::vector<CXCursor> last = children_of(parts.back());
    if (clang_getCursorKind(parts.back()) != CXCursor_CXXCatchStmt || last.size() != 1 ||
        clang_getCursorKind(last.front()) != CXCursor_CompoundStmt) {
        return false;
    }
    struct Lambdas {
        CXCursorVisitor visitor;
        CXClientData data;
    };
    Lambdas lambdas{visitor, data};
    clang_visitChildren(
        parts.front(),
        [](CXCursor cursor, CXCursor, CXClientData held) {
            if (clang_getCursorKind(cursor) != CXCursor_LambdaExpr) {
                return CXChildVisit_Recurse;
            }
            const auto& scan = *static_cast<Lambdas*>(held);
            clang_visitChildren(cursor, scan.visitor, scan.data);
            return CXChildVisit_Continue;
        },
        &lambdas);
    for (std::size_t index = 1; index < parts.size(); ++index) {
        clang_visitChildren(parts[index], visitor, data);
    }
    return true;
}

std::vector<CXCursor> uncaught_unsafe_blocks(CXCursor function, CXCursor body, const std::string& prefix) {
    struct Search {
        CXCursor function;
        const std::string* prefix;
        std::vector<CXCursor> found;

        static CXChildVisitResult visit(CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
            auto& search = *static_cast<Search*>(data);
            if (unsafe_marker_of(cursor, *search.prefix).has_value()) {
                search.found.push_back(cursor);
                return CXChildVisit_Continue;
            }
            return scan_caught(search.function, cursor, visit, data) ? CXChildVisit_Continue : CXChildVisit_Recurse;
        }
    };
    Search search{function, &prefix, {}};
    if (Search::visit(body, clang_getNullCursor(), &search) == CXChildVisit_Recurse) {
        clang_visitChildren(body, Search::visit, &search);
    }
    return std::move(search.found);
}

std::optional<std::string> noexcept_escape(CXCursor function, CXCursor body, const std::string& prefix,
                                           const std::vector<std::size_t>* verified) {
    if (!declared_non_throwing(function, true)) {
        return std::nullopt;
    }
    Scan scan{.prefix = &prefix,
              .verified = verified,
              .declaration = function,
              .function = take(clang_getCursorSpelling(function))};
    clang_visitChildren(body, visit, &scan);
    return std::move(scan.refusal);
}

} // namespace cppl::clangbridge::detail
