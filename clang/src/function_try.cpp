#include "function_try.hpp"

#include "places.hpp"
#include "refinements.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <optional>
#include <ranges>
#include <string>
#include <vector>

// A function-try-block that is the body of a constructor or a destructor
// (C++ [except.handle], [except.ctor], SPEC.md EXCEPT-001, CLASS-004,
// CLASS-005). Its handlers also catch what a constructor's mem-initializers
// throw. Before one is entered, every base and member of the object already
// constructed, or not yet destroyed, is destroyed, so nothing a handler does may
// refer to the object. A handler that runs to its end throws its exception
// again, so no handler of a constructor completes the object; one of a
// destructor may `return`, which ends the destructor normally with nothing left
// to destroy. The parameters outlive the handlers. The bridge lowers it as a
// `try` statement around the whole function (handlers.cpp) whose exceptions
// first destroy the object (construction_unwinding.cpp).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

namespace {

// Whether `cursor` names the object a member function runs on: `this`, or a
// member named without an object before it, where Clang shows no expression.
bool names_object(CXCursor cursor) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    return kind == CXCursor_CXXThisExpr ||
           (kind == CXCursor_MemberRefExpr && std::ranges::none_of(children_of(cursor), [](CXCursor part) {
                return clang_isExpression(clang_getCursorKind(part)) != 0;
            }));
}

CXChildVisitResult find_object(CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
    auto& found = *static_cast<std::optional<CXCursor>*>(data);
    if (names_object(cursor)) {
        found = cursor;
        return CXChildVisit_Break;
    }
    return CXChildVisit_Recurse;
}

// Whether the last statement of the block of `handler` is a `return`, so that
// control never runs to the block's end.
bool returns(CXCursor handler) {
    const std::vector<CXCursor> parts = children_of(handler);
    if (clang_getCursorKind(handler) != CXCursor_CXXCatchStmt || parts.empty() ||
        clang_getCursorKind(parts.back()) != CXCursor_CompoundStmt) {
        return false;
    }
    const std::vector<CXCursor> statements = children_of(parts.back());
    return !statements.empty() && clang_getCursorKind(statements.back()) == CXCursor_ReturnStmt;
}

} // namespace

std::optional<CXCursor> function_try_block(CXCursor definition) {
    const CXCursorKind kind = clang_getCursorKind(definition);
    if (kind != CXCursor_Constructor && kind != CXCursor_Destructor) {
        return std::nullopt;
    }
    for (const CXCursor child : children_of(definition)) {
        if (clang_getCursorKind(child) == CXCursor_CXXTryStmt) {
            return child;
        }
    }
    return std::nullopt;
}

// A statement Clang shows under another has no function of its own to compare
// it by, so the two are compared by where they stand.
bool throws_again(CXCursor function, CXCursor statement) {
    const std::optional<CXCursor> body = function_try_block(function);
    if (!body.has_value() || clang_getCursorKind(statement) != CXCursor_CXXTryStmt ||
        physical_offset(*body) != physical_offset(statement)) {
        return false;
    }
    const std::vector<CXCursor> parts = children_of(statement);
    return clang_getCursorKind(function) == CXCursor_Constructor || parts.size() < 2 ||
           !std::ranges::all_of(parts | std::views::drop(1), returns);
}

std::optional<std::string> names_destroyed_object(CXCursor statement) {
    for (const CXCursor handler : children_of(statement)) {
        std::optional<CXCursor> named;
        if (clang_getCursorKind(handler) == CXCursor_CXXCatchStmt) {
            clang_visitChildren(handler, find_object, &named);
        }
        if (named.has_value()) {
            const std::string spelled = take(clang_getCursorSpelling(*named));
            return "a handler of its function-try-block names '" + (spelled.empty() ? std::string("this") : spelled) +
                   "' at line " + std::to_string(presumed_location(clang_getCursorLocation(*named)).line) +
                   ", and the bases and members of the object are destroyed before the handler runs, so referring to "
                   "them there is undefined behavior (C++ [except.handle], SPEC.md EXCEPT-001, CLASS-015)";
        }
    }
    return std::nullopt;
}

} // namespace cppl::clangbridge::detail
