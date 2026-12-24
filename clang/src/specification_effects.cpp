#include "specification_effects.hpp"

#include "places.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// A specification is evaluated for its value alone (SPEC.md 4, DOMAIN-004,
// Annex U). An assignment, a compound assignment, an increment or a decrement
// written in a contract, a loop clause or another specification expression the
// projector states as code would be a side effect of evaluating it, so it is
// refused by name where it is written, rather than by the storage it writes,
// which a clause has none of. A clause written in a body, such as a loop
// invariant, is a declaration the projector marked. A call of a function that
// is not pure is refused where the call is stated to the formal core.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

namespace {

// The operator a cursor writes its operand with, when it writes one.
std::optional<std::string> written_with(CXCursor cursor) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_CompoundAssignOperator) {
        return take(clang_getBinaryOperatorKindSpelling(clang_getCursorBinaryOperatorKind(cursor)));
    }
    if (kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Assign) {
        return "=";
    }
    if (kind == CXCursor_UnaryOperator) {
        switch (clang_getCursorUnaryOperatorKind(cursor)) {
            case CXUnaryOperator_PreInc:
            case CXUnaryOperator_PostInc:
                return "++";
            case CXUnaryOperator_PreDec:
            case CXUnaryOperator_PostDec:
                return "--";
            default:
                return std::nullopt;
        }
    }
    return std::nullopt;
}

struct Scan {
    std::optional<std::string> refusal = std::nullopt;
};

CXChildVisitResult visit(CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
    auto& scan = *static_cast<Scan*>(data);
    const std::optional<std::string> written = written_with(cursor);
    if (!written.has_value()) {
        return CXChildVisit_Recurse;
    }
    std::string target = "an object";
    CXCursor operand = clang_getNullCursor();
    clang_visitChildren(
        cursor,
        [](CXCursor child, CXCursor, CXClientData first) {
            *static_cast<CXCursor*>(first) = child;
            return CXChildVisit_Break;
        },
        &operand);
    if (clang_Cursor_isNull(operand) == 0 && clang_getCursorKind(strip_parens(operand)) == CXCursor_DeclRefExpr) {
        target = "'" + take(clang_getCursorSpelling(clang_getCursorReferenced(strip_parens(operand)))) + "'";
    }
    scan.refusal = "it writes " + target + " with '" + *written + "' at line " +
                   std::to_string(presumed_location(clang_getCursorLocation(cursor)).line) +
                   ", and evaluating a specification has no side effects (SPEC.md DOMAIN-004)";
    return CXChildVisit_Break;
}

struct Clauses {
    const std::string* prefix = nullptr;
    std::optional<std::string> refusal = std::nullopt;
};

CXChildVisitResult visit_clauses(CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
    auto& clauses = *static_cast<Clauses*>(data);
    if (clang_getCursorKind(cursor) != CXCursor_VarDecl ||
        !take(clang_getCursorSpelling(cursor)).starts_with(*clauses.prefix)) {
        return CXChildVisit_Recurse;
    }
    clauses.refusal = specification_effect(cursor);
    return clauses.refusal.has_value() ? CXChildVisit_Break : CXChildVisit_Continue;
}

} // namespace

std::optional<std::string> specification_effect(CXCursor body) {
    Scan scan;
    clang_visitChildren(body, visit, &scan);
    return std::move(scan.refusal);
}

std::vector<CXCursor> stated_statements(CXCursor body) {
    std::vector<CXCursor> statements = children_of(body);
    const auto directive = [](CXCursor statement) {
        if (clang_getCursorKind(statement) != CXCursor_DeclStmt) {
            return false;
        }
        const std::vector<CXCursor> declared = children_of(statement);
        return declared.size() == 1 && clang_getCursorKind(declared.front()) == CXCursor_UsingDirective;
    };
    statements.erase(statements.begin(), std::ranges::find_if_not(statements, directive));
    return statements;
}

std::optional<std::string> clause_effect(CXCursor body, const std::string& prefix) {
    if (prefix.empty()) {
        return std::nullopt;
    }
    Clauses clauses{.prefix = &prefix};
    clang_visitChildren(body, visit_clauses, &clauses);
    return std::move(clauses.refusal);
}

} // namespace cppl::clangbridge::detail
