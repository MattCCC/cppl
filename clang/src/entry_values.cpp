// `old(e)` in a postcondition (SPEC.md 11.4).
//
// The projector writes the form for Clang as a call of a function template it
// declares at the top of the analysis text, `$ol(e)`, the same number of bytes
// as `old(e)` (frontend/src/entry_values.cpp). Clang resolves `e` exactly as
// written, in the scope the postcondition has, and the call is read back here
// as `e` marked as read in the entry state. Which value each parameter read
// inside it denotes is decided where the postcondition is stated
// (obligations/src/entry_values.cpp): its value on entry, never the one the
// call leaves.
//
// The entry state this implementation models across a call is what it gives a
// post-state: the parameters, a reference parameter's object and the implicit
// object's members (SPEC.md VERIFIED-031, CONTRACT-009). Storage a pointer
// designates and a variable of static storage have no modeled entry value, so
// an `old(...)` reading either is refused here, by name, rather than read as
// something it is not (SPEC.md 11.4, Annex F.4).

#include "entry_values.hpp"

#include "cppl/clang/ast.hpp"
#include "expressions.hpp"
#include "places.hpp"
#include "pointee_values.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

// The projector's `$ol` is a function template of the translation unit's own
// scope, which no program can name: the frontend refuses `$ol` written
// anywhere.
bool entry_marker(CXCursor declaration) {
    if (clang_Cursor_isNull(declaration) != 0) {
        return false;
    }
    const CXCursorKind kind = clang_getCursorKind(declaration);
    return (kind == CXCursor_FunctionTemplate || kind == CXCursor_FunctionDecl) &&
           take(clang_getCursorSpelling(declaration)) == "$ol" &&
           clang_getCursorKind(clang_getCursorSemanticParent(declaration)) == CXCursor_TranslationUnit;
}

namespace {

constexpr unsigned kMaxSnapshotDepth = 256;

// Whether a call's callee is a specialization of the projector's `$ol`.
bool is_snapshot(CXCursor referenced) {
    return clang_Cursor_isNull(referenced) == 0 && clang_getCursorKind(referenced) == CXCursor_FunctionDecl &&
           entry_marker(referenced);
}

bool designates_through_pointer(CXCursor base) {
    const CXCursor inner = strip_parens(base);
    return clang_getCursorKind(inner) != CXCursor_CXXThisExpr &&
           clang_getCanonicalType(clang_getCursorType(inner)).kind == CXType_Pointer;
}

// Why the state `cursor` reads in its entry state is not modeled, or nothing
// when everything it reads is.
std::optional<std::string> unmodeled_state(CXCursor cursor, const Signature& signature, unsigned depth) {
    if (depth > kMaxSnapshotDepth) {
        return "'old(...)' nests deeper than the bridge reads";
    }
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_CallExpr && is_snapshot(clang_getCursorReferenced(cursor))) {
        return "'old(...)' cannot be nested: its operand is already read in the entry state (SPEC.md 11.4)";
    }
    if (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_Deref) {
        // The one object a pointer parameter designates that a precondition
        // states readable is read as the call found it (SPEC.md STORAGE-013).
        if (reads_pointee_value(cursor, signature)) {
            return std::nullopt;
        }
        return "'old(...)' cannot read storage a pointer designates: its entry value is not modeled, only a "
               "parameter's, a reference parameter's object's and the implicit object's members' are (SPEC.md 11.4)";
    }
    const std::vector<CXCursor> children = children_of(cursor);
    if (kind == CXCursor_MemberRefExpr && !children.empty() && designates_through_pointer(children.front())) {
        return "'old(...)' cannot read a member through a pointer: the entry value of the object it designates is "
               "not modeled (SPEC.md 11.4)";
    }
    // An array decays to a pointer only beneath the implicit conversion
    // `strip_parens` passes through, so a base that is a pointer before it is one.
    if (kind == CXCursor_ArraySubscriptExpr && !children.empty() && designates_through_pointer(children.front())) {
        return "'old(...)' cannot read an element through a pointer: the entry value of the storage it designates "
               "is not modeled (SPEC.md 11.4)";
    }
    if (kind == CXCursor_DeclRefExpr) {
        const CXCursor named = clang_getCursorReferenced(cursor);
        if (clang_getCursorKind(named) == CXCursor_VarDecl &&
            clang_isConstQualifiedType(clang_getCursorType(named)) == 0) {
            return "'old(...)' cannot read '" + take(clang_getCursorSpelling(named)) +
                   "', which is not a parameter: the entry value of a variable of static storage is not modeled "
                   "(SPEC.md 11.4)";
        }
    }
    for (const CXCursor child : children) {
        if (std::optional<std::string> reason = unmodeled_state(child, signature, depth + 1)) {
            return reason;
        }
    }
    return std::nullopt;
}

} // namespace

std::optional<Expr> entry_value_expression(CXCursor cursor, const Signature& signature, const Locals& locals,
                                           unsigned depth) {
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr || !is_snapshot(clang_getCursorReferenced(cursor))) {
        return std::nullopt;
    }
    // Only a clause is written so: the projector writes `$ol` nowhere else.
    if (!signature.clause) {
        return unsupported_expression(cursor, "'old(...)' denotes an entry value only in a function postcondition "
                                              "(SPEC.md 11.4)");
    }
    if (clang_Cursor_getNumArguments(cursor) != 1) {
        return unsupported_expression(cursor, "'old(...)' snapshots exactly one expression (SPEC.md 11.4)");
    }
    const CXCursor operand = clang_Cursor_getArgument(cursor, 0);
    if (std::optional<std::string> reason = unmodeled_state(operand, signature, 0)) {
        return unsupported_expression(operand, std::move(*reason));
    }
    Expr value = build_expression(operand, signature, locals, depth + 1);
    if (std::holds_alternative<Unsupported>(value.node)) {
        return value;
    }
    Expr snapshot;
    snapshot.type = value.type;
    snapshot.location = presumed_location(clang_getCursorLocation(cursor));
    snapshot.node = EntryValue{{std::move(value)}};
    return snapshot;
}

} // namespace cppl::clangbridge::detail
