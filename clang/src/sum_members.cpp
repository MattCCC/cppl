#include "sum_members.hpp"

#include "access.hpp"
#include "call_objects.hpp"
#include "cppl/clang/ast.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "sum_types.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <variant>
#include <vector>

// A member of a struct, an element of an array or a component of a pair or a
// tuple that is a std::optional, a std::variant or a std::expected is followed
// as a local of its type is: one place, whose state and payloads are
// projections of its value and which every write replaces whole. Only how it is
// given its first value differs, since the element of a braced list is shown as
// it is written; the value it constructs is the one the same construction gives
// a local (sum_types.cpp).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;
using bridge::take;

namespace {

bool is_expression(CXCursor cursor) {
    return clang_isExpression(clang_getCursorKind(cursor)) != 0;
}

// Whether `cursor` is made of constants alone, through constructions of the
// library's. Any other form is not, which only refuses more.
bool names_constants(CXCursor cursor, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return false;
    }
    switch (clang_getCursorKind(cursor)) {
        case CXCursor_IntegerLiteral:
        case CXCursor_CharacterLiteral:
        case CXCursor_CXXBoolLiteralExpr:
        case CXCursor_FloatingLiteral:
            return true;
        case CXCursor_DeclRefExpr: {
            const CXCursor named = clang_getCursorReferenced(cursor);
            return clang_getCursorKind(named) == CXCursor_EnumConstantDecl ||
                   (clang_getCursorKind(named) == CXCursor_VarDecl &&
                    take(clang_getCursorSpelling(named)) == "nullopt" && declared_in_std(named));
        }
        case CXCursor_CallExpr: {
            const CXCursor callee = clang_getCursorReferenced(cursor);
            if (clang_getCursorKind(callee) != CXCursor_Constructor || !declared_in_std(enclosing_record(callee))) {
                return false;
            }
            break;
        }
        case CXCursor_UnexposedExpr:
        case CXCursor_ParenExpr:
        case CXCursor_InitListExpr:
            break;
        default:
            return false;
    }
    return std::ranges::all_of(children_of(cursor), [&](CXCursor child) {
        return !is_expression(child) || names_constants(child, depth + 1);
    });
}

} // namespace

std::optional<Expr> initial_sum(BodyLowering& lowering, const BodyLowering::AggregateLeaf& leaf, Locals& state,
                                CXCursor at) {
    const CXType written = clang_getUnqualifiedType(clang_getCanonicalType(leaf.written));
    if (written.kind != CXType_Record) {
        return lowering.reject("'" + leaf.spelling + "' of type '" + leaf.type.spelling +
                               "' is initialized where its type could not be resolved");
    }
    SumCall made;
    made.constructor = true;
    made.name = "constructor";
    made.written = written;
    made.type = leaf.type;
    made.type.refinements.clear();
    CXCursor where = at;
    if (clang_Cursor_isNull(leaf.initializer) == 0) {
        where = strip_parens(leaf.initializer);
        if (clang_getCursorKind(where) == CXCursor_InitListExpr) {
            made.arguments = children_of(where);
        } else {
            made.arguments.push_back(where);
        }
    }
    const bool last = !state.evaluates_more();
    if (!made.arguments.empty() && !lowering.begin_unordered(where, clang_getNullCursor(), state)) {
        return std::nullopt;
    }
    for (const CXCursor argument : made.arguments) {
        if (clang_getCursorKind(strip_parens(argument)) == CXCursor_InitListExpr) {
            return lowering.reject("'" + leaf.spelling + "' of type '" + leaf.type.spelling +
                                   "' is given a braced list for its payload, which is not modeled there; name the "
                                   "payload in a local of its own");
        }
        if (!lowering.materialize(argument, state)) {
            return std::nullopt;
        }
    }
    Expr value = sum_value(made, where, lowering.signature, state, 0);
    if (const auto* refused = std::get_if<Unsupported>(&value.node)) {
        return lowering.reject("initializing '" + leaf.spelling + "': " + refused->reason);
    }
    if (last && !lowering.end_unordered(state)) {
        return std::nullopt;
    }
    lowering.library_models.insert(leaf.type.representation.kind);
    return value;
}

std::optional<CXCursor> constant_sum_initializer(CXCursor field) {
    std::optional<CXCursor> initializer;
    for (const CXCursor child : children_of(field)) {
        if (!is_expression(child)) {
            continue;
        }
        if (initializer.has_value()) {
            return std::nullopt;
        }
        initializer = child;
    }
    return initializer.has_value() && names_constants(*initializer, 0) ? initializer : std::nullopt;
}

} // namespace cppl::clangbridge::detail
