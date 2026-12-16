#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "expressions.hpp"
#include "lowering.hpp"
#include "places.hpp"

#include <algorithm>
#include <array>
#include <clang-c/Index.h>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

// `throw` on a verified path (SPEC.md 33, EXCEPT-001, Annex K.1, K.3).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

namespace {

// The standard exception classes of [std.exceptions] that a string literal
// constructs. Their constructors have no precondition but a valid
// null-terminated string, which a literal is, and touch no storage a verified
// claim states.
constexpr std::array<std::string_view, 9> kStandardExceptions{"logic_error",  "invalid_argument", "domain_error",
                                                              "length_error", "out_of_range",     "runtime_error",
                                                              "range_error",  "overflow_error",   "underflow_error"};

// Whether `declaration` is declared in namespace `std`, directly or through
// the inline namespaces a library puts its declarations in.
bool in_std(CXCursor declaration) {
    CXCursor parent = bridge::enclosing_scope(declaration);
    while (clang_getCursorKind(parent) == CXCursor_Namespace && clang_Cursor_isInlineNamespace(parent) != 0) {
        parent = bridge::enclosing_scope(parent);
    }
    return clang_getCursorKind(parent) == CXCursor_Namespace && take(clang_getCursorSpelling(parent)) == "std" &&
           clang_getCursorKind(bridge::enclosing_scope(parent)) == CXCursor_TranslationUnit;
}

// The expressions among `cursor`'s children: a functional cast also holds the
// reference to the type it names.
std::vector<CXCursor> expressions_of(CXCursor cursor) {
    std::vector<CXCursor> found;
    for (const CXCursor child : children_of(cursor)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            found.push_back(child);
        }
    }
    return found;
}

// Whether `operand` is an object of a standard exception class built from one
// string literal, as `std::invalid_argument("negative")` is.
bool standard_exception_from_literal(CXCursor operand) {
    const CXCursor declaration = clang_getTypeDeclaration(clang_getCanonicalType(clang_getCursorType(operand)));
    if (clang_Cursor_isNull(declaration) != 0 || !in_std(declaration) ||
        std::ranges::find(kStandardExceptions, take(clang_getCursorSpelling(declaration))) ==
            kStandardExceptions.end()) {
        return false;
    }
    CXCursor current = strip_parens(operand);
    for (unsigned depth = 0; depth < 8; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(current);
        if (kind == CXCursor_StringLiteral) {
            return true;
        }
        if (kind != CXCursor_CXXFunctionalCastExpr && kind != CXCursor_CallExpr && kind != CXCursor_UnexposedExpr) {
            return false;
        }
        const std::vector<CXCursor> inner = expressions_of(current);
        if (inner.size() != 1) {
            return false;
        }
        current = strip_parens(inner.front());
    }
    return false;
}

} // namespace

// `throw e;`: this path ends by an exception. Nothing after it is lowered,
// because nothing after it runs. The contract's postcondition describes normal
// return only, so it is not owed here (SPEC.md 33); evaluating the thrown
// value is, which is why a modeled value is kept as the operand. The value is
// evaluated before the exception leaves the scope of any local, so where a
// local whose destructor this body runs is alive, a `try` block is open, or the
// object under construction holds parts it destroys, it is bound first, and
// each such destructor then runs as the exception leaves, into a handler that
// catches it (Annex K.1, K.2, K.3, SPEC.md CLASS-004). A rethrow
// `throw;` in a handler throws again the exception that handler caught.
std::optional<Expr> BodyLowering::lower_throw(CXCursor thrown, const Continuation& next, const Locals& locals,
                                              unsigned depth) {
    const std::vector<CXCursor> operand = expressions_of(thrown);
    if (operand.empty()) {
        const Thrown* again = rethrown(&next);
        if (again == nullptr) {
            return reject("a rethrow 'throw;' is not modeled outside a handler: there it rethrows the exception a "
                          "caller's handler is handling, or ends the program through std::terminate if none is");
        }
        const Thrown copy = *again;
        return unwind(locals, thrown, &next, copy, depth);
    }
    if (operand.size() != 1) {
        return reject("the operand of this 'throw' could not be resolved");
    }
    ExceptionalExit exit;
    if (!standard_exception_from_literal(operand.front())) {
        Expr value = build_expression(operand.front(), signature, locals, 0);
        if (const auto* unsupported = std::get_if<Unsupported>(&value.node)) {
            return reject("the value this 'throw' throws is not modeled: " + unsupported->reason);
        }
        exit.operands.push_back(std::move(value));
    }
    if (excepting(next, locals) || unwound_refusal.has_value()) {
        Thrown object;
        object.type = clang_getCursorType(operand.front());
        if (exit.operands.empty()) {
            return unwind(locals, thrown, &next, object, depth);
        }
        const std::uint32_t version = next_version++;
        Expr read;
        read.type = exit.operands.front().type;
        read.location = exit.operands.front().location;
        read.node = PlaceRef{version, anonymous_place("the thrown value")};
        object.value.push_back(std::move(read));
        std::optional<Expr> unwound = unwind(locals, thrown, &next, object, depth);
        if (!unwound) {
            return std::nullopt;
        }
        return bind(version, anonymous_place("the thrown value"), std::move(exit.operands.front()), std::move(*unwound),
                    thrown);
    }
    Expr ended;
    ended.type = result_type;
    ended.location = presumed_location(clang_getCursorLocation(thrown));
    ended.node = std::move(exit);
    return ended;
}

} // namespace cppl::clangbridge::detail
