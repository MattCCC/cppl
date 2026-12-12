#include "library_functions.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "expressions.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// `std::clamp` in a verified body (SPEC.md STDOBL-043). Nothing of the
// library's implementation is unfolded or verified: the call is a trusted
// summary of the value [alg.clamp] states, and its precondition is owed where
// the call is evaluated (TRUST.md TCB-LIB-015).
namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::take;

namespace {

// Whether `declaration` is declared in the translation unit's namespace
// `std`, inline namespaces and linkage specifications being transparent.
bool in_std(CXCursor declaration) {
    CXCursor parent = bridge::enclosing_scope(declaration);
    while (clang_getCursorKind(parent) == CXCursor_Namespace && clang_Cursor_isInlineNamespace(parent) != 0) {
        parent = bridge::enclosing_scope(parent);
    }
    return clang_getCursorKind(parent) == CXCursor_Namespace && take(clang_getCursorSpelling(parent)) == "std" &&
           clang_getCursorKind(bridge::enclosing_scope(parent)) == CXCursor_TranslationUnit;
}

// The integer types a clamp is modeled over: every standard integer type but
// `bool` and the character types of a stated encoding.
bool clamped_integer(CXType type) {
    switch (clang_getCanonicalType(type).kind) {
        case CXType_Char_U:
        case CXType_UChar:
        case CXType_UShort:
        case CXType_UInt:
        case CXType_ULong:
        case CXType_ULongLong:
        case CXType_Char_S:
        case CXType_SChar:
        case CXType_Short:
        case CXType_Int:
        case CXType_Long:
        case CXType_LongLong:
            return true;
        default:
            return false;
    }
}

} // namespace

std::optional<ClampCall> clamp_call(CXCursor cursor) {
    constexpr int kArguments = 3;
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr || clang_Cursor_getNumArguments(cursor) != kArguments) {
        return std::nullopt;
    }
    const CXCursor callee = clang_getCursorReferenced(cursor);
    if (clang_getCursorKind(callee) != CXCursor_FunctionDecl || clang_Cursor_getNumArguments(callee) != kArguments ||
        clang_Cursor_getNumTemplateArguments(callee) != 1 ||
        clang_Cursor_getTemplateArgumentKind(callee, 0) != CXTemplateArgumentKind_Type) {
        return std::nullopt;
    }
    const CXCursor primary = clang_getSpecializedCursorTemplate(callee);
    if (clang_Cursor_isNull(primary) != 0 || clang_getCursorKind(primary) != CXCursor_FunctionTemplate ||
        take(clang_getCursorSpelling(primary)) != "clamp" || !in_std(clang_getCanonicalCursor(primary))) {
        return std::nullopt;
    }
    const CXType type = clang_getCanonicalType(clang_Cursor_getTemplateArgumentType(callee, 0));
    if (!clamped_integer(type)) {
        return std::nullopt;
    }
    ClampCall call;
    for (unsigned index = 0; index < call.arguments.size(); ++index) {
        call.arguments[index] = clang_Cursor_getArgument(cursor, index);
    }
    call.type = type;
    return call;
}

Expr clamp_expression(const ClampCall& call, CXCursor cursor, const Signature& signature, const Locals& locals,
                      unsigned depth) {
    if (signature.clause) {
        return unsupported_expression(cursor, "'std::clamp' owes '!(hi < lo)' where it is evaluated, which a "
                                              "contract clause is not; state the bounds it needs instead "
                                              "(SPEC.md STDOBL-043)");
    }
    const Type type = convert_type(call.type);
    std::vector<Expr> arguments;
    arguments.reserve(call.arguments.size());
    for (const CXCursor argument : call.arguments) {
        Expr value = build_expression(argument, signature, locals, depth + 1);
        if (std::holds_alternative<Unsupported>(value.node)) {
            return value;
        }
        if (!bridge::same_modeled_value(value.type, type)) {
            return unsupported_expression(argument, "an argument of 'std::clamp' is not a value of '" + type.spelling +
                                                        "', the type it is clamped at");
        }
        arguments.push_back(std::move(value));
    }
    Call node;
    node.callee_usr = "cppl-library:std::clamp::clamp#" + take(clang_getTypeSpelling(call.type));
    node.callee_name = "std::clamp";
    node.arguments = std::move(arguments);
    node.library = source::LibraryCall{source::RepresentationKind::Clamp, source::LibraryOperation::Clamp, 0};
    Expr expression;
    expression.type = type;
    expression.location = presumed_location(clang_getCursorLocation(cursor));
    expression.node = std::move(node);
    return expression;
}

} // namespace cppl::clangbridge::detail
