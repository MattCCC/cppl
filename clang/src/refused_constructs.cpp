#include "refused_constructs.hpp"

#include "places.hpp"

#include <clang-c/CXSourceLocation.h>
#include <clang-c/CXString.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <vector>

// The names of the constructs no verified body may use (SPEC.md Annex X, RFC
// 0022). Each is refused where the lowering meets it, whatever this says; what
// is decided here is only that the refusal names what the author wrote, its
// line and its rule, not the type or the node Clang gives it.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

namespace {

// How deep a coroutine's body is searched for the keyword that makes it one.
constexpr unsigned kMaxSearchDepth = 256;

std::string line_of(CXCursor cursor) {
    return std::to_string(presumed_location(clang_getCursorLocation(cursor)).line);
}

std::vector<std::string> tokens_of(CXCursor cursor) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(cursor);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(cursor), &tokens, &count);
    std::vector<std::string> spelled;
    spelled.reserve(count);
    for (unsigned index = 0; index < count; ++index) {
        spelled.push_back(take(clang_getTokenSpelling(unit, tokens[index])));
    }
    clang_disposeTokens(unit, tokens, count);
    return spelled;
}

// Whether a new expression is written with placement arguments: `new (p) T`,
// where `new (T)(x)` and `new (T)` hold the type in the parentheses.
bool has_placement(CXCursor expression) {
    const std::vector<std::string> tokens = tokens_of(expression);
    std::size_t at = !tokens.empty() && tokens.front() == "::" ? 2 : 1;
    if (at >= tokens.size() || tokens[at] != "(") {
        return false;
    }
    std::size_t depth = 0;
    for (; at < tokens.size(); ++at) {
        if (tokens[at] == "(") {
            ++depth;
        } else if (tokens[at] == ")" && --depth == 0) {
            break;
        }
    }
    return at + 1 < tokens.size() && tokens[at + 1] != "(" && tokens[at + 1] != "{" && tokens[at + 1] != ")";
}

// The type `type` refers or points to, when it is a function's.
bool designates_function(CXType type) {
    CXType canonical = clang_getCanonicalType(type);
    while (canonical.kind == CXType_Pointer || canonical.kind == CXType_LValueReference ||
           canonical.kind == CXType_RValueReference) {
        canonical = clang_getCanonicalType(clang_getPointeeType(canonical));
    }
    return canonical.kind == CXType_FunctionProto || canonical.kind == CXType_FunctionNoProto;
}

// The first `co_await`, `co_yield` or `co_return` of the body at `cursor`, in
// source order. libclang has no cursor kind for any of them, so each is known
// by the keyword it begins with. A lambda's own body is another function's.
std::optional<std::string> suspension_in(CXCursor cursor, unsigned depth) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (depth > kMaxSearchDepth || kind == CXCursor_LambdaExpr) {
        return std::nullopt;
    }
    if (kind == CXCursor_UnexposedExpr || kind == CXCursor_UnexposedStmt) {
        CXTranslationUnit unit = clang_Cursor_getTranslationUnit(cursor);
        std::string keyword;
        if (CXToken* token = clang_getToken(unit, clang_getRangeStart(clang_getCursorExtent(cursor)));
            token != nullptr) {
            keyword = take(clang_getTokenSpelling(unit, *token));
            clang_disposeTokens(unit, token, 1);
        }
        const std::string at = "the '" + keyword + "' at line " + line_of(cursor);
        if (keyword == "co_await") {
            return at +
                   " suspends it, and what runs before it resumes is not modeled (SPEC.md CONSTRUCT-082, EXPR-030)";
        }
        if (keyword == "co_yield") {
            return at + " hands a value to its promise and suspends it, and what runs before it resumes is not "
                        "modeled (SPEC.md CONSTRUCT-083, EXPR-030)";
        }
        if (keyword == "co_return") {
            return at + " completes it through its promise, which is not modeled (SPEC.md CONSTRUCT-084, EXPR-030)";
        }
    }
    for (const CXCursor child : children_of(cursor)) {
        if (std::optional<std::string> found = suspension_in(child, depth + 1)) {
            return found;
        }
    }
    return std::nullopt;
}

} // namespace

// SPEC: CONSTRUCT-104. No instructions, jumps, outputs or clobbers. Check
// the single empty literal too, since CXString cannot distinguish an empty
// template from a nonempty one beginning with a null byte.
std::optional<CXCursor> empty_assembly_input(CXCursor statement) {
    if (clang_getCursorKind(statement) != CXCursor_GCCAsmStmt || !clang_Cursor_isGCCAssemblyVolatile(statement) ||
        clang_Cursor_isGCCAssemblyHasGoto(statement) || clang_Cursor_getGCCAssemblyNumOutputs(statement) != 0 ||
        clang_Cursor_getGCCAssemblyNumInputs(statement) != 1 || clang_Cursor_getGCCAssemblyNumClobbers(statement) != 0)
        return std::nullopt;
    const auto tokens = tokens_of(statement);
    if (tokens.size() < 5 || tokens[0] != "asm" || tokens[1] != "volatile" || tokens[2] != "(" || tokens[3] != "\"\"" ||
        (tokens[4] != ":" && tokens[4] != "::") || !take(clang_Cursor_getGCCAssemblyTemplate(statement)).empty())
        return std::nullopt;
    CXString constraint{};
    CXCursor input = clang_getNullCursor();
    if (!clang_Cursor_getGCCAssemblyInput(statement, 0, &constraint, &input))
        return std::nullopt;
    const auto type = clang_getCanonicalType(clang_getCursorType(input));
    if (take(constraint) != "r" || type.kind < CXType_Bool || type.kind > CXType_Int128)
        return std::nullopt;
    return input;
}

std::optional<std::string> refused_construct(CXCursor cursor) {
    const std::string at = " at line " + line_of(cursor);
    switch (clang_getCursorKind(cursor)) {
        case CXCursor_CXXNewExpr:
            if (has_placement(cursor)) {
                return "a placement new expression" + at +
                       ", which begins an object's lifetime in storage its arguments designate, and that is not "
                       "modeled (SPEC.md CONSTRUCT-077, EXPR-026)";
            }
            return "a new expression" + at +
                   ", which allocates the object it creates, and dynamic allocation is not modeled (SPEC.md "
                   "CONSTRUCT-075, EXPR-026)";
        case CXCursor_CXXDeleteExpr:
            return "a delete expression" + at +
                   ", which destroys and deallocates an object, and dynamic allocation is not modeled (SPEC.md "
                   "CONSTRUCT-076, EXPR-027)";
        case CXCursor_GCCAsmStmt:
        case CXCursor_MSAsmStmt:
            return "inline assembly" + at + ", whose effects nothing states (SPEC.md CONSTRUCT-104)";
        case CXCursor_StringLiteral:
            return "a string literal" + at +
                   ", whose array of characters is not modeled as storage (SPEC.md CONSTRUCT-004)";
        case CXCursor_UnaryOperator:
            if (clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_AddrOf) {
                return "the address-of operator '&'" + at +
                       ", and a pointer it forms is not modeled as a value (SPEC.md CONSTRUCT-022)";
            }
            return std::nullopt;
        default:
            return std::nullopt;
    }
}

std::string unmodeled_local(CXCursor declaration, const std::string& name, const std::string& type) {
    std::string refused = "local '" + name + "' has type '" + type + "', which is not modeled";
    const CXType declared = clang_getCursorType(declaration);
    const bool function = designates_function(declared);
    if (clang_getCanonicalType(declared).kind != CXType_Pointer && !function) {
        return refused;
    }
    const CXCursor initializer = clang_Cursor_getVarDeclInitializer(declaration);
    if (clang_Cursor_isNull(initializer) == 0) {
        const CXCursor formed = strip_parens(initializer);
        const std::string at = " at line " + line_of(formed);
        if (function && designates_function(clang_getCursorType(formed))) {
            return refused + ": it is initialized by a function-to-pointer conversion" + at +
                   ", and which function a pointer designates is a value, not a declaration (SPEC.md CONSTRUCT-013, "
                   "CONSTRUCT-060)";
        }
        if (const std::optional<std::string> construct = refused_construct(formed)) {
            return refused + ": it is initialized by " + *construct;
        }
        const CXTypeKind from = clang_getCanonicalType(clang_getCursorType(formed)).kind;
        if (from == CXType_ConstantArray || from == CXType_IncompleteArray) {
            return refused + ": it is initialized by an array-to-pointer conversion" + at +
                   ", and the pointer to the array's first element is not modeled as a value (SPEC.md CONSTRUCT-012)";
        }
    }
    return refused + ": a pointer variable designates whatever storage its value selects (SPEC.md CONSTRUCT-110)";
}

std::string unresolved_call(CXCursor call) {
    const CXCursor named = clang_getCursorReferenced(call);
    const std::vector<CXCursor> children = children_of(call);
    const bool unnamed = clang_Cursor_isNull(named) != 0;
    const bool pointer =
        unnamed ? !children.empty() && designates_function(clang_getCursorType(children.front()))
                : (clang_getCursorKind(named) == CXCursor_VarDecl || clang_getCursorKind(named) == CXCursor_ParmDecl ||
                   clang_getCursorKind(named) == CXCursor_FieldDecl) &&
                      designates_function(clang_getCursorType(named));
    if (pointer) {
        return "a function pointer call at line " + line_of(call) +
               " is not modeled: which function it runs is a value, not a declaration, so no contract states what it "
               "does (SPEC.md CONSTRUCT-060)";
    }
    return "call does not resolve to an ordinary function";
}

std::optional<std::string> coroutine_body(const std::vector<CXCursor>& members) {
    for (const CXCursor member : members) {
        if (clang_getCursorKind(member) != CXCursor_UnexposedStmt) {
            continue;
        }
        if (std::optional<std::string> found = suspension_in(member, 0)) {
            return "it is a coroutine: " + *found;
        }
    }
    return std::nullopt;
}

} // namespace cppl::clangbridge::detail
