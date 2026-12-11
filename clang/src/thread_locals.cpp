#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "domains.hpp"
#include "lowering.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "types.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// A function-local `thread_local` variable in a verified body (SPEC.md E.20,
// CONCUR-002, CONSTRUCT-107). Each thread has its own instance ([basic.stc.thread]),
// and only the function that declares it can name it. Where its address never
// leaves the body and the body runs no code but its own, nothing but this body,
// run by this thread, reaches the instance while the body runs: no other thread
// holds it, and nothing re-enters the function before it returns. What an
// earlier call left in it is not followed, so where it is declared it holds an
// arbitrary value of its type, on every pass, and nothing about it survives
// from one call to the next.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

// What in the body could run code other than the body's own before it
// returns, the function itself again among it: a call of any kind, a lambda,
// `new` or `delete`, a `throw`, a value or local of class type, whose
// construction, copy and destruction are calls, a local array, or a class
// declared in the body, whose member functions could name the variable.
std::optional<std::string> reentry_in(CXCursor cursor, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return "nests deeper than the bridge reads";
    }
    const CXCursorKind kind = clang_getCursorKind(cursor);
    switch (kind) {
        case CXCursor_CallExpr:
            return "makes a call";
        case CXCursor_LambdaExpr:
            return "has a lambda";
        case CXCursor_CXXNewExpr:
        case CXCursor_CXXDeleteExpr:
            return "allocates or deallocates";
        case CXCursor_CXXThrowExpr:
            return "throws";
        case CXCursor_StructDecl:
        case CXCursor_ClassDecl:
        case CXCursor_UnionDecl:
        case CXCursor_ClassTemplate:
            return "declares a class";
        default:
            break;
    }
    const CXTypeKind type = clang_getCanonicalType(clang_getCursorType(cursor)).kind;
    if ((clang_isExpression(kind) != 0 || kind == CXCursor_VarDecl) && type == CXType_Record) {
        return "uses a value of class type";
    }
    if (kind == CXCursor_VarDecl && (type == CXType_ConstantArray || type == CXType_IncompleteArray ||
                                     type == CXType_VariableArray || type == CXType_DependentSizedArray)) {
        return "declares a local array";
    }
    for (const CXCursor child : children_of(cursor)) {
        if (std::optional<std::string> found = reentry_in(child, depth + 1)) {
            return found;
        }
    }
    return std::nullopt;
}

// Whether the name of `variable`, an operand of `parent` at `position`, is
// there read, assigned or updated: under the conversion that loads its value,
// whose type is the variable's own without its qualifiers, as the left operand
// of an assignment or compound assignment, or as the operand of `++` or `--`.
bool accessed(CXCursor parent, std::size_t position, CXCursor variable) {
    const CXCursorKind kind = clang_getCursorKind(parent);
    if (is_wrapper(parent, children_of(parent))) {
        const CXType loaded = clang_getCursorType(parent);
        const CXType own = clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorType(variable)));
        return clang_isConstQualifiedType(loaded) == 0 && clang_isVolatileQualifiedType(loaded) == 0 &&
               clang_equalTypes(clang_getCanonicalType(loaded), own) != 0;
    }
    if ((kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(parent) == CXBinaryOperator_Assign) ||
        kind == CXCursor_CompoundAssignOperator) {
        return position == 0;
    }
    if (kind != CXCursor_UnaryOperator) {
        return false;
    }
    const CXUnaryOperatorKind op = clang_getCursorUnaryOperatorKind(parent);
    return op == CXUnaryOperator_PreInc || op == CXUnaryOperator_PostInc || op == CXUnaryOperator_PreDec ||
           op == CXUnaryOperator_PostDec;
}

// Whether `variable` is named under `cursor` other than to read, assign or
// update it: its address taken, a reference bound to it, or it
// handed on as an object. `parent` is the nearest node around `cursor` that is
// not a parenthesis, and `position` where among its operands `cursor` stands.
bool escapes(CXCursor cursor, CXCursor parent, std::size_t position, CXCursor variable, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_DeclRefExpr && clang_equalCursors(clang_getCursorReferenced(cursor), variable) != 0) {
        return !accessed(parent, position, variable);
    }
    const std::vector<CXCursor> children = children_of(cursor);
    const bool parenthesis = kind == CXCursor_ParenExpr && children.size() == 1;
    for (std::size_t index = 0; index < children.size(); ++index) {
        if (parenthesis ? escapes(children[index], parent, position, variable, depth + 1)
                        : escapes(children[index], cursor, index, variable, depth + 1)) {
            return true;
        }
    }
    return false;
}

CXCursor body_of_function(CXCursor function) {
    for (const CXCursor child : children_of(function)) {
        if (clang_getCursorKind(child) == CXCursor_CompoundStmt) {
            return child;
        }
    }
    return clang_getNullCursor();
}

} // namespace

std::optional<Expr> BodyLowering::lower_thread_local(CXCursor declaration, const std::string& name,
                                                     const std::vector<CXCursor>& declared, std::size_t index,
                                                     const Continuation& next, const Locals& locals, unsigned depth) {
    const std::string local = "thread-local '" + name + "'";
    if (!executable_state) {
        return reject(local + " is declared in a clause or a 'pure' function's definition, which are read as "
                              "specifications: it is state that outlives the call (SPEC.md PURE-002, "
                              "CONSTRUCT-107)");
    }
    if (!inlines.empty()) {
        return reject(local + " is declared in a lambda's body, which is not modeled (SPEC.md CONSTRUCT-107)");
    }
    const CXType written = clang_getCursorType(declaration);
    const CXTypeKind canonical = clang_getCanonicalType(written).kind;
    if (((canonical < CXType_Bool || canonical > CXType_Int128) && canonical != CXType_Enum) ||
        clang_isVolatileQualifiedType(written) != 0) {
        return reject(local + " has type '" + take(clang_getTypeSpelling(written)) +
                      "'; a thread-local variable is modeled for an integer, 'bool' or an enumeration only, not "
                      "'volatile' (SPEC.md CONSTRUCT-107)");
    }
    // None zero-initializes it; a checked one initializes it before anything
    // reads it, so nothing runs, or throws, where it is declared
    // ([basic.start.static]).
    if (clang_Cursor_isNull(clang_Cursor_getVarDeclInitializer(declaration)) == 0 &&
        !initializer_is_checked(declaration)) {
        return reject(local + " has an initializer that is neither 'constexpr' nor a literal: C++ may initialize "
                              "it where it is first declared in each thread, running code there, which is not "
                              "modeled (SPEC.md CONSTRUCT-107)");
    }
    const CXCursor body = body_of_function(function);
    if (clang_Cursor_isNull(body) != 0) {
        return reject(local + " is declared in a body this implementation could not read");
    }
    // Where the body could run the function again, a later pass would change
    // the instance this one reads, which is not followed (SPEC.md E.20).
    if (const std::optional<std::string> reentry = reentry_in(body, 0)) {
        return reject(local + " is declared in a body that " + *reentry +
                      ", which could run this function again before it returns and change the instance; a "
                      "thread-local variable is modeled only in a body that runs no code but its own (SPEC.md E.20, "
                      "CONCUR-002, CONSTRUCT-107)");
    }
    // An address or a reference could hand the instance to another thread.
    if (escapes(body, body, 0, declaration, 0)) {
        return reject(local + " is named other than to read, assign or update its value: its address or a "
                              "reference to it could reach another thread, which is not modeled (SPEC.md E.20, "
                              "CONCUR-002, CONSTRUCT-107)");
    }
    Type type = convert_type(written, 0, ReferenceModel::Opaque, refinements, DestructorModel::Refused);
    if ((type.kind != TypeKind::Int && type.kind != TypeKind::Bool) ||
        (type.representation.kind != source::RepresentationKind::None &&
         type.representation.kind != source::RepresentationKind::ScopedEnum)) {
        return reject(local + " has type '" + type.spelling + "', which is not modeled");
    }
    if (refinements != nullptr) {
        auto resolved = refinements_of(declaration, written, *refinements);
        if (!resolved) {
            return reject(resolved.error().message);
        }
        if (!resolved->empty()) {
            return reject(local + " has a refined type, whose predicate the value an earlier call left need not "
                                  "satisfy, which is not modeled (SPEC.md CONSTRUCT-107)");
        }
    }
    // Whatever an earlier call on this thread left: an arbitrary value.
    Locals declaring = locals;
    const std::size_t entry = declaring.size();
    declaring.push_back(Local{.declaration = declaration, .version = next_version++, .type = type, .spelling = name});
    std::optional<Expr> rest = lower_declaration(declared, index + 1, next, declaring, depth);
    if (!rest) {
        return std::nullopt;
    }
    return unknown(declaring, entry, std::move(*rest), declaration);
}

} // namespace cppl::clangbridge::detail
