#include "access.hpp"
#include "closures.hpp"
#include "continuation.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "domains.hpp"
#include "lowering.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "types.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <ranges>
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
// construction, copy and destruction are calls, an unmodeled array, or a class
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
    const CXType canonical = clang_getCanonicalType(clang_getCursorType(cursor));
    const CXTypeKind type = canonical.kind;
    if ((clang_isExpression(kind) != 0 || kind == CXCursor_VarDecl) && type == CXType_Record) {
        return "uses a value of class type";
    }
    if (kind == CXCursor_VarDecl && (type == CXType_ConstantArray || type == CXType_IncompleteArray ||
                                     type == CXType_VariableArray || type == CXType_DependentSizedArray)) {
        // SPEC: CONCUR-002, MEM-006. Fixed arrays of integers have no
        // implicit constructor or destructor calls. Still visit every
        // initializer and apply the independent escape check to the body.
        const CXType element = clang_getArrayElementType(canonical);
        if (type != CXType_ConstantArray || element.kind < CXType_Bool || element.kind > CXType_Int128 ||
            clang_isVolatileQualifiedType(element) || clang_Cursor_hasAttrs(cursor))
            return "declares a local array";
    }
    for (const CXCursor child : children_of(cursor)) {
        if (std::optional<std::string> found = reentry_in(child, depth + 1)) {
            return found;
        }
    }
    return std::nullopt;
}

// A node around a name of the variable, and where among its operands the one
// holding the name stands.
struct Around {
    CXCursor node;
    std::size_t position = 0;
};

// Whether `wrapper` loads the value of `variable`: the implicit conversion
// Clang places around its name, of its own type without qualifiers. One that
// keeps it an object, `const` or `volatile` added, designates it; a canonical
// type keeps its qualifiers, so it is not that type.
bool loads(CXCursor wrapper, CXCursor variable) {
    const CXType own = clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorType(variable)));
    return clang_equalTypes(clang_getCanonicalType(clang_getCursorType(wrapper)), own) != 0;
}

// Whether the object a name of `variable` designates, under the nodes
// `around`, innermost last, stays where only this body reads and writes it:
// its value loaded, its old value taken by `++` or `--` after it, or its
// designation discarded as a statement; or it still designated, through
// parentheses, an assignment or compound assignment whose left operand it is
// and `++` or `--` before it, by a node around that keeps it so. Anything
// else, a reference bound or an address taken among it, could hand it on.
bool kept(const std::vector<Around>& around, CXCursor variable) {
    for (const Around& step : std::views::reverse(around)) {
        const CXCursor node = step.node;
        const CXCursorKind kind = clang_getCursorKind(node);
        if (kind == CXCursor_ParenExpr) {
            continue;
        }
        if (is_wrapper(node, children_of(node))) {
            return loads(node, variable);
        }
        // Clang's syntactic initializer list can omit the implicit load.
        // A built-in integer array stores values, never references.
        if (kind == CXCursor_InitListExpr) {
            const auto array = clang_getCanonicalType(clang_getCursorType(node));
            const auto element = clang_getArrayElementType(array);
            return array.kind == CXType_ConstantArray && element.kind >= CXType_Bool && element.kind <= CXType_Int128;
        }
        if ((kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(node) == CXBinaryOperator_Assign) ||
            kind == CXCursor_CompoundAssignOperator) {
            if (step.position != 0) {
                return false;
            }
            continue;
        }
        if (kind == CXCursor_UnaryOperator) {
            const CXUnaryOperatorKind op = clang_getCursorUnaryOperatorKind(node);
            if (op == CXUnaryOperator_PreInc || op == CXUnaryOperator_PreDec) {
                continue;
            }
            return op == CXUnaryOperator_PostInc || op == CXUnaryOperator_PostDec;
        }
        // A statement that evaluates an expression for its effects alone.
        return kind == CXCursor_CompoundStmt || kind == CXCursor_IfStmt || kind == CXCursor_WhileStmt ||
               kind == CXCursor_DoStmt || kind == CXCursor_ForStmt || kind == CXCursor_SwitchStmt ||
               kind == CXCursor_CaseStmt || kind == CXCursor_DefaultStmt || kind == CXCursor_LabelStmt;
    }
    return false;
}

// Whether `variable` is named under `cursor`, the nodes `around` it, other
// than to read, assign or update it: its address taken, a reference bound to
// it, or it handed on as an object.
bool escapes(CXCursor cursor, std::vector<Around>& around, CXCursor variable, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    if (clang_getCursorKind(cursor) == CXCursor_DeclRefExpr &&
        clang_equalCursors(clang_getCursorReferenced(cursor), variable) != 0) {
        return !kept(around, variable);
    }
    // A name only a type or a template argument mentions neither reads, assigns
    // nor updates the variable, so it is refused with the other uses.
    const std::vector<CXCursor> children = bridge::written_children_of(cursor);
    for (std::size_t index = 0; index < children.size(); ++index) {
        // An init-capture of a lambda may declare a reference, which the
        // closure keeps, bound to it.
        if (const CXCursor bound = capture_initializer(children[index], cursor);
            clang_Cursor_isNull(bound) == 0 &&
            source::aliases_storage(passing_of(clang_getCursorType(clang_getCursorReferenced(children[index]))))) {
            const std::optional<ResolvedAccess> access = resolve_access(bound);
            if (!access || clang_equalCursors(access->declaration, variable) != 0) {
                return true;
            }
        }
        around.push_back(Around{cursor, index});
        const bool escaped = escapes(children[index], around, variable, depth + 1);
        around.pop_back();
        if (escaped) {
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
    if (((canonical < CXType_Bool || canonical > CXType_Int128) && canonical != CXType_Enum &&
         convert_type(written).kind != TypeKind::Float) ||
        clang_isVolatileQualifiedType(written) != 0) {
        return reject(local + " has type '" + take(clang_getTypeSpelling(written)) +
                      "'; a thread-local variable is modeled for an integer, a floating value, 'bool' or an "
                      "enumeration only, not 'volatile' (SPEC.md CONSTRUCT-107)");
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
    std::vector<Around> around;
    if (escapes(body, around, declaration, 0)) {
        return reject(local + " is named other than to read, assign or update its value: its address or a "
                              "reference to it could reach another thread, which is not modeled (SPEC.md E.20, "
                              "CONCUR-002, CONSTRUCT-107)");
    }
    Type type = convert_type(written, 0, ReferenceModel::Opaque, refinements, DestructorModel::Refused);
    if (!scalar_type(type) || (type.representation.kind != source::RepresentationKind::None &&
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
