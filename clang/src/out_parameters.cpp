#include "out_parameters.hpp"

#include "closures.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "statements.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <vector>

// Which reference parameters a function assigns for its caller (SPEC.md
// VERIFIED-041, VERIFIED-033, DEFINEDBEHAVIOR-010). A caller may hand such a
// parameter a local declared without an initializer and read the local after
// the call only where the callee assigns the parameter on every path by which
// it returns and never reads the value it was handed. This reads that from the
// definition's statements, as a constructor's initialized members are read
// from its definition (TRUST.md TCB-OBJ-011): whatever it cannot follow, it
// leaves out. It decides only which parameters the callee's lowering enters
// holding no value and owes assigned at each return; that every read of one
// follows an assignment, and that every return finds it assigned, is an
// obligation the kernel checks of the callee's body, so a summary wrong here
// leaves the callee unproven rather than its callers misled (TRUST.md
// TCB-EFFECT-007).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;

namespace {

bool refers_to(CXCursor node, CXCursor declaration) {
    const CXCursorKind kind = clang_getCursorKind(node);
    return (kind == CXCursor_DeclRefExpr || kind == CXCursor_VariableRef) &&
           clang_equalCursors(clang_getCursorReferenced(node), declaration) != 0;
}

// Whether `cursor`, or anything inside it, names `declaration`: a use, a
// capture, or an unevaluated operand, each taken as a use.
bool names(CXCursor cursor, CXCursor declaration) {
    if (refers_to(cursor, declaration)) {
        return true;
    }
    struct Search {
        CXCursor declaration = clang_getNullCursor();
        bool found = false;
    } search{declaration};
    clang_visitChildren(
        cursor,
        [](CXCursor child, CXCursor parent, CXClientData data) {
            auto& found = *static_cast<Search*>(data);
            if (refers_to(child, found.declaration) ||
                refers_to(strip_parens(capture_initializer(child, parent)), found.declaration)) {
                found.found = true;
                return CXChildVisit_Break;
            }
            return CXChildVisit_Recurse;
        },
        &search);
    return search.found;
}

// Whether `cursor` holds a statement of a kind in `kinds`.
bool holds(CXCursor cursor, const std::vector<CXCursorKind>& kinds) {
    struct Search {
        const std::vector<CXCursorKind>* kinds = nullptr;
        bool found = false;
    } search{&kinds};
    clang_visitChildren(
        cursor,
        [](CXCursor child, CXCursor, CXClientData data) {
            auto& found = *static_cast<Search*>(data);
            for (const CXCursorKind kind : *found.kinds) {
                if (clang_getCursorKind(child) == kind) {
                    found.found = true;
                    return CXChildVisit_Break;
                }
            }
            return CXChildVisit_Recurse;
        },
        &search);
    return search.found;
}

// A parameter a caller may hand an unassigned local: a non-`const`,
// non-volatile lvalue reference to an integer, `bool` or enumeration spelled
// without an alias. An alias may be a refinement, whose predicate the value
// handed in would owe on entry.
bool assignable(CXCursor parameter) {
    const CXType declared = clang_getCursorType(parameter);
    if (declared.kind != CXType_LValueReference) {
        return false;
    }
    const CXType referee = clang_getPointeeType(declared);
    if (clang_isConstQualifiedType(referee) != 0 || clang_isVolatileQualifiedType(referee) != 0) {
        return false;
    }
    const CXTypeKind kind = clang_getCanonicalType(referee).kind;
    if ((kind < CXType_Bool || kind > CXType_Int128) && kind != CXType_Enum) {
        return false;
    }
    const CXCursorKind named = clang_getCursorKind(clang_getTypeDeclaration(referee));
    return named == CXCursor_NoDeclFound || named == CXCursor_EnumDecl;
}

// What a statement leaves of one parameter: whether it is followed, whether
// the parameter is assigned where control leaves the statement normally, and
// whether control may leave it normally at all.
struct Flow {
    bool followed = true;
    bool assigned = false;
    bool falls = true;
};

constexpr Flow kRefused{false, false, true};

class Summary {
  public:
    Summary(CXCursor parameter, const std::string& prefix) : parameter_(parameter), prefix_(&prefix) {}

    Flow sequence(const std::vector<CXCursor>& statements, bool assigned, unsigned depth) const {
        Flow flow{true, assigned, true};
        for (const CXCursor statement : statements) {
            const Flow next = this->statement(statement, flow.assigned, depth + 1);
            if (!next.followed) {
                return kRefused;
            }
            flow.assigned = next.assigned;
            // What follows is reached by no path: the body holds no label.
            if (!next.falls) {
                flow.falls = false;
                return flow;
            }
        }
        return flow;
    }

  private:
    Flow statement(CXCursor statement, bool assigned, unsigned depth) const {
        if (depth > kMaxExpressionDepth) {
            return kRefused;
        }
        const CXCursorKind kind = clang_getCursorKind(statement);
        // Once assigned, the parameter is the caller's object holding a value,
        // whatever the body then does with it.
        if (assigned) {
            return Flow{true, true, kind != CXCursor_ReturnStmt};
        }
        // An unsafe block's writes leave nothing assigned the lowering knows
        // of (TRUST.md TCB-UNSAFE-002), so one is followed only where it
        // never names the parameter.
        if (unsafe_marker_of(statement, *prefix_).has_value()) {
            return names(statement, parameter_) ? kRefused : Flow{};
        }
        if (kind == CXCursor_CompoundStmt) {
            return sequence(children_of(statement), false, depth);
        }
        if (kind == CXCursor_NullStmt) {
            return Flow{};
        }
        if (kind == CXCursor_IfStmt) {
            return selection(statement, depth);
        }
        // A loop or a switch that never names the parameter and never returns
        // leaves it as it found it, however often it runs; any other is not
        // followed.
        if (kind == CXCursor_WhileStmt || kind == CXCursor_DoStmt || kind == CXCursor_ForStmt ||
            kind == CXCursor_CXXForRangeStmt || kind == CXCursor_SwitchStmt) {
            if (names(statement, parameter_) || holds(statement, {CXCursor_ReturnStmt})) {
                return kRefused;
            }
            return Flow{};
        }
        if (kind == CXCursor_DeclStmt) {
            return names(statement, parameter_) ? kRefused : Flow{};
        }
        if (clang_isExpression(kind) == 0) {
            return kRefused;
        }
        // `p = e` assigns the whole parameter, after `e` is evaluated, so `e`
        // may not name it.
        const CXCursor expression = strip_parens(statement);
        if (clang_getCursorKind(expression) == CXCursor_BinaryOperator &&
            clang_getCursorBinaryOperatorKind(expression) == CXBinaryOperator_Assign) {
            const std::vector<CXCursor> operands = children_of(expression);
            if (operands.size() == 2) {
                const CXCursor target = strip_parens(operands[0]);
                if (clang_getCursorKind(target) == CXCursor_DeclRefExpr &&
                    clang_equalCursors(clang_getCursorReferenced(target), parameter_) != 0) {
                    return names(operands[1], parameter_) ? kRefused : Flow{true, true, true};
                }
            }
        }
        if (names(statement, parameter_)) {
            return kRefused;
        }
        // A throw leaves by no return, owing nothing of the parameter.
        return Flow{true, false, clang_getCursorKind(expression) != CXCursor_CXXThrowExpr};
    }

    // An `if`: its head may not name the parameter, which is assigned after
    // the statement where every branch control leaves normally assigns it.
    Flow selection(CXCursor statement, unsigned depth) const {
        const std::optional<SelectionHead> head = selection_head(statement);
        if (!head.has_value() || head->immediate) {
            return kRefused;
        }
        const std::vector<CXCursor> parts = children_of(statement);
        std::size_t inside = 0;
        while (inside < parts.size() && before(start_of(parts[inside]), head->file, head->close)) {
            if (names(parts[inside], parameter_)) {
                return kRefused;
            }
            ++inside;
        }
        const std::size_t branches = parts.size() - inside;
        if (inside == 0 || (branches != 1 && branches != 2)) {
            return kRefused;
        }
        const Flow taken = this->statement(parts[inside], false, depth + 1);
        const Flow other = branches == 2 ? this->statement(parts[inside + 1], false, depth + 1) : Flow{};
        if (!taken.followed || !other.followed) {
            return kRefused;
        }
        if (taken.falls && other.falls) {
            return Flow{true, taken.assigned && other.assigned, true};
        }
        if (taken.falls || other.falls) {
            return Flow{true, taken.falls ? taken.assigned : other.assigned, true};
        }
        return Flow{true, true, false};
    }

    CXCursor parameter_;
    const std::string* prefix_;
};

} // namespace

std::vector<bool> assigned_parameters(CXCursor definition, const std::string& prefix) {
    const std::vector<CXCursor> parameters = parameters_of(definition);
    std::vector<bool> assigned(parameters.size(), false);
    if (clang_getCursorKind(definition) != CXCursor_FunctionDecl || clang_isCursorDefinition(definition) == 0 ||
        clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)) == 0) {
        return assigned;
    }
    std::optional<CXCursor> body;
    for (const CXCursor child : children_of(definition)) {
        if (clang_getCursorKind(child) == CXCursor_CompoundStmt) {
            body = child;
        }
    }
    // A jump, a label, a handler or assembly is a path this does not follow.
    if (!body.has_value() || holds(*body, {CXCursor_GotoStmt, CXCursor_IndirectGotoStmt, CXCursor_LabelStmt,
                                           CXCursor_CXXTryStmt, CXCursor_AsmStmt, CXCursor_MSAsmStmt})) {
        return assigned;
    }
    for (std::size_t index = 0; index < parameters.size(); ++index) {
        if (!assignable(parameters[index])) {
            continue;
        }
        const Flow flow = Summary(parameters[index], prefix).sequence(children_of(*body), false, 0);
        // Falling off the end of the body is a return, which must find it
        // assigned as well.
        assigned[index] = flow.followed && (flow.assigned || !flow.falls);
    }
    return assigned;
}

bool assigns_handed(CXCursor call, CXCursor callee, std::size_t index, CXCursor local,
                    const std::vector<std::size_t>* verified, const std::string& prefix) {
    if (verified == nullptr || !std::ranges::contains(*verified, physical_offset(clang_getCanonicalCursor(callee)))) {
        return false;
    }
    const CXCursor definition = clang_getCursorDefinition(callee);
    if (clang_Cursor_isNull(definition) != 0) {
        return false;
    }
    const std::vector<bool> assigned = assigned_parameters(definition, prefix);
    if (index >= assigned.size() || !assigned[index]) {
        return false;
    }
    if (clang_Cursor_isVariadic(callee) != 0) {
        return false;
    }
    const int arguments = clang_Cursor_getNumArguments(call);
    for (int other = 0; other < arguments; ++other) {
        if (static_cast<std::size_t>(other) != index &&
            names(clang_Cursor_getArgument(call, static_cast<unsigned>(other)), local)) {
            return false;
        }
    }
    return true;
}

} // namespace cppl::clangbridge::detail
