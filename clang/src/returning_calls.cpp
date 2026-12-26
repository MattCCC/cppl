#include "returning_calls.hpp"

#include "call_objects.hpp"
#include "closures.hpp"
#include "default_arguments.hpp"
#include "entry_values.hpp"
#include "implementation_entities.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::children_of;

namespace {

// Whether making and destroying an object of `type` runs no function.
bool runs_nothing(CXType type) {
    const CXType canonical = clang_getCanonicalType(type);
    return canonical.kind != CXType_Record || clang_isPODType(canonical) != 0;
}

class Returning {
  public:
    // Whether what follows `node`, an expression or a statement of a function's
    // body, is reached wherever `node` is. A node of any other kind may do what
    // this does not follow.
    bool goes_on(CXCursor node, unsigned depth) {
        if (depth > kMaxExpressionDepth) {
            return false;
        }
        const CXCursorKind kind = clang_getCursorKind(node);
        if (clang_isReference(kind) != 0 || clang_isAttribute(kind) != 0) {
            return true;
        }
        switch (kind) {
            case CXCursor_IntegerLiteral:
            case CXCursor_FloatingLiteral:
            case CXCursor_CharacterLiteral:
            case CXCursor_StringLiteral:
            case CXCursor_CXXBoolLiteralExpr:
            case CXCursor_CXXNullPtrLiteralExpr:
            case CXCursor_CXXThisExpr:
            case CXCursor_DeclRefExpr:
            case CXCursor_UnaryExpr: // `sizeof` and its like, which evaluate nothing
                return true;
            case CXCursor_CallExpr:
                return returns(node, depth);
            case CXCursor_VarDecl:
                return clang_Cursor_getStorageClass(node) == CX_SC_None && clang_getCursorTLSKind(node) == CXTLS_None &&
                       runs_nothing(clang_getCursorType(node)) && parts_go_on(node, depth);
            case CXCursor_ParenExpr:
            case CXCursor_UnexposedExpr:
            case CXCursor_MemberRefExpr:
            case CXCursor_ArraySubscriptExpr:
            case CXCursor_UnaryOperator:
            case CXCursor_BinaryOperator:
            case CXCursor_CompoundAssignOperator:
            case CXCursor_ConditionalOperator:
            case CXCursor_CStyleCastExpr:
            case CXCursor_CXXStaticCastExpr:
            case CXCursor_CXXFunctionalCastExpr:
            case CXCursor_CXXConstCastExpr:
            case CXCursor_InitListExpr:
            case CXCursor_CXXParenListInitExpr:
            case CXCursor_CompoundStmt:
            case CXCursor_DeclStmt:
            case CXCursor_IfStmt:
            case CXCursor_SwitchStmt:
            case CXCursor_CaseStmt:
            case CXCursor_DefaultStmt:
            case CXCursor_BreakStmt:
            case CXCursor_NullStmt:
            case CXCursor_ReturnStmt:
                return parts_go_on(node, depth);
            default:
                return false;
        }
    }

  private:
    struct Known {
        CXCursor function = clang_getNullCursor();
        bool returns = false;
    };

    bool parts_go_on(CXCursor node, unsigned depth) {
        return std::ranges::all_of(children_of(node), [&](CXCursor part) { return goes_on(part, depth + 1); });
    }

    bool returns(CXCursor call, unsigned depth) {
        const int arguments = clang_Cursor_getNumArguments(call);
        for (int argument = 0; argument < arguments; ++argument) {
            if (is_default_argument(clang_Cursor_getArgument(call, static_cast<unsigned>(argument)))) {
                return false;
            }
        }
        const CXCursor callee = resolved_callee(call);
        return clang_Cursor_isNull(callee) == 0 && parts_go_on(call, depth) && always_returns(callee, depth + 1);
    }

    // A function met again while its own body is asked about calls itself, and
    // one that does may never return.
    bool always_returns(CXCursor function, unsigned depth) {
        const CXCursorKind kind = clang_getCursorKind(function);
        const bool member = kind == CXCursor_CXXMethod || kind == CXCursor_ConversionFunction;
        if ((!member && kind != CXCursor_FunctionDecl) || (member && clang_CXXMethod_isVirtual(function) != 0)) {
            return false;
        }
        // The projector spells old(e) as a call. Its operand has already
        // been checked by parts_go_on and there is no function body to run.
        if (entry_marker(function)) {
            return true;
        }
        if (implementation_entity(function)) {
            return false;
        }
        const CXCursor identity = clang_getCanonicalCursor(function);
        for (const Known& asked : known_) {
            if (clang_equalCursors(asked.function, identity) != 0) {
                return asked.returns;
            }
        }
        const std::size_t entry = known_.size();
        known_.push_back(Known{identity, false});
        const CXCursor definition = clang_getCursorDefinition(function);
        const CXCursor body = clang_Cursor_isNull(definition) != 0 ? definition : body_of(definition);
        const auto passed = [](CXCursor parameter) {
            return runs_nothing(clang_getCursorType(parameter));
        };
        const bool returned = clang_Cursor_isNull(body) == 0 && runs_nothing(clang_getCursorResultType(function)) &&
                              std::ranges::all_of(parameters_of(function), passed) && goes_on(body, depth);
        known_[entry].returns = returned;
        return returned;
    }

    std::vector<Known> known_;
};

} // namespace

bool may_not_return(CXCursor expression) {
    return !Returning().goes_on(expression, 0);
}

} // namespace cppl::clangbridge::detail
