#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "expressions.hpp"
#include "places.hpp"
#include "refused_constructs.hpp"
#include "types.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <string>

// The leaves of an expression's lowering (expressions.cpp): an integer literal,
// the zero `T()` is, and what a form this implementation does not model is named
// by.
namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::take;

// Names what the author wrote, not Clang's class for it.
std::string unmodeled_expression(CXCursor cursor, CXCursorKind kind) {
    switch (kind) {
        case CXCursor_UnaryOperator:
            // A dereference is not merely an unmodeled operator. It awaits the
            // memory-validity obligations of RFC 0014: `p != nullptr` is
            // necessary and insufficient for a valid dereference, and the
            // pointer's state model may never supply the difference.
            if (clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_Deref)
                return "dereferencing a pointer requires the memory-validity obligations of RFC 0014, which are not "
                       "implemented; 'p != nullptr' alone does not establish that 'p' may be dereferenced";
            return "operator '" + take(clang_getUnaryOperatorKindSpelling(clang_getCursorUnaryOperatorKind(cursor))) +
                   "' is not modeled" +
                   (clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_AddrOf ? " (SPEC.md CONSTRUCT-022)"
                                                                                       : "");
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXFunctionalCastExpr:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CXXConstCastExpr:
        case CXCursor_CXXReinterpretCastExpr:
        case CXCursor_CXXDynamicCastExpr:
            return "an explicit conversion is not modeled";
        case CXCursor_CXXBoolLiteralExpr:
            return "'bool' literals are not modeled";
        case CXCursor_MemberRefExpr:
            return "member access is not modeled";
        case CXCursor_ArraySubscriptExpr:
            return "subscripting is not modeled";
        case CXCursor_CXXThisExpr:
            return "'this' is not modeled";
        case CXCursor_CXXNewExpr:
        case CXCursor_CXXDeleteExpr:
        case CXCursor_StringLiteral:
            return refused_construct(cursor).value_or("this construct") + "; it has no value here";
        case CXCursor_CXXThrowExpr:
            return "a 'throw' in this operand cannot be routed to its exceptional continuation (SPEC.md EXCEPT-001)";
        default:
            return "'" + take(clang_getCursorKindSpelling(kind)) + "' is not modeled";
    }
}

Expr build_integer_literal(CXCursor cursor) {
    CXEvalResult evaluated = clang_Cursor_Evaluate(cursor);
    if (evaluated == nullptr) {
        return unsupported_expression(cursor, "Clang could not evaluate this literal");
    }

    struct Release {
        CXEvalResult result;
        ~Release() {
            clang_EvalResult_dispose(result);
        }
    } release{evaluated};

    if (clang_EvalResult_getKind(evaluated) != CXEval_Int) {
        return unsupported_expression(cursor, "literal does not evaluate to an integer");
    }

    std::int64_t value = 0;
    if (clang_EvalResult_isUnsignedInt(evaluated) != 0) {
        const unsigned long long unsigned_value = clang_EvalResult_getAsUnsigned(evaluated);
        value = static_cast<std::int64_t>(unsigned_value);
    } else {
        value = static_cast<std::int64_t>(clang_EvalResult_getAsLongLong(evaluated));
    }

    Expr expr;
    expr.type = convert_type(clang_getCursorType(cursor));
    expr.location = presumed_location(clang_getCursorLocation(cursor));
    expr.node = IntLiteral{value};
    return expr;
}

// SPEC: EXPR-031. An expression libclang exposes no kind of that is no implicit
// node (`bridge::implicit_operand`). `T()` of a modeled scalar type is its zero,
// as `T{}` is; any other is refused, never read as what Clang shows within it.
Expr unexposed_value(CXCursor cursor) {
    const Type type = convert_type(clang_getCursorType(cursor));
    if (scalar_type(type) && bridge::value_initialization(cursor)) {
        return scalar_constant(type, 0, cursor);
    }
    return unsupported_expression(cursor, unexposed_construct(cursor) + " is not modeled");
}

} // namespace cppl::clangbridge::detail
