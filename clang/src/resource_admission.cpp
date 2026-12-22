#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/types.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail {
namespace {

// Standalone resource checking has no logical C++ contract to supply
// definedness obligations. Until those obligations are carried by the
// resource program itself, admit only operations defined for every operand
// of the resolved types. The existing lowering still decides the shape and
// coverage of memory operations. This is a restriction, not a second model.
constexpr std::size_t kMaxAdmissionCursors = 8192;
constexpr unsigned kMaxAdmissionDepth = 128;

using Done = std::expected<void, ResourceRefusal>;

Done refuse(CXCursor cursor, std::string message) {
    return std::unexpected(resource_refusal(cursor, "MEM-052", std::move(message)));
}

bool qualified_storage(CXType type) {
    const CXType canonical = clang_getCanonicalType(type);
    if (canonical.kind == CXType_Invalid) {
        return false;
    }
    if (clang_isVolatileQualifiedType(canonical) != 0 || clang_isRestrictQualifiedType(canonical) != 0 ||
        clang_getAddressSpace(canonical) != 0) {
        return true;
    }
    if (canonical.kind == CXType_Pointer || canonical.kind == CXType_LValueReference ||
        canonical.kind == CXType_RValueReference) {
        const CXType pointee = clang_getCanonicalType(clang_getPointeeType(canonical));
        return clang_isVolatileQualifiedType(pointee) != 0 || clang_isRestrictQualifiedType(pointee) != 0 ||
               clang_getAddressSpace(pointee) != 0;
    }
    return false;
}

// A pointer result or operand is an offset the lowering emits and the checker
// bounds (MEM-057); only the integer arithmetic around it is refused here.
bool pointer_typed(CXCursor cursor) {
    return clang_getCanonicalType(clang_getCursorType(cursor)).kind == CXType_Pointer;
}

bool signed_result(CXCursor cursor) {
    const auto type = resource_scalar(clang_getCursorType(cursor));
    // Unknown arithmetic is refused as well, even before the lowerer sees it.
    return !type || type->signedness == kernel::Signedness::Signed;
}

std::vector<CXCursor> expression_children(CXCursor cursor) {
    std::vector<CXCursor> expressions;
    for (const CXCursor child : bridge::children_of(cursor)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            expressions.push_back(child);
        }
    }
    return expressions;
}

// The scalar conversion must preserve a signed destination's value for every
// input. Unsigned reductions and conversion to bool are total. Neither
// pointer conversions nor qualification adjustments are decided here.
Done check_conversion(CXCursor cursor) {
    const auto to = resource_scalar(clang_getCursorType(cursor));
    if (!to || to->signedness != kernel::Signedness::Signed) {
        return {};
    }
    const auto children = expression_children(cursor);
    if (children.size() != 1) {
        return refuse(cursor, "a scalar conversion with no uniquely resolved operand is not certified");
    }
    const auto from = resource_scalar(clang_getCursorType(children.front()));
    if (!from) {
        return refuse(cursor, "a conversion from an unmodeled source to a signed integer is not certified");
    }
    const bool contained = kernel::minimum_value(*from) >= kernel::minimum_value(*to) &&
                           kernel::maximum_value(*from) <= kernel::maximum_value(*to);
    if (!contained) {
        return refuse(cursor, "a conversion that may leave its signed destination range needs a definedness proof");
    }
    return {};
}

Done check_operator(CXCursor cursor, CXCursorKind kind) {
    if (kind == CXCursor_CompoundAssignOperator) {
        const auto op = clang_getCursorBinaryOperatorKind(cursor);
        const bool offset = op == CXBinaryOperator_AddAssign || op == CXBinaryOperator_SubAssign;
        if (!offset || !pointer_typed(cursor)) {
            return refuse(cursor, "a compound assignment needs its resolved computation and definedness proof");
        }
        return {};
    }
    if (kind == CXCursor_BinaryOperator) {
        const auto op = clang_getCursorBinaryOperatorKind(cursor);
        switch (op) {
            case CXBinaryOperator_Div:
            case CXBinaryOperator_Rem:
                return refuse(cursor, "division or remainder needs a nonzero-divisor and overflow proof");
            case CXBinaryOperator_Add:
            case CXBinaryOperator_Sub:
            case CXBinaryOperator_Mul:
                if (op != CXBinaryOperator_Mul && pointer_typed(cursor)) {
                    break;
                }
                if (signed_result(cursor)) {
                    return refuse(cursor, "signed arithmetic needs a definedness proof in the resource program");
                }
                break;
            case CXBinaryOperator_Shl:
            case CXBinaryOperator_Shr:
                return refuse(cursor, "a shift needs its definedness proof in the resource program");
            default:
                break;
        }
    }
    if (kind == CXCursor_UnaryOperator) {
        const auto op = clang_getCursorUnaryOperatorKind(cursor);
        switch (op) {
            case CXUnaryOperator_PreInc:
            case CXUnaryOperator_PreDec:
            case CXUnaryOperator_PostInc:
            case CXUnaryOperator_PostDec:
                if (pointer_typed(cursor)) {
                    break;
                }
                return refuse(cursor, "an increment or decrement needs its definedness proof");
            case CXUnaryOperator_Minus:
                if (signed_result(cursor)) {
                    return refuse(cursor, "signed negation needs a definedness proof in the resource program");
                }
                break;
            case CXUnaryOperator_AddrOf: {
                // Do not turn formation of a potentially invalid lvalue into
                // a plain pointer copy. The first slice admits &named-object.
                auto operands = expression_children(cursor);
                if (operands.size() != 1) {
                    return refuse(cursor, "address formation with an unresolved operand is not certified");
                }
                CXCursor operand = operands.front();
                for (unsigned depth = 0; clang_getCursorKind(operand) == CXCursor_ParenExpr; ++depth) {
                    if (depth == kMaxAdmissionDepth) {
                        return refuse(cursor, "address formation is nested too deeply");
                    }
                    operands = expression_children(operand);
                    if (operands.size() != 1) {
                        return refuse(cursor, "address formation with an unresolved operand is not certified");
                    }
                    operand = operands.front();
                }
                if (clang_getCursorKind(operand) != CXCursor_DeclRefExpr &&
                    clang_getCursorKind(operand) != CXCursor_ArraySubscriptExpr) {
                    return refuse(cursor, "only the address of a named scalar object is certified in this slice");
                }
                break;
            }
            default:
                break;
        }
    }
    return {};
}

Done inspect(CXCursor cursor, unsigned depth, std::size_t& remaining) {
    if (depth > kMaxAdmissionDepth || remaining == 0) {
        return refuse(cursor, "the runtime admission walk exceeds its bound");
    }
    --remaining;
    const auto kind = clang_getCursorKind(cursor);
    if (clang_isAttribute(kind) != 0) {
        return refuse(cursor, "an attribute on the runtime fragment is not certified");
    }
    if (qualified_storage(clang_getCursorType(cursor))) {
        return refuse(cursor, "volatile, restrict-qualified or nondefault-address-space storage is not certified");
    }
    if (clang_getCanonicalType(clang_getCursorType(cursor)).kind == CXType_Enum) {
        return refuse(cursor, "enumeration value ranges are not part of standalone resource admission yet");
    }
    switch (kind) {
        // These require definedness, exceptional/control-flow or call
        // correspondence beyond the first standalone certificate slice.
        case CXCursor_ForStmt:
        case CXCursor_WhileStmt:
        case CXCursor_DoStmt:
        case CXCursor_CXXForRangeStmt:
            return refuse(cursor, "a loop needs a checked resource/control-flow and progress model");
        case CXCursor_CallExpr:
            // A call of a free function is the lowering's to admit or refuse
            // by name, and its callee's own certificate's to check (MEM-058).
            if (clang_getCursorKind(clang_getCursorReferenced(cursor)) != CXCursor_FunctionDecl) {
                return refuse(cursor, "an operation with a call, exceptional, or external effect is not certified");
            }
            break;
        // `new` and `delete` are the lowering's to admit or refuse by name
        // (MEM-056).
        case CXCursor_CXXThrowExpr:
        case CXCursor_CXXTryStmt:
        case CXCursor_LambdaExpr:
        case CXCursor_AsmStmt:
        case CXCursor_MSAsmStmt:
            return refuse(cursor, "an operation with a call, exceptional, or external effect is not certified");
        case CXCursor_UnexposedExpr:
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CXXFunctionalCastExpr:
            if (auto conversion = check_conversion(cursor); !conversion) {
                return conversion;
            }
            break;
        default:
            break;
    }
    if (auto operation = check_operator(cursor, kind); !operation) {
        return operation;
    }
    for (const CXCursor child : bridge::children_of(cursor)) {
        if (auto checked = inspect(child, depth + 1, remaining); !checked) {
            return checked;
        }
    }
    return {};
}

} // namespace

std::expected<ResourceProgram, ResourceRefusal> lower_certifiable_resource_program(CXCursor definition,
                                                                                   std::string_view symbol,
                                                                                   const ResourceSummaries* summaries) {
    if (clang_getCursorKind(definition) != CXCursor_FunctionDecl || clang_isCursorDefinition(definition) == 0 ||
        symbol.empty()) {
        return std::unexpected(
            resource_refusal(definition, "MEM-052", "the standalone slice needs a named free function definition"));
    }
    // Attributes on an earlier declaration may change the meaning of the
    // definition even if the body contains no attribute of its own.
    const CXCursor canonical = clang_getCanonicalCursor(definition);
    for (const CXCursor child : bridge::children_of(canonical)) {
        if (clang_isAttribute(clang_getCursorKind(child)) != 0) {
            return std::unexpected(
                resource_refusal(child, "MEM-052", "an attribute on a prior declaration is not certified"));
        }
    }
    std::size_t remaining = kMaxAdmissionCursors;
    if (auto checked = inspect(definition, 0, remaining); !checked) {
        return std::unexpected(std::move(checked.error()));
    }
    // The input is the erased runtime source, so no generated proof prefix
    // belongs to it. The same lowering and resource checker remain authoritative.
    return summaries == nullptr ? lower_resource_program(definition, symbol, {})
                                : lower_contracted_resource_program(definition, symbol, {}, *summaries);
}

} // namespace cppl::clangbridge::detail
