#include "assumed_storage.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/clang/runtime_domain.hpp"
#include "misaligned_storage.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"
#include "resource_member_summaries.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail {
namespace {

// Standalone resource checking has no logical C++ contract to supply
// definedness obligations. The resource program carries those of integer
// arithmetic and conversions itself (MEM-063); every other operation whose
// definedness it does not carry is refused here. The existing lowering still
// decides the shape and coverage of memory operations. This is a
// restriction, not a second model.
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

std::vector<CXCursor> expression_children(CXCursor cursor) {
    std::vector<CXCursor> expressions;
    for (const CXCursor child : bridge::children_of(cursor)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            expressions.push_back(child);
        }
    }
    return expressions;
}

// Arithmetic, its compound assignments, increments, decrements and integral
// conversions owe their definedness in the resource program itself, which
// the lowering states before each (MEM-063); shifts are refused here.
Done check_operator(CXCursor cursor, CXCursorKind kind) {
    if (kind == CXCursor_CompoundAssignOperator) {
        const auto op = clang_getCursorBinaryOperatorKind(cursor);
        const bool arithmetic = op == CXBinaryOperator_AddAssign || op == CXBinaryOperator_SubAssign ||
                                op == CXBinaryOperator_MulAssign || op == CXBinaryOperator_DivAssign ||
                                op == CXBinaryOperator_RemAssign;
        if (!arithmetic) {
            return refuse(cursor, "a compound assignment of a bitwise or shift operator is not certified");
        }
        return {};
    }
    if (kind == CXCursor_BinaryOperator) {
        const auto op = clang_getCursorBinaryOperatorKind(cursor);
        switch (op) {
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
                // The address of a member of a class object is the lowering's
                // `Member`, bounded by the checker (MEM-066).
                if (clang_getCursorKind(operand) != CXCursor_DeclRefExpr &&
                    clang_getCursorKind(operand) != CXCursor_ArraySubscriptExpr &&
                    clang_getCursorKind(operand) != CXCursor_MemberRefExpr) {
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
        // correspondence beyond the first standalone certificate slice. Any
        // other loop is the lowering's to admit or refuse by name; whether
        // its program may iterate is decided once it is lowered (MEM-060).
        case CXCursor_CXXForRangeStmt:
            return refuse(cursor, "a range-based 'for' loop is not modeled by the resource program");
        case CXCursor_CallExpr: {
            // A call of a free function is the lowering's to admit or refuse
            // by name, and its callee's own certificate's to check (MEM-058).
            // So is the defaulted constructor or assignment of a class, which
            // the lowering models only for a trivial class (MEM-066).
            const CXCursor callee = clang_getCursorReferenced(cursor);
            const CXCursorKind called = clang_getCursorKind(callee);
            const bool defaulted =
                clang_CXXMethod_isDefaulted(callee) != 0 &&
                (called == CXCursor_Constructor ||
                 (called == CXCursor_CXXMethod && (clang_CXXMethod_isCopyAssignmentOperator(callee) != 0 ||
                                                   clang_CXXMethod_isMoveAssignmentOperator(callee) != 0)));
            // A constructor, a destructor called explicitly and a member
            // function are the lowering's to admit or refuse by name too
            // (MEM-065, MEM-067).
            if (called != CXCursor_FunctionDecl && !defaulted && !resource_admitted_member_call(callee)) {
                return refuse(cursor, "an operation with a call, exceptional, or external effect is not certified");
            }
            break;
        }
        // `new` and `delete` are the lowering's to admit or refuse by name
        // (MEM-056).
        case CXCursor_CXXThrowExpr:
        case CXCursor_CXXTryStmt:
        case CXCursor_LambdaExpr:
        case CXCursor_AsmStmt:
        case CXCursor_MSAsmStmt:
            return refuse(cursor, "an operation with a call, exceptional, or external effect is not certified");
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

std::expected<ResourceProgram, ResourceRefusal> lower_certifiable_resource_program(
    CXCursor definition, std::string_view symbol, const ResourceSummaries* summaries,
    const TerminationEvidences* terminating) {
    if (!resource_admitted_definition(definition) || clang_isCursorDefinition(definition) == 0 || symbol.empty()) {
        return std::unexpected(
            resource_refusal(definition, "MEM-052", "the standalone slice needs a named free function definition"));
    }
    // A function reserved to the implementation, or one declared `noreturn`,
    // is refused for what it is, which says more than that an attribute
    // declares it so (MEM-052); the lowering refuses it alike.
    if (std::optional<ResourceRefusal> refused = resource_definition_refusal(definition)) {
        return std::unexpected(std::move(*refused));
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
    // The resource program tracks which subobject a pointer designates.
    // It does not carry the byte alignment of that subobject or promises
    // made by aliases. Check both on the erased body before lowering.
    if (auto reason = assumed_storage(definition, {})) {
        return std::unexpected(resource_refusal(definition, "MEM-052", std::move(*reason)));
    }
    // Constructors include member initializers. For ordinary functions
    // the scan starts at the statement, as in body_entry.cpp.
    CXCursor body = definition;
    if (clang_getCursorKind(definition) != CXCursor_Constructor &&
        clang_getCursorKind(definition) != CXCursor_Destructor) {
        for (const CXCursor child : bridge::children_of(definition)) {
            if (clang_isStatement(clang_getCursorKind(child)) != 0) {
                body = child;
                break;
            }
        }
    }
    if (auto reason = misaligned_storage(body, {})) {
        return std::unexpected(resource_refusal(definition, "MEM-052", std::move(*reason)));
    }
    // The input is the erased runtime source, so no generated proof prefix
    // belongs to it. The same lowering and resource checker remain authoritative.
    auto lowered = summaries == nullptr ? lower_resource_program(definition, symbol, {})
                                        : lower_contracted_resource_program(definition, symbol, {}, *summaries);
    if (!lowered) {
        return lowered;
    }
    // A loop that may begin another iteration is admitted only where the
    // ordinary verification proved that it ends (MEM-060).
    const TerminationEvidence* evidence = nullptr;
    if (terminating != nullptr) {
        if (const auto found = terminating->find(symbol); found != terminating->end()) {
            evidence = &found->second;
        }
    }
    if (auto ends = resource_progress(*lowered, definition, evidence); !ends) {
        return std::unexpected(std::move(ends.error()));
    }
    return lowered;
}

} // namespace cppl::clangbridge::detail
