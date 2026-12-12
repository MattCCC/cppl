#include "nested_effects.hpp"
#include "places.hpp"

#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <vector>

// The shapes of the nodes the walk over a full-expression's side effects reads
// (nested_effects.cpp).
namespace cppl::clangbridge::detail {

using bridge::children_of;

bool is_comma(CXCursor cursor) {
    return clang_getCursorKind(cursor) == CXCursor_BinaryOperator &&
           clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Comma;
}

// An implicit node Clang adds around one operand without changing what is
// evaluated: a conversion, or the cleanup of a full-expression.
bool is_wrapper(CXCursor cursor, const std::vector<CXCursor>& children) {
    if (clang_getCursorKind(cursor) != CXCursor_UnexposedExpr || children.size() != 1) {
        return false;
    }
    const CXSourceRange outer = clang_getCursorExtent(cursor);
    const CXSourceRange inner = clang_getCursorExtent(children.front());
    return clang_equalLocations(clang_getRangeStart(outer), clang_getRangeStart(inner)) != 0 &&
           clang_equalLocations(clang_getRangeEnd(outer), clang_getRangeEnd(inner)) != 0;
}

// Whether two cursors are one node of the expression, reached by different
// routes: a call's argument as its children list it and as Clang's argument
// list gives it carry different parents, which `clang_equalCursors` compares.
bool same_node(CXCursor first, CXCursor second) {
    return clang_getCursorKind(first) == clang_getCursorKind(second) &&
           clang_equalRanges(clang_getCursorExtent(first), clang_getCursorExtent(second)) != 0;
}

// The element of a braced list as it is evaluated: the value of one that names
// its member, `.m = v` (Clang's designator, then the value), as the lowering
// reads it (value_initialization.cpp `designated_leaves`), and the element
// itself otherwise.
CXCursor element_value(CXCursor element) {
    const std::vector<CXCursor> parts = children_of(element);
    if (clang_getCursorKind(element) == CXCursor_UnexposedExpr && parts.size() == 2 &&
        clang_getCursorKind(parts[0]) == CXCursor_MemberRef) {
        return parts[1];
    }
    return element;
}

// Storage no view or container can share: a scalar, a pointer's own value, an
// array of such, or a class with no base whose every member is such.
bool plain_storage(CXType type, unsigned depth) {
    const CXType canonical = clang_getCanonicalType(type);
    if (depth > kMaxExpressionDepth) {
        return false;
    }
    const bool integral =
        (canonical.kind >= CXType_Bool && canonical.kind <= CXType_Int128) || canonical.kind == CXType_Enum;
    if (integral || canonical.kind == CXType_Pointer ||
        (canonical.kind >= CXType_Float && canonical.kind <= CXType_LongDouble)) {
        return true;
    }
    if (canonical.kind == CXType_ConstantArray) {
        return plain_storage(clang_getArrayElementType(canonical), depth + 1);
    }
    if (canonical.kind != CXType_Record) {
        return false;
    }
    // A class is read from the program's own definition: a library class or a
    // template's specialization, whose definition libclang does not list as
    // children, is never taken to be plain.
    const CXCursor record = clang_getTypeDeclaration(canonical);
    if (clang_Type_getNumTemplateArguments(canonical) >= 0 ||
        clang_Location_isInSystemHeader(clang_getCursorLocation(record)) != 0 ||
        clang_isCursorDefinition(record) == 0) {
        return false;
    }
    for (const CXCursor member : children_of(record)) {
        if (clang_getCursorKind(member) == CXCursor_CXXBaseSpecifier) {
            return false;
        }
    }
    struct Fields {
        unsigned depth = 0;
        bool plain = true;
    } fields{depth};
    clang_Type_visitFields(
        canonical,
        [](CXCursor field, CXClientData data) {
            auto* visited = static_cast<Fields*>(data);
            if (!plain_storage(clang_getCursorType(field), visited->depth + 1)) {
                visited->plain = false;
                return CXVisit_Break;
            }
            return CXVisit_Continue;
        },
        &fields);
    return fields.plain;
}

bool splits_routes(CXCursor condition) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        const std::vector<CXCursor> operands = children_of(condition);
        const CXCursorKind kind = clang_getCursorKind(condition);
        if (kind == CXCursor_BinaryOperator && operands.size() == 2) {
            const CXBinaryOperatorKind op = clang_getCursorBinaryOperatorKind(condition);
            return op == CXBinaryOperator_LAnd || op == CXBinaryOperator_LOr;
        }
        const bool negated =
            kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(condition) == CXUnaryOperator_LNot;
        if ((kind != CXCursor_ParenExpr && !negated) || operands.size() != 1) {
            return false;
        }
        condition = operands.front();
    }
    return false;
}

} // namespace cppl::clangbridge::detail
