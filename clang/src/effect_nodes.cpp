#include "closures.hpp"
#include "effect_events.hpp"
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

// What an operand is without the parentheses and the implicit nodes around it.
CXCursor unwrapped(CXCursor cursor) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        const std::vector<CXCursor> children = children_of(cursor);
        if ((clang_getCursorKind(cursor) == CXCursor_ParenExpr && children.size() == 1) ||
            is_wrapper(cursor, children)) {
            cursor = children.front();
            continue;
        }
        break;
    }
    return cursor;
}

// An assignment or a compound assignment, whose right operand C++17 sequences
// before its left ([expr.ass]); `++` and `--` have one operand.
bool assigns(CXCursor cursor) {
    return effect_of(cursor) == Effect::Assignment || clang_getCursorKind(cursor) == CXCursor_CompoundAssignOperator;
}

// An operand whose value an earlier step already yields: an effect or a comma.
bool yields_already(CXCursor cursor) {
    const CXCursor inner = unwrapped(cursor);
    return effect_of(inner) != Effect::None || is_comma(inner);
}

bool makes_object(const EffectEvent& event) {
    return event.kind == EffectEvent::Kind::Braced || event.kind == EffectEvent::Kind::Constructed ||
           event.kind == EffectEvent::Kind::Member;
}

bool changes_nothing(const EffectEvent& event) {
    return event.reads || makes_object(event);
}

bool integral(CXType type) {
    const CXType canonical = clang_getCanonicalType(type);
    return (canonical.kind >= CXType_Bool && canonical.kind <= CXType_Int128) || canonical.kind == CXType_Enum;
}

bool is_array(CXType type) {
    const CXTypeKind kind = clang_getCanonicalType(type).kind;
    return kind == CXType_ConstantArray || kind == CXType_IncompleteArray || kind == CXType_VariableArray;
}

// Whether two cursors are one node of the expression, reached by different
// routes: a call's argument as its children list it and as Clang's argument
// list gives it carry different parents, which `clang_equalCursors` compares.
bool same_node(CXCursor first, CXCursor second) {
    return clang_getCursorKind(first) == clang_getCursorKind(second) &&
           clang_equalRanges(clang_getCursorExtent(first), clang_getCursorExtent(second)) != 0;
}

// The operand `child` of the call `call` as the lowering reads it: an argument
// as Clang's argument list gives it, and any other operand as it is listed.
CXCursor evaluated_argument(CXCursor call, CXCursor child) {
    const int count = clang_Cursor_getNumArguments(call);
    for (int index = 0; index < count; ++index) {
        const CXCursor argument = clang_Cursor_getArgument(call, static_cast<unsigned>(index));
        if (same_node(child, argument)) {
            return argument;
        }
    }
    return child;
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
    if (integral(canonical) || canonical.kind == CXType_Pointer ||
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

bool evaluates_operands(CXCursorKind kind) {
    switch (kind) {
        case CXCursor_CallExpr:
        case CXCursor_BinaryOperator:
        case CXCursor_UnaryOperator:
        case CXCursor_ArraySubscriptExpr:
        case CXCursor_MemberRefExpr:
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CXXFunctionalCastExpr:
        case CXCursor_CXXConstCastExpr:
        case CXCursor_InitListExpr:
        case CXCursor_CXXParenListInitExpr:
        case CXCursor_TypeRef:
        case CXCursor_TemplateRef:
        case CXCursor_NamespaceRef:
        case CXCursor_OverloadedDeclRef:
        case CXCursor_MemberRef:
            return true;
        default:
            return false;
    }
}

bool splits_routes(CXCursor condition) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        const std::vector<CXCursor> operands = children_of(condition);
        const CXCursorKind kind = clang_getCursorKind(condition);
        if (kind == CXCursor_ConditionalOperator && operands.size() == 3 &&
            clang_getCanonicalType(clang_getCursorType(condition)).kind == CXType_Bool) {
            return selects_closure(operands[1], operands[2]);
        }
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
