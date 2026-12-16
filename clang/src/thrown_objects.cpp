#include "thrown_objects.hpp"

#include "call_objects.hpp"
#include "cppl/clang/ast.hpp"
#include "defaulted_members.hpp"
#include "library_destruction.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <optional>
#include <vector>

// The exception objects a `throw` makes whose value no claim states (SPEC.md
// EXCEPTCONCUR-001): what C++ runs to initialize and to destroy one is read from
// its class, and only where none of it is the program's is the object thrown.
// The standard exception classes of [std.exceptions], [bad.alloc] and the other
// headers are the library's: each is made from nothing, which does not throw, or
// from a string, whose only precondition is a valid null-terminated one, as a
// literal is (TRUST.md TCB-EXCEPT-004).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::record_fields;
using bridge::strip_parens;

namespace {

bool literal(CXCursor cursor) {
    switch (clang_getCursorKind(strip_parens(cursor))) {
        case CXCursor_IntegerLiteral:
        case CXCursor_FloatingLiteral:
        case CXCursor_CharacterLiteral:
        case CXCursor_StringLiteral:
        case CXCursor_CXXBoolLiteralExpr:
        case CXCursor_CXXNullPtrLiteralExpr:
            return true;
        default:
            return false;
    }
}

// Whether what initializes a member without a value of its own, through the
// conversions and braces around it, is a literal or nothing at all.
bool initializes_plainly(CXCursor initializer, unsigned depth = 0) {
    if (clang_isExpression(clang_getCursorKind(initializer)) == 0 || literal(initializer)) {
        return true;
    }
    const CXCursorKind kind = clang_getCursorKind(strip_parens(initializer));
    if (depth > kMaxPlaceDepth || (kind != CXCursor_UnexposedExpr && kind != CXCursor_InitListExpr)) {
        return false;
    }
    return std::ranges::all_of(children_of(strip_parens(initializer)),
                               [&](CXCursor inner) { return initializes_plainly(inner, depth + 1); });
}

// What the classes an object is made of are, its own and every base's: whether
// one is a standard exception class and whether one holds a data member.
struct Made {
    bool library = false;
    bool holds = false;
};

// Whether initializing and destroying an object of class type `type` runs no
// code of the program's and crosses into no refinement: the class and each base
// provides no constructor and no destructor, and each data member is a scalar
// of an unrefined type, left without a value or given a literal.
bool runs_no_program_code(CXType type, const std::vector<Selection::Refinement>* refinements, Made& made,
                          unsigned depth) {
    type = clang_getCanonicalType(type);
    if (type.kind != CXType_Record || depth > kMaxPlaceDepth) {
        return false;
    }
    if (library_exception(type)) {
        made.library = true;
        return true;
    }
    const CXCursor declaration = clang_getTypeDeclaration(type);
    if (clang_getCursorKind(declaration) == CXCursor_UnionDecl || declared_in_std(declaration) ||
        user_constructor(type) || user_destructor(type)) {
        return false;
    }
    for (const CXCursor field : record_fields(type)) {
        made.holds = true;
        const Type member = convert_type(clang_getCursorType(field), 0, ReferenceModel::Opaque, refinements);
        if ((member.kind != TypeKind::Int && member.kind != TypeKind::Bool && member.kind != TypeKind::Float) ||
            !member.refinements.empty() ||
            !std::ranges::all_of(children_of(field), [](CXCursor part) { return initializes_plainly(part); })) {
            return false;
        }
    }
    std::vector<CXType> bases;
    clang_visitCXXBaseClasses(
        type,
        [](CXCursor base, CXClientData data) {
            static_cast<std::vector<CXType>*>(data)->push_back(clang_getCursorType(base));
            return CXVisit_Continue;
        },
        &bases);
    return std::ranges::all_of(
        bases, [&](CXType base) { return runs_no_program_code(base, refinements, made, depth + 1); });
}

// Whether `operand` makes an object of type `type` from nothing, `T()` and
// `T{}`, or from one string literal, `T("...")`; which of the two is `from_text`.
// Every construction inside it makes a `T` or an object of the library's.
bool makes_plainly(CXCursor operand, CXType type, bool& from_text) {
    CXCursor current = strip_parens(operand);
    for (unsigned depth = 0; depth < kMaxPlaceDepth; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(current);
        if (kind == CXCursor_StringLiteral) {
            from_text = true;
            return true;
        }
        if (kind != CXCursor_CXXFunctionalCastExpr && kind != CXCursor_CallExpr && kind != CXCursor_UnexposedExpr &&
            kind != CXCursor_InitListExpr) {
            return false;
        }
        const CXType made = clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorType(current)));
        if ((kind == CXCursor_CallExpr || kind == CXCursor_InitListExpr) && clang_equalTypes(made, type) == 0 &&
            !declared_in_std(clang_getTypeDeclaration(made))) {
            return false;
        }
        const std::vector<CXCursor> inner = expressions_of(current);
        if (inner.empty()) {
            return kind != CXCursor_UnexposedExpr;
        }
        if (inner.size() != 1) {
            return false;
        }
        current = strip_parens(inner.front());
    }
    return false;
}

} // namespace

std::vector<CXCursor> expressions_of(CXCursor cursor) {
    std::vector<CXCursor> found;
    for (const CXCursor child : children_of(cursor)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            found.push_back(child);
        }
    }
    return found;
}

std::optional<UnstatedObject> unstated_object(CXCursor operand,
                                              const std::vector<Selection::Refinement>* refinements) {
    const CXType type = clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorType(operand)));
    Made made;
    UnstatedObject object;
    if (!runs_no_program_code(type, refinements, made, 0) || (made.holds && !made.library) ||
        !makes_plainly(operand, type, object.allocates)) {
        return std::nullopt;
    }
    return object;
}

} // namespace cppl::clangbridge::detail
