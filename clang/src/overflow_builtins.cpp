#include "overflow_builtins.hpp"

#include "access.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "lowering.hpp"
#include "places.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// `__builtin_add_overflow(a, b, &r)`, `__builtin_sub_overflow` and
// `__builtin_mul_overflow` (SPEC.md ARITH-015 to ARITH-017). Each computes the
// exact sum, difference or product of its operands, stores it reduced modulo
// 2^width into `r`, and returns whether it was not a value of `r`'s type. Each
// is defined for every operand value, so nothing is owed of one.
//
// Where both operands' types hold only values of `r`'s type, the exact result
// of the operands is the exact result of their values converted to it, and
// what the builtin stores and returns are the core's wrapping operation and
// the negation of its representability test at that type. That is the only
// form modeled. `&r` designates the object the builtin writes and no pointer
// outlives the call, so the call is a write of `r` like an assignment, lowered
// as a side effect of the expression it stands in (nested_effects.cpp); `r` is
// a local of the body or the referent of a reference parameter. Every other
// address-of stays refused (SPEC.md CONSTRUCT-022).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

namespace {

struct Admitted {
    std::string_view name;
    BinaryOp wrapping;
    BinaryOp overflows;
};

constexpr Admitted kBuiltins[] = {
    {"__builtin_add_overflow", BinaryOp::AddWrapping, BinaryOp::AddOverflows},
    {"__builtin_sub_overflow", BinaryOp::SubWrapping, BinaryOp::SubOverflows},
    {"__builtin_mul_overflow", BinaryOp::MulWrapping, BinaryOp::MulOverflows},
};

// Clang declares these builtins with C linkage at translation-unit scope,
// variadic and without fixed parameters. An ordinary declaration in a
// namespace can share their spelling and have no visible definition.
bool builtin_declaration(CXCursor function) {
    const CXCursor scope = clang_getCursorSemanticParent(function);
    return clang_getCursorKind(scope) == CXCursor_LinkageSpec &&
           clang_getCursorKind(clang_getCursorSemanticParent(scope)) == CXCursor_TranslationUnit &&
           clang_Cursor_isVariadic(function) != 0 && clang_Cursor_getNumArguments(function) == 0 &&
           clang_getCanonicalType(clang_getCursorResultType(function)).kind == CXType_Bool;
}

// An integer type the builtin is modeled at: a standard signed or unsigned
// integer type or plain `char`. `bool`, an enumeration, a character type of
// its own and a 128-bit integer are not.
std::optional<std::pair<unsigned, bool>> integer_range(CXType type) {
    const CXType canonical = clang_getCanonicalType(type);
    if (clang_isVolatileQualifiedType(canonical) != 0) {
        return std::nullopt;
    }
    bool is_signed = false;
    switch (canonical.kind) {
        case CXType_Char_S:
        case CXType_SChar:
        case CXType_Short:
        case CXType_Int:
        case CXType_Long:
        case CXType_LongLong:
            is_signed = true;
            break;
        case CXType_Char_U:
        case CXType_UChar:
        case CXType_UShort:
        case CXType_UInt:
        case CXType_ULong:
        case CXType_ULongLong:
            break;
        default:
            return std::nullopt;
    }
    const long long bytes = clang_Type_getSizeOf(canonical);
    if (bytes <= 0) {
        return std::nullopt;
    }
    return std::pair{static_cast<unsigned>(bytes) * 8U, is_signed};
}

// Whether every value of `inner` is a value of `outer`.
bool within(std::pair<unsigned, bool> inner, std::pair<unsigned, bool> outer) {
    if (inner.second == outer.second) {
        return inner.first <= outer.first;
    }
    return !inner.second && outer.second && inner.first < outer.first;
}

// An object of automatic storage duration: a local or a parameter of the
// function, not a static, `thread_local` or `extern` one.
bool automatic(CXCursor declaration) {
    const CXCursorKind kind = clang_getCursorKind(declaration);
    if (kind == CXCursor_ParmDecl) {
        return true;
    }
    if (kind != CXCursor_VarDecl || clang_getCursorTLSKind(declaration) != CXTLS_None) {
        return false;
    }
    const CX_StorageClass storage = clang_Cursor_getStorageClass(declaration);
    if (storage != CX_SC_None && storage != CX_SC_Auto && storage != CX_SC_Register) {
        return false;
    }
    const CXCursorKind scope = clang_getCursorKind(clang_getCursorSemanticParent(declaration));
    return scope == CXCursor_FunctionDecl || scope == CXCursor_CXXMethod || scope == CXCursor_Constructor ||
           scope == CXCursor_Destructor || scope == CXCursor_FunctionTemplate || scope == CXCursor_LambdaExpr;
}

} // namespace

std::optional<OverflowBuiltin> overflow_builtin(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr || clang_Cursor_getNumArguments(cursor) != 3) {
        return std::nullopt;
    }
    const CXCursor callee = clang_getCursorReferenced(cursor);
    if (clang_Cursor_isNull(callee) != 0 || clang_getCursorKind(callee) != CXCursor_FunctionDecl) {
        return std::nullopt;
    }
    // The builtin itself, which Clang declares implicitly and type-checks by
    // its own rule, and which has no definition a program could give it.
    const std::string name = take(clang_getCursorSpelling(callee));
    const Admitted* admitted = nullptr;
    for (const Admitted& candidate : kBuiltins) {
        if (candidate.name == name) {
            admitted = &candidate;
        }
    }
    if (admitted == nullptr || !builtin_declaration(callee) ||
        clang_Cursor_isNull(clang_getCursorDefinition(callee)) == 0) {
        return std::nullopt;
    }
    OverflowBuiltin builtin;
    builtin.name = name;
    builtin.wrapping = admitted->wrapping;
    builtin.overflows = admitted->overflows;
    builtin.left = clang_Cursor_getArgument(cursor, 0);
    builtin.right = clang_Cursor_getArgument(cursor, 1);
    builtin.address = clang_Cursor_getArgument(cursor, 2);
    const CXCursor address = strip_parens(builtin.address);
    if (clang_getCursorKind(address) == CXCursor_UnaryOperator &&
        clang_getCursorUnaryOperatorKind(address) == CXUnaryOperator_AddrOf) {
        const std::vector<CXCursor> operand = children_of(address);
        if (operand.size() == 1) {
            const CXCursor named = strip_parens(operand.front());
            if (clang_getCursorKind(named) == CXCursor_DeclRefExpr) {
                builtin.object = named;
            }
        }
    }
    return builtin;
}

std::optional<std::string> overflow_refusal(const OverflowBuiltin& builtin, bool always_evaluated, bool read_as_value) {
    const std::string called = "'" + builtin.name + "'";
    if (!always_evaluated) {
        return "a call of " + called +
               " in an operand C++ evaluates only on some paths, an arm of '?:' or an operand whose evaluation this "
               "implementation does not model, is not modeled; write it as a statement of its own or as an operand "
               "of a condition (SPEC.md ARITH-017, EXPR-015)";
    }
    if (!read_as_value) {
        return "the result of " + called + " is used as an object, not read as a value, which is not modeled";
    }
    if (clang_Cursor_isNull(builtin.object) != 0) {
        return "the third argument of " + called +
               " is modeled only as '&x' for a local or a reference parameter 'x' it writes (SPEC.md ARITH-016)";
    }
    const CXCursor declaration = clang_getCursorReferenced(builtin.object);
    if (!automatic(declaration)) {
        return called + " writes '" + take(clang_getCursorSpelling(builtin.object)) +
               "', which is not a local or a parameter of this function; only those are modeled (SPEC.md ARITH-016)";
    }
    const std::optional<std::pair<unsigned, bool>> target = integer_range(clang_getCursorType(builtin.object));
    if (!target) {
        return called + " writes '" + take(clang_getCursorSpelling(builtin.object)) + "' of type '" +
               take(clang_getTypeSpelling(clang_getCursorType(builtin.object))) +
               "', which is not a signed or unsigned integer type it is modeled at (SPEC.md ARITH-016)";
    }
    for (const CXCursor operand : {builtin.left, builtin.right}) {
        const CXType type = clang_getCursorType(operand);
        const std::optional<std::pair<unsigned, bool>> range = integer_range(type);
        if (!range) {
            return "an operand of " + called + " of type '" + take(clang_getTypeSpelling(type)) +
                   "' is not a signed or unsigned integer it is modeled at (SPEC.md ARITH-016)";
        }
        if (!within(*range, *target)) {
            return "an operand of " + called + " of type '" + take(clang_getTypeSpelling(type)) +
                   "' holds values the type of the object it writes does not, and its exact result is then not "
                   "the exact result at that type, which is not modeled; convert the operand first (SPEC.md "
                   "ARITH-016)";
        }
    }
    return std::nullopt;
}

bool is_overflow_destination(CXCursor address_of, CXCursor parent) {
    const std::optional<OverflowBuiltin> builtin = overflow_builtin(parent);
    return builtin.has_value() && clang_equalCursors(strip_parens(builtin->address), address_of) != 0;
}

std::optional<Expr> BodyLowering::overflow_then(CXCursor call, const Locals& locals, const Yield& rest) {
    const std::optional<OverflowBuiltin> builtin = overflow_builtin(call);
    if (!builtin) {
        return reject("this call could not be resolved as a checked arithmetic builtin");
    }
    if (const std::optional<std::string> refused = overflow_refusal(*builtin, true, true)) {
        return reject(*refused);
    }
    Locals state = locals;
    const std::optional<std::size_t> local = written_local(builtin->object, state);
    if (!local) {
        return std::nullopt;
    }
    if (std::optional<std::string> stale = stale_borrow(state, *local)) {
        return reject(std::move(*stale));
    }
    if (!generation_current(state, state[*local])) {
        return reject("'" + builtin->name +
                      "' writes a container element a call in its operands may move; make "
                      "that call a statement of its own");
    }
    Type type = state[*local].type;
    type.refinements.clear();
    if (type.kind != TypeKind::Int || type.bit_width != 0) {
        return reject("'" + builtin->name + "' writes '" + state[*local].spelling +
                      "', which is not modeled as an "
                      "integer (SPEC.md ARITH-016)");
    }
    std::vector<std::size_t> invalidated;
    std::vector<Expr> operands;
    for (const CXCursor operand : {builtin->left, builtin->right}) {
        std::optional<Expr> value = evaluate(operand, state, invalidated);
        if (!value) {
            return std::nullopt;
        }
        if (value->type.kind != TypeKind::Int) {
            return reject("an operand of '" + builtin->name + "' is not modeled as an integer");
        }
        // Every value of the operand's type is one of the object's
        // (`overflow_refusal`), so the conversion is exact.
        operands.push_back(same_modeled_value(type, value->type)
                               ? std::move(*value)
                               : integral_conversion(std::move(*value), type, operand, false));
    }
    if (!invalidated.empty()) {
        return reject("an operand of '" + builtin->name +
                      "' calls a function that writes storage, which is not "
                      "modeled inside an expression; write the call as a statement of its own");
    }
    // It writes once its operands are evaluated.
    if (!end_unordered(state)) {
        return std::nullopt;
    }
    const source::SourceLocation location = presumed_location(clang_getCursorLocation(call));
    Expr stored;
    stored.type = type;
    stored.location = location;
    stored.node = Binary{builtin->wrapping, operands};
    Expr overflowed;
    overflowed.type = boolean_type();
    overflowed.location = location;
    overflowed.node = Binary{builtin->overflows, std::move(operands)};
    return write_then(*local, std::move(stored), call, state, [&](const Locals& assigned) {
        return owing_in_turn(state, assigned, call, [&](const Locals& settled) { return rest(settled, overflowed); });
    });
}

} // namespace cppl::clangbridge::detail
