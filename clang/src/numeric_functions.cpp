#include "numeric_functions.hpp"

#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "floating.hpp"
#include "library_functions.hpp"
#include "places.hpp"
#include "types.hpp"

#include <algorithm>
#include <array>
#include <clang-c/Index.h>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

// The numeric functions of `<cmath>`, `<cstdlib>` and `<limits>` a verified body
// calls. A function of a value is a trusted summary of what the standard says it
// returns, at the one type the overload Clang resolved takes (TRUST.md
// TCB-LIB-015): what a floating value is, whether a NaN, an infinity or finite,
// and the magnitude of a number, which a signed integer has only where its type
// holds it. A constant is the value Clang computes from its definition. Every
// other function of `<cmath>` computes outside the core's operations and is
// refused as any callee with no contract is.
namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::take;

namespace {

using K = source::RepresentationKind;

// Whether `function` is the function of the C library named `name`: declared in
// the global scope with C language linkage, a name [extern.names] reserves to
// the implementation there.
bool c_library_function(CXCursor function, const std::string& name) {
    if (clang_getCursorKind(bridge::enclosing_scope(function)) != CXCursor_TranslationUnit) {
        return false;
    }
    const std::string mangled = take(clang_Cursor_getMangling(function));
    return mangled == name || mangled == "_" + name;
}

bool floating(CXType type) {
    return type.kind == CXType_Float || type.kind == CXType_Double;
}

bool signed_integer(CXType type) {
    return type.kind == CXType_Int || type.kind == CXType_Long || type.kind == CXType_LongLong;
}

// The magnitude functions, and whether each takes an integer, a floating value or
// either. All but `abs` and `fabs` are the C library's, one type's each.
struct Magnitude {
    std::string_view name;
    bool integers;
    bool floats;
    bool overloaded;
};

constexpr auto kMagnitudes = std::to_array<Magnitude>({
    {.name = "abs", .integers = true, .floats = true, .overloaded = true},
    {.name = "fabs", .integers = false, .floats = true, .overloaded = true},
    {.name = "fabsf", .integers = false, .floats = true, .overloaded = false},
    {.name = "labs", .integers = true, .floats = false, .overloaded = false},
    {.name = "llabs", .integers = true, .floats = false, .overloaded = false},
});

// The members of `std::numeric_limits` that are values, all functions of no
// argument ([numeric.limits]). `signaling_NaN` is not one: the core has one NaN.
constexpr auto kLimits = std::to_array<std::string_view>(
    {"min", "max", "lowest", "epsilon", "round_error", "infinity", "quiet_NaN", "denorm_min"});

constexpr auto kBuiltins =
    std::to_array<std::string_view>({"__builtin_inf", "__builtin_inff", "__builtin_nan", "__builtin_nanf",
                                     "__builtin_huge_val", "__builtin_huge_valf"});

// Whether `function` is a static member of a specialization of the library's
// `numeric_limits`.
bool limits_member(CXCursor function) {
    if (clang_getCursorKind(function) != CXCursor_CXXMethod || clang_CXXMethod_isStatic(function) == 0) {
        return false;
    }
    const CXCursor owner = clang_getCursorSemanticParent(function);
    const CXCursor primary = clang_getSpecializedCursorTemplate(owner);
    return clang_Cursor_isNull(primary) == 0 && take(clang_getCursorSpelling(primary)) == "numeric_limits" &&
           in_std(clang_getCanonicalCursor(primary));
}

// The integer Clang computes for `cursor`, its bits where it is unsigned.
std::optional<std::int64_t> evaluated_integer(CXCursor cursor) {
    CXEvalResult evaluated = clang_Cursor_Evaluate(cursor);
    if (evaluated == nullptr) {
        return std::nullopt;
    }
    std::optional<std::int64_t> value;
    if (clang_EvalResult_getKind(evaluated) == CXEval_Int) {
        value = clang_EvalResult_isUnsignedInt(evaluated) != 0
                    ? static_cast<std::int64_t>(clang_EvalResult_getAsUnsigned(evaluated))
                    : static_cast<std::int64_t>(clang_EvalResult_getAsLongLong(evaluated));
    }
    clang_EvalResult_dispose(evaluated);
    return value;
}

} // namespace

std::optional<ValueCall> numeric_call(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr || clang_Cursor_getNumArguments(cursor) != 1) {
        return std::nullopt;
    }
    const CXCursor callee = clang_getCursorReferenced(cursor);
    if (clang_getCursorKind(callee) != CXCursor_FunctionDecl || clang_Cursor_getNumArguments(callee) != 1 ||
        clang_Cursor_isVariadic(callee) != 0) {
        return std::nullopt;
    }
    const std::string name = take(clang_getCursorSpelling(callee));
    const bool standard = standard_math_function(callee);
    const CXType taken =
        clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorType(clang_Cursor_getArgument(callee, 0))));
    const CXType returned = clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorResultType(callee)));
    ValueCall call{.model = K::None, .arguments = {clang_Cursor_getArgument(cursor, 0)}, .type = taken};
    if (standard && floating(taken) && returned.kind == CXType_Bool) {
        call.model = name == "isnan"      ? K::IsNan
                     : name == "isinf"    ? K::IsInf
                     : name == "isfinite" ? K::IsFinite
                                          : K::None;
        return call.model == K::None ? std::nullopt : std::optional{std::move(call)};
    }
    const auto* magnitude = std::ranges::find(kMagnitudes, name, &Magnitude::name);
    if (magnitude == kMagnitudes.end() || clang_equalTypes(taken, returned) == 0 ||
        !((magnitude->floats && floating(taken)) || (magnitude->integers && signed_integer(taken))) ||
        !((standard && magnitude->overloaded) || c_library_function(callee, name))) {
        return std::nullopt;
    }
    call.model = K::Magnitude;
    return call;
}

std::optional<Expr> numeric_constant(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr) {
        return std::nullopt;
    }
    const CXCursor callee = clang_getCursorReferenced(cursor);
    const std::string name = take(clang_getCursorSpelling(callee));
    const bool limit = std::ranges::contains(kLimits, std::string_view{name}) && limits_member(callee) &&
                       clang_Cursor_getNumArguments(cursor) == 0;
    const bool builtin = std::ranges::contains(kBuiltins, std::string_view{name}) &&
                         clang_getCursorKind(callee) == CXCursor_FunctionDecl &&
                         clang_getCursorKind(bridge::enclosing_scope(callee)) == CXCursor_TranslationUnit;
    if (!limit && !builtin) {
        return std::nullopt;
    }
    const Type type = convert_type(clang_getCursorType(cursor));
    if (!scalar_type(type)) {
        return std::nullopt;
    }
    if (type.kind == TypeKind::Float) {
        const auto encoded = evaluated_encoding(cursor, type);
        return encoded ? scalar_constant(type, static_cast<std::int64_t>(*encoded), cursor)
                       : unsupported_expression(cursor, encoded.error());
    }
    const std::optional<std::int64_t> value = evaluated_integer(cursor);
    return value ? scalar_constant(type, *value, cursor)
                 : unsupported_expression(cursor, "Clang could not compute the value of '" + name + "()'");
}

std::optional<CXCursor> expected_value(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr || clang_Cursor_getNumArguments(cursor) != 2) {
        return std::nullopt;
    }
    const CXCursor callee = clang_getCursorReferenced(cursor);
    if (clang_getCursorKind(callee) != CXCursor_FunctionDecl ||
        take(clang_getCursorSpelling(callee)) != "__builtin_expect" ||
        clang_getCursorKind(bridge::enclosing_scope(callee)) != CXCursor_TranslationUnit ||
        !evaluated_integer(clang_Cursor_getArgument(cursor, 1)).has_value()) {
        return std::nullopt;
    }
    return clang_Cursor_getArgument(cursor, 0);
}

std::optional<std::string> clause_refusal(const ValueCall& call) {
    const std::string name(source::describe_model(call.model));
    if (call.model == K::Magnitude && !floating(call.type)) {
        return "'" + name +
               "' of an integer owes that its type holds the result where it is evaluated, which a "
               "contract clause is not; state the comparison it stands for instead (SPEC.md ARITH-010)";
    }
    if (floating(call.type) && (call.model == K::Clamp || call.model == K::Min || call.model == K::Max)) {
        return "'" + name +
               "' of floating values owes that none is a NaN where it is evaluated, which a contract "
               "clause is not; state the bounds it needs instead (SPEC.md STDOBL-043)";
    }
    return std::nullopt;
}

Expr finite_in_clause(Expr finite, const Expr& value, CXCursor cursor) {
    const bool single = value.type.width == 32;
    const std::uint64_t greatest = single ? std::uint64_t{0x7F7F'FFFFU} : std::uint64_t{0x7FEF'FFFF'FFFF'FFFFU};
    const std::uint64_t least = greatest | (std::uint64_t{1} << (single ? 31U : 63U));
    const auto made = [&](decltype(Expr::node) node) {
        Expr expression;
        expression.type = finite.type;
        expression.location = presumed_location(clang_getCursorLocation(cursor));
        expression.node = std::move(node);
        return expression;
    };
    const auto bound = [&](std::uint64_t encoded) {
        Expr literal;
        literal.type = value.type;
        literal.location = presumed_location(clang_getCursorLocation(cursor));
        literal.node = Floating{FloatOperation::Literal, encoded, {}};
        return literal;
    };
    Expr above = made(Floating{FloatOperation::LessEqual, 0, {bound(least), value}});
    Expr below = made(Floating{FloatOperation::LessEqual, 0, {value, bound(greatest)}});
    Expr within = made(Binary{BinaryOp::And, {std::move(above), std::move(below)}});
    return made(Binary{BinaryOp::And, {std::move(finite), std::move(within)}});
}

} // namespace cppl::clangbridge::detail
