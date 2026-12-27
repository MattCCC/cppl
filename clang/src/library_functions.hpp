#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <optional>
#include <vector>

// The functions of the standard library a verified body calls through a
// trusted summary of the value they return (SPEC.md STDOBL-043).
namespace cppl::clangbridge::detail {

// A call of a function of values of one arithmetic type `T` whose result a
// library summary states: `std::clamp(v, lo, hi)`, `std::min` and `std::max`
// of two values or of an initializer list, each without a comparison and over
// integers or floating values, `std::midpoint(a, b)` over integers, and the
// functions of one value numeric_functions.hpp lists. It is the function Clang
// resolved, recognized by declaration identity in the translation unit's
// namespace `std`, never by a spelling (SPEC.md STDMODEL-010).
struct ValueCall {
    source::RepresentationKind model = source::RepresentationKind::None;
    // The values it is handed, in order: the arguments, or the elements of the
    // one initializer list that is its argument.
    std::vector<CXCursor> arguments;
    // The type `T` the arguments are taken at, which a classification's result,
    // a `bool`, does not have.
    CXType type{CXType_Invalid, {nullptr, nullptr}};
};

std::optional<ValueCall> value_call(CXCursor cursor);

// Scalar calls with a write. Only evaluate() can request these summaries,
// since call_effects must supply the post-call versions of their arguments.
std::optional<Expr> scalar_transfer(CXCursor cursor, const Signature& signature, const Locals& locals);

// For mixed integer comparisons and algorithms, each argument keeps its
// own native type. For in_range, type is the destination of the query.
std::optional<ValueCall> computed_call(CXCursor cursor);
Expr computed_expression(const ValueCall& call, CXCursor cursor, const Signature& signature, const Locals& locals,
                         unsigned depth);

// Whether `declaration` is declared in the translation unit's namespace
// `std`, inline namespaces and linkage specifications being transparent.
bool in_std(CXCursor declaration);

// Whether `declaration` is the library's: it stands in a system header, and so
// does its definition where the unit has one. A name does not make a function
// the library's, for a program can declare or define one of its own under it.
bool system_declaration(CXCursor declaration);

// Whether `function` is the library's own of `std`, or of the namespace
// std::__math, from which libc++'s <cmath> exports some.
bool standard_math_function(CXCursor function);

// The value of such a call: a library call whose summary states it, and what
// it owes where it is evaluated (TRUST.md TCB-LIB-015); or of a constant the
// library states by a call. Nothing where the call is neither.
std::optional<Expr> library_value(CXCursor cursor, const Signature& signature, const Locals& locals, unsigned depth);

} // namespace cppl::clangbridge::detail
