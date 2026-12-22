#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "refinement_scope.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <optional>
#include <vector>

// The proof-only mathematical integers `@Z` and `@N` as the bridge reads them
// (SPEC.md 19.1), documented in domains.cpp.
namespace cppl::clangbridge::detail {

// Whether a canonical type is one of the two domains the projector declared for
// the analysis text, and which: true for `@N`, false for `@Z`.
std::optional<bool> mathematical_domain(CXType canonical);

// The type of a value of `@N`, when `natural`, or of `@Z`: the integers of
// width 0, at their nonnegative values for `@N`.
Type domain_type(bool natural);

// The analysis-only collection templates, recovered by their resolved template
// declaration rather than a substring of the printed C++ type.
std::optional<Type> collection_type(CXType written, unsigned depth, const RefinementScope* known,
                                    CXCursor owner = clang_getNullCursor(), const Signature* scope = nullptr);

// A resolved call to a generated proof-only intrinsic, or an identity copy
// of an analysis-only collection. The same predicate is used by ghost audit
// and expression lowering; no ordinary runtime function can opt into it.
// Whether `cursor` is declared in the projector's own `$math`, whose members are
// declared for analysis and never defined.
[[nodiscard]] bool mathematical_namespace(CXCursor cursor);
[[nodiscard]] bool mathematical_intrinsic_call(CXCursor cursor);
[[nodiscard]] bool same_math_value_type(const Type& left, const Type& right);

// The expression a domain operation, a conversion into a domain, or a cast out
// of one denotes, or nothing when the cursor is none of them.
std::optional<Expr> domain_expression(CXCursor cursor, const Signature& signature, const Locals& locals,
                                      unsigned depth);

// Whether the declaration `declaration` of a variable writes `constexpr`.
bool declared_constexpr(CXCursor declaration);

// Whether C++ checks the initializer of the constant `variable` to be a
// constant expression, so that the value Clang computes for it is the one it
// holds.
bool initializer_is_checked(CXCursor variable);

} // namespace cppl::clangbridge::detail
