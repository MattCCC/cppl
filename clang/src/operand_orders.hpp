#pragma once

#include "cppl/clang/ast.hpp"
#include "effect_events.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "statements.hpp"

#include <cstddef>
#include <optional>
#include <vector>

// The operands of a full-expression C++ may evaluate before a call of the same
// one has returned (C++ [intro.execution], SPEC.md EXPR-002).
//
// The steps of a full-expression are lowered one after another, and what a call
// among them establishes by returning holds for whatever is lowered after it.
// C++ orders fewer of them: it may evaluate `a[i]` of `a[i] + b[m.step(i)]`
// before the call, so `a[i]` owes its bound where nothing of the call is known.
namespace cppl::clangbridge::detail {

// The operands of `effects` that owe something and that C++ may evaluate before
// a call one of the steps beside them makes, each due before the first of those
// steps. An operand holding steps of its own is listed whole: evaluated by
// itself, it lists its own operands in turn.
[[nodiscard]] std::vector<EarlyOperand> early_operands(const SideEffects& effects, const std::vector<ChosenArm>& chosen,
                                                       bool cxx17_or_later);

// `rest`, which lowers the steps from `step` on, and beside it one path for each
// of `early` due before that step. That path evaluates the operand from `locals`
// and ends there: what follows it, `rest` lowers. It is the second continuation
// of an edge that names no throwing site, since no exception leads to it.
[[nodiscard]] std::optional<Expr> beside_early(BodyLowering& body, const std::vector<EarlyOperand>& early,
                                               std::size_t step, const Locals& locals, unsigned depth,
                                               std::optional<Expr> rest);

} // namespace cppl::clangbridge::detail
