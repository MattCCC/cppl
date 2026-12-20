#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"

#include <optional>
#include <span>
#include <vector>

namespace cppl::automation {

// An equality restated by normalization of a definition at this scope.
// Search must supply evidence for the conversion of both endpoints.
[[nodiscard]] std::optional<kernel::Proposition> normalized_definition(const kernel::Context& context,
                                                                       const kernel::Eq& equality);

// An equality whose checked definitions expose a conditional value. The
// caller transports evidence between this form and the original endpoints.
[[nodiscard]] std::optional<kernel::Proposition> normalized_selection(const kernel::Context& context,
                                                                      const kernel::Eq& equality);

// A definitional equality exposing a selection in one endpoint
// of a compound goal, without moving a term out of its binder.
[[nodiscard]] std::optional<kernel::Eq> alternative_selection(const kernel::Context& context,
                                                              const kernel::Proposition& goal);

// The leftmost selection occurring in an equality, innermost first, if any.
// Its branches are what a case analysis puts in its place.
[[nodiscard]] std::optional<kernel::Term> first_selection(const kernel::Eq& equality, bool split_keys = true);

// A selection a case analysis on a goal takes, and whether it is the root of a
// selection among the counts of a shift: `select(k < m, a, b)` whose branches
// are again such selections on the same `k` or literals, which is how the core
// states `2^k` for a count `k` that is not a constant (`by_count` in
// `compiler/obligations/src/bits.cpp`).
struct Selection {
    kernel::Term term;
    // The count `k` where the selection is among counts.
    std::optional<kernel::Term> count;
};

// A case split on an equality, conjunction or disjunction takes
// the leftmost, innermost selection outside every selection among
// counts, and otherwise the leftmost such selection, whole. A selection among
// `n` counts taken from its root splits `n - 1` times, once for each of its
// conditions; taken from the innermost, each split would double the
// selections the next one is taken on. A selection among counts is one nesting
// another, or one on a count in `counting`, those whose selections are being
// taken cases on, whose last splits select between two literals.
[[nodiscard]] std::optional<Selection> selection_in(const kernel::Proposition& goal,
                                                    std::span<const kernel::Term> counting, bool split_keys = true);

// The distinct selections in `goal`, an equality or a disjunction of them,
// whose condition holds no selection, the outermost first: those whose
// condition the premises may decide on its own.
[[nodiscard]] std::vector<kernel::Term> decidable_selections(const kernel::Proposition& goal);

// The outermost selection in `goal`, an equality or a disjunction of them,
// leftmost first, whatever its condition holds.
[[nodiscard]] std::optional<kernel::Term> outermost_selection(const kernel::Proposition& goal);

// Whether a selection occurs in what `goal` concludes, under its quantifiers
// and premises and on either side of its conjunctions and disjunctions: a goal
// with none is never taken cases on by its selections.
[[nodiscard]] bool concludes_with_selection(const kernel::Proposition& goal);

} // namespace cppl::automation
