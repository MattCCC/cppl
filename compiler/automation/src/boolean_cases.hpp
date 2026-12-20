#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "scope.hpp"

#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <set>
#include <vector>

namespace cppl::automation {

// Whether `target` is `inside` or occurs in it.
[[nodiscard]] bool occurs(const kernel::Term& inside, const kernel::Term& target);

// Adds `entry` to `available`, then each side of it by conjunction elimination,
// and so on down. A conjunction already there is not taken apart again, its
// sides being there already: a side supposed on its own, as a table's analysis
// does, costs one entry rather than its every part.
void offer_sides(InScope entry, Scope& available);

// Adds the index of every variable `term` mentions to `found`.
void variables_of(const kernel::Term& term, std::set<std::uint32_t>& found, bool observations = false);

// Adds to `found` the booleans `term` computes from: the variables `boolean`
// holds of, by index, boolean lookups, innermost comparisons, and each
// comparison or classification of floating values. False where `term` has
// another unknown.
[[nodiscard]] bool booleans_of(const kernel::Term& term, const std::function<bool(std::uint32_t)>& boolean,
                               std::vector<kernel::Term>& found);

// What a case analysis on a comparison needs of the proof search it runs in:
// the premises in scope, the oldest first, restated at the current depth; the
// search under one more premise, whose result is evidence for the implication
// from that premise; the search for a goal; and linear arithmetic over the
// premises in scope.
struct BooleanSearch {
    std::function<std::vector<kernel::Proposition>()> premises;
    std::function<std::optional<kernel::ProofTerm>(kernel::Proposition,
                                                   const std::function<std::optional<kernel::ProofTerm>()>&)>
        supposing;
    std::function<std::optional<kernel::ProofTerm>(const kernel::Proposition&)> prove;
    std::function<std::optional<kernel::ProofTerm>(const kernel::Proposition&)> arithmetic;
    bool split_membership_guards = true;
};

// What one proof search has spent on such case analyses: those opened, the
// premises restated, and the analyses open around the current goal; and on
// analyses over tables and over connected premises (tables.hpp): those begun,
// and whether one is open.
struct BooleanBudget {
    std::size_t splits = 0;
    std::size_t restated = 0;
    std::size_t open = 0;
    std::size_t tables = 0;
    bool tabling = false;
    std::size_t connected = 0;
    bool connecting = false;
};

// Runs `attempt` with no case analysis on a comparison opened inside it. The
// premise of an implication in scope is established this way: one that needs
// such an analysis is reached by the analysis on the premise's own comparison
// around the goal, and failing at each guard of a loop invariant
// `(i == first -> v == 0) && (i > first -> v >= 0)` alone would otherwise
// spend the budget that analysis needs.
[[nodiscard]] std::optional<kernel::ProofTerm> without_cases(
    BooleanBudget& budget, const std::function<std::optional<kernel::ProofTerm>()>& attempt);

// Evidence for `goal` from a premise that states something about a comparison
// as a value rather than as its truth: `int(r) == int(x > 0)`, the promoted
// equality a `bool` postcondition `result == (x > 0)` states (C++ [expr.eq],
// SPEC.md EXPR-007). Arithmetic reads such a comparison as an unknown zero or
// one, unrelated to the comparison it is, so the premise says nothing about `x`
// to it. Where a premise in scope decides the comparison, the premise is
// restated with the comparison's value in its place, by the kernel's equality
// elimination; where none does, cases are taken on the comparison by
// conditional elimination, each case deciding it. A goal that computes a
// comparison as a value, as `b + 7u` does a `bool` b C++ converts to an
// integer ([conv.prom]), is restated and taken cases on the same way. A
// comparison an implication in scope is premised on, `x < 10 -> r`, is taken
// cases on as well. Where no comparison closes the goal, cases are taken on a
// value a table of implications is premised on (`table_case_split`), then on the
// parts of the premises `&&` and `||` connect (`connected_case_split`).
// Nothing is assumed: each case supposes only what the kernel derives for it.
// Bounded by `budget`.
[[nodiscard]] std::optional<kernel::ProofTerm> boolean_case_split(const kernel::Proposition& goal,
                                                                  const BooleanSearch& search, BooleanBudget& budget);

} // namespace cppl::automation
