#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <functional>
#include <optional>
#include <span>
#include <vector>

namespace cppl::automation {

struct IntegerBounds {
    kernel::IntType type;
    kernel::Term low;
    kernel::Term high;
    kernel::ProofTerm below;
    kernel::ProofTerm above;
};

// What a use of the float lemma table needs of the proof search it runs in:
// the context, whose evaluation decides a closed premise; the premises in
// scope, the oldest first, restated at the current depth; the types of the
// binders in scope, the outermost first; and the search for a goal, which
// proves what a row is premised on.
struct FloatSearch {
    const kernel::Context* context = nullptr;
    std::function<std::vector<kernel::Proposition>()> premises;
    std::span<const kernel::Type> binders;
    std::function<std::optional<kernel::ProofTerm>(const kernel::Proposition&)> prove;
    std::function<std::optional<IntegerBounds>(const kernel::Term&)> integer_bounds;
};

// What one proof search has spent on rows: the rows instantiated, those whose
// premises are being proven around the current goal, the cases taken around it
// and the goals whose premises were decided (float_bounds.hpp).
struct FloatBudget {
    std::size_t uses = 0;
    std::size_t open = 0;
    std::size_t cases = 0;
    std::size_t decided = 0;
};

// Evidence for `goal` by a row of the kernel's float lemma table (RFC 0030,
// KERNEL.md 11), read from the table itself: a row whose conclusion states the
// goal once its quantifiers are instantiated, at terms matched from the goal
// and, for a quantifier its conclusion does not mention, from a premise in
// scope; each premise of the row is then a premise in scope or is proven by
// the search. A row is only ever used as the kernel states it, and the kernel
// checks the whole evidence: nothing about floating values is assumed here,
// and a goal no row and no premise reaches stays open. Bounded by `budget`.
[[nodiscard]] std::optional<kernel::ProofTerm> float_row_evidence(const kernel::Proposition& goal,
                                                                  const FloatSearch& search, FloatBudget& budget);

} // namespace cppl::automation
