#pragma once

#include "boolean_cases.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"

#include <functional>
#include <optional>

namespace cppl::automation {

// Evidence for a disjunctive `goal` by establishing one of its sides with
// `search`, or, where a decidability principle covers the sides
// (decidable_sides.hpp), by taking them as cases. `opening` is asked before
// each case analysis is opened and refuses it once the search's bound on them
// is spent.
//
// With `directed`, as in the decided-first pass (decided_cases.hpp), distinct
// values of one machine term are cases too, the sides those cases reach are
// tried by arithmetic alone, and `(a || b) || c` is taken cases on as
// `a || (b || c)`.
[[nodiscard]] std::optional<kernel::ProofTerm> disjunction_evidence(const kernel::Proposition& goal,
                                                                    const BooleanSearch& search,
                                                                    const std::function<bool()>& opening,
                                                                    bool directed);

} // namespace cppl::automation
