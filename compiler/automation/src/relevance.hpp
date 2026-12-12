#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"

#include <cstdint>
#include <set>
#include <vector>

namespace cppl::automation {

// Which of `facts` an arithmetic `goal` is connected to: a fact sharing a
// variable, or a member of one, with the goal or with a fact connected to it,
// and every fact that calls a definition. The others constrain only values the
// connected facts and the goal do not mention, so a refutation needs them only
// where they contradict one another, which a search attempting the connected
// facts first still finds by attempting all of them. This chooses what is
// tried, never what is accepted: the kernel checks whatever evidence results.
[[nodiscard]] std::vector<bool> connected_facts(const std::vector<kernel::ArithmeticFact>& facts,
                                                const kernel::Proposition& goal);

// Whether `term` occurs in an equality `goal` states, on either side of its
// conjunctions and disjunctions.
[[nodiscard]] bool named_by(const kernel::Proposition& goal, const kernel::Term& term);

// Adds the index of every variable an equality `goal` states mentions, on
// either side of its conjunctions and disjunctions, to `found`.
void variables_named(const kernel::Proposition& goal, std::set<std::uint32_t>& found);

// Whether `proposition` is an implication concluding that two terms `goal`
// names are equal: `m == 2 -> r == 28` for a goal relating `r` to `28`.
[[nodiscard]] bool bridges(const kernel::Proposition& proposition, const kernel::Proposition& goal);

// Whether the condition of `selection` mentions a variable in `named`.
[[nodiscard]] bool conditions_on(const kernel::Term& selection, const std::set<std::uint32_t>& named);

} // namespace cppl::automation
