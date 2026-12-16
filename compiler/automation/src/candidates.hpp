#pragma once

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <optional>
#include <vector>

namespace cppl::automation {

// Every literal of a proposition, wherever it stands, in the order met.
struct Literals {
    std::vector<kernel::Literal> integers;
    std::vector<kernel::FloatLiteral> floats;
};

void collect_literals(const kernel::Proposition& root, Literals& literals);

// `value` as a term of `type`: an integer, or the canonical IEEE interchange
// bits of a float; nothing where the type has no such value.
[[nodiscard]] std::optional<kernel::Term> literal_at(const kernel::Type& type, kernel::Wide value);

// The integer or the bits a literal holds; nothing for any other term.
[[nodiscard]] std::optional<kernel::Wide> value_of_literal(const kernel::Term& literal);

// Adds `value` unless it is there already, is no value of `type` or would be
// one more than `most`.
void offer(std::vector<kernel::Wide>& candidates, const kernel::Type& type, kernel::Wide value, std::size_t most);

// The values a quantifier or an observation of `type` is tried at, at most
// `most` of them, the likeliest to refute a claim first; none for a type whose
// values are not literals.
[[nodiscard]] std::vector<kernel::Wide> candidates_for(const kernel::Type& type, const Literals& literals,
                                                       std::size_t most);

} // namespace cppl::automation
