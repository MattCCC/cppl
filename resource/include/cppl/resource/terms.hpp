#pragma once

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <optional>

namespace cppl::resource {

// The terms and propositions the resource rules build (SPEC.md MEM-017,
// MEM-018). Every bound, offset and extent is a term of the mathematical
// integers `@Z`, so no rule's arithmetic wraps.
//
// A producer builds the terms a rule compares with the same functions the
// checker uses, so the two agree on their spelling: `plus` and `times` fold two
// literals, and drop an added zero or a multiplied one, and nothing else.
// The checker compares terms by their spelling and never by their value;
// whatever spelling differs is owed as a proposition (MEM-020).

// The literals no fold produces past: two literals within it fold, and their
// sum or product stays within the kernel's bound on `@Z` (kernel/types.hpp).
inline constexpr kernel::Wide kFoldBound = kernel::Wide{1} << 62U;

[[nodiscard]] kernel::Term integer(kernel::Wide value);

// The value of a literal of `@Z`, or nothing for any other term.
[[nodiscard]] std::optional<kernel::Wide> integer_value(const kernel::Term& term);

[[nodiscard]] kernel::Term plus(kernel::Term left, kernel::Term right);
[[nodiscard]] kernel::Term times(kernel::Term left, kernel::Term right);

// `left <= right`, `left < right` and `left == right` over `@Z`.
[[nodiscard]] kernel::Proposition at_most(const kernel::Term& left, const kernel::Term& right);
[[nodiscard]] kernel::Proposition below(const kernel::Term& left, const kernel::Term& right);
[[nodiscard]] kernel::Proposition equal(const kernel::Term& left, const kernel::Term& right);

// What a rule owes for each comparison: nothing where the spelling settles it
// -- the two terms are one, or both are literals that satisfy it -- and the
// proposition otherwise. A comparison the literals falsify is owed, and can be
// met only by a context that is itself contradictory.
[[nodiscard]] std::optional<kernel::Proposition> owe_at_most(const kernel::Term& left, const kernel::Term& right);
[[nodiscard]] std::optional<kernel::Proposition> owe_below(const kernel::Term& left, const kernel::Term& right);
[[nodiscard]] std::optional<kernel::Proposition> owe_equal(const kernel::Term& left, const kernel::Term& right);

} // namespace cppl::resource
