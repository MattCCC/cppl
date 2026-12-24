#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/types.hpp"
#include "refuter.hpp"

#include <cstddef>
#include <span>
#include <vector>

namespace cppl::automation {

// Facts derived at most, per scope, by `converted_boolean_facts`.
inline constexpr std::size_t kMaxConvertedBooleanFacts = 16;

// SPEC: ARITH-008, EQ-007. A Boolean converted to an integer type is 0 or 1
// there, and the two results differ at every width, so an equality of two
// converted Booleans, `T(a) == T(b)`, is the equivalence of `a` and `b`, and
// `T(a) != T(b)` makes them opposite. Where `known` states one of them as a
// truth value, this is the other one's value, each with evidence built from
// the kernel's own rules: cases on the other Boolean, the stated values
// substituted by equality elimination, and the impossible case refuted by
// linear arithmetic. Nothing is assumed; the kernel checks every step where
// a proof cites the fact. Booleans that are a negation or an integer
// equality state their truth otherwise and are left out.
//
// Nor is a negation left unread that is converted and compared with a constant:
// `T(!b) != 0`, as the condition `static_cast<long>(!b)` states it, is the value
// of `b`, found by the same cases on it.
[[nodiscard]] std::vector<kernel::ArithmeticFact> converted_boolean_facts(
    Refuter& refuter, std::span<const kernel::Type> binders, const std::vector<kernel::ArithmeticFact>& known);

} // namespace cppl::automation
