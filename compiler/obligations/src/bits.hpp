#pragma once

// The C++ shift and bitwise operators stated with the core's ring primitives.
// No primitive of the core is a bit operation, and none is needed: each of
// these operators denotes a value the ring operations, the truncating quotient
// and its remainder state exactly (SPEC.md ARITH-005, EXPR-010, CONSTRUCT-021,
// CONSTRUCT-033 to CONSTRUCT-037). What C++ requires for the operator to be defined is owed
// separately, as an obligation (definedness.cpp).

#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstdint>
#include <functional>
#include <optional>

namespace cppl::obligations::detail {

enum class BitOperation : std::uint8_t { And, Or, Xor };

// The value of `term` where the core's normalization alone decides it to be a
// literal, and nothing otherwise.
[[nodiscard]] std::optional<kernel::Wide> constant_value(const kernel::Term& term);

// What `at(k)` states for the count `count` of a shift of a `width`-bit
// operand: `at(k)` itself where the count is the constant `k`, and otherwise
// the selection, by the count's value, among `at(0)` to `at(width - 1)`, the
// last standing also for every count the shift's own obligation excludes.
// Every `at(k)` is a term of `result`.
[[nodiscard]] kernel::Term by_count(const kernel::IntType& result, const kernel::IntType& count_type,
                                    const kernel::Term& count, std::uint16_t width,
                                    const std::function<kernel::Term(std::uint16_t)>& at);

// `value << count` (left) or `value >> count` at the promoted type `type`:
// the product with, or the truncating quotient by, `2^count` reduced into the
// type. That is C++'s value wherever the shift's obligations hold: a count in
// `0..width-1` and, for a signed type, a nonnegative operand and, shifting
// left, a result the type holds. With `every_operand`, C++20's shift, the
// count is all that is owed: the product reduced is C++20's left shift of
// every operand, and a signed right shift is the quotient rounded down.
[[nodiscard]] kernel::Term shifted(bool left, bool every_operand, const kernel::IntType& type,
                                   const kernel::Term& value, const kernel::IntType& count_type,
                                   const kernel::Term& count);

// `lhs & rhs`, `lhs | rhs` or `lhs ^ rhs` at the common type `type`, of two
// operands already converted to it. Each is exact for every operand value: the
// operation is computed over the operands' two's-complement bits, read as the
// unsigned type of the same width, and the result reduced back into `type`.
[[nodiscard]] kernel::Term bitwise(BitOperation operation, const kernel::IntType& type, const kernel::Term& lhs,
                                   const kernel::Term& rhs);

// The greatest value of `type` shifted right by `count` bits.
[[nodiscard]] kernel::Wide greatest_shifted(const kernel::IntType& type, std::uint16_t count);

} // namespace cppl::obligations::detail
