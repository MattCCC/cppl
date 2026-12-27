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
#include <string>

namespace cppl::obligations::detail {

enum class BitOperation : std::uint8_t { And, Or, Xor };

// One digit of an unsigned machine value at a position below its width.
[[nodiscard]] kernel::Term unsigned_bit(const kernel::IntType& bits, const kernel::Term& value, std::uint16_t position);

// The most nodes the shift and bitwise operations of one value may state. The
// core states `&`, `|` and `^` of two unknown values over every bit position,
// and a constant mask over each run of its bits, so each restates its operands
// up to once per bit; a shift by an unknown count restates the count once per
// count it selects among. Nested, a term grows by the width at every level:
// four 64-bit operands of `&` would state millions of nodes, and the kernel's
// arithmetic check of a term this large exhausts memory. An operation that
// would take a value past this bound is refused before it is built: its claim
// stays unproven, and nothing is assumed in its place.
inline constexpr std::uint64_t kMaxBitTermNodes = std::uint64_t{1} << 16U;

// An upper bound on the nodes `bitwise(operation, type, lhs, rhs)` states,
// judged from its operands before any of it is built.
[[nodiscard]] std::uint64_t bitwise_nodes(BitOperation operation, const kernel::IntType& type, const kernel::Term& lhs,
                                          const kernel::Term& rhs);

// An upper bound on the nodes `shifted(left, every_operand, type, value, ...)`
// by `count` states, and on those of a left shift's overflow bound at `count`
// beside its value, judged likewise.
[[nodiscard]] std::uint64_t shift_nodes(bool left, bool every_operand, const kernel::IntType& type,
                                        const kernel::Term& value, const kernel::Term& count);

// Why a shift (`shift`) or bitwise operation is not built when the operations
// of its value would then state `nodes` nodes: nothing when that is within
// kMaxBitTermNodes.
[[nodiscard]] std::optional<std::string> oversized_bit_term(std::uint64_t stated, bool shift);

// The nodes of `term`, counted no further than `cap`.
[[nodiscard]] std::uint64_t term_nodes(const kernel::Term& term, std::uint64_t cap);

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
