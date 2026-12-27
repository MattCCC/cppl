#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"
#include "refuter.hpp"

#include <optional>
#include <span>

namespace cppl::automation {

// Evidence for `goal`, an equality of integers, where it states something about
// `a & b`, `a | b` or `a ^ b` of two unknown operands that linear arithmetic
// alone does not close.
//
// The core states `a & b` of two unknowns at an unsigned type of `w` bits as
// `sum(2^i * (bit_i(a) * bit_i(b)))` over every position `i`, where `bit_i(v)`
// is `(v / 2^i) % 2` and the top bit `v / 2^(w-1)`, `a | b` as
// `(a + b) - (a & b)` and `a ^ b` as `(a + b) - 2 * (a & b)` (`conjoined` and
// `combined` in `compiler/obligations/src/bits.cpp`). The kernel's arithmetic
// reads each product of two bits as an unknown and each bit as a remainder
// unrelated to the others, so it relates `a & b` neither to `a` nor to `b`.
//
// This search relates them by lemmas the kernel checks, over a block of
// positions whose weights sum to `c`, with `A`, `B` and `C` the weighted sums
// of the block's bits of `a`, of `b` and of their products:
//
//     C <= A  &&  C <= B  &&  B <= c  &&  A - C <= c - B
//
// It holds of one position by the McCormick inequalities of a product of two
// bits, the rectangle lemma of the nonlinear search at [0, 1] by [0, 1],
// scaled by the position's weight by its monotone lemma (nonlinear_detail.hpp),
// and of two adjacent blocks' sums, added, when it holds of each. The blocks
// are halved as the core sums them. A block's sum of the bits of `v` from
// position `lo` to `hi` is stated by quotients,
// `2^lo * (v / 2^lo) - 2^(hi+1) * (v / 2^(hi+1))`, and `v` itself for the
// whole: the kernel reads two adjacent blocks' sums, added, as the same
// polynomial as the merged block's, and a single position's as its weighted
// bit by the halving `q == 2 * (q / 2) + q % 2`. A last lemma, over unknowns
// in place of the sums, then states what the goal is about in the very terms
// the core does:
//
//     a & b <= a,  a & b <= b,  a <= a | b,  b <= a | b,  a ^ b <= a | b,
//     and a | b <= a + b where a <= max - b
//
// Where that closes nothing and the path bounds both operands below a power of
// two, the same blocks, in which every bit from that power's position on is
// zero, state that `a | b` is below it as well, and so `a ^ b`:
//
//     a | b <= 2^s - 1 where a <= 2^s - 1 and b <= 2^s - 1
//
// An operand that is itself such an operator of unknowns, as `x & y` is in
// `x & y & z`, has an unknown put in its place, of which what the lemmas state
// of the operand is supposed, so that no bit is stated of it.
//
// Every wrap these involve is decided inside a lemma over a few unknowns, so
// the goal's own step relates the same terms and decides none. The whole is one
// lemma for each type, and each `s` met, `forall a b`, kept in a bounded
// per-thread cache. Every goal that uses it carries its evidence. Within
// the proof, the lemmas and facts used more than once are supposed as
// hypotheses and discharged once, so that no evidence is copied into each step
// that uses it.
//
// Everything returned is a proposal: the kernel checks each lemma when it is
// built and the whole evidence when it is used, and nothing here is believed.
[[nodiscard]] std::optional<kernel::ProofTerm> bitwise_evidence(Refuter& refuter, std::span<const kernel::Type> binders,
                                                                std::span<const kernel::ArithmeticFact> facts,
                                                                const kernel::Proposition& goal);

// Up to four bounds of the same expression can share a quantified lemma.
[[nodiscard]] bool shared_bit_operand(const kernel::Proposition& goal);
[[nodiscard]] std::optional<kernel::ProofTerm> bitwise_conjunction(const kernel::Context& context,
                                                                   std::span<const kernel::Type> binders,
                                                                   std::span<const kernel::ArithmeticFact> facts,
                                                                   const kernel::Proposition& goal);

} // namespace cppl::automation
