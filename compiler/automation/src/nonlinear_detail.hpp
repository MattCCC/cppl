#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "refuter.hpp"

#include <cstddef>
#include <cstdint>
#include <map>
#include <memory>
#include <optional>
#include <span>
#include <tuple>
#include <utility>
#include <vector>

// What the nonlinear automation's two files share (nonlinear.hpp). Nothing
// here decides anything: each function proposes evidence, and the kernel
// checks every lemma when it is built and the whole proof when it is used.
namespace cppl::automation::detail {

// Evidence for a fact: a proof, held once for every fact drawn from it, and the
// conjunction eliminations that reach the fact from what it proves. A fact is
// copied, and the facts of a conjunction drawn, without copying the proof.
class Held {
  public:
    Held(kernel::ProofTerm proof) : root_(std::make_shared<Root>(Root{std::move(proof), {}})) {}

    // The evidence for one side of `whole`, the conjunction this is for.
    [[nodiscard]] Held side(std::shared_ptr<const kernel::Proposition> whole, bool right) const;

    [[nodiscard]] kernel::ProofTerm proof() const&;
    // The same, leaving nothing here, without a copy where no other fact holds
    // the proof.
    [[nodiscard]] kernel::ProofTerm proof() &&;
    // The eliminations from `from`, evidence for what the proof held proves.
    [[nodiscard]] kernel::ProofTerm reached(kernel::ProofTerm from) const;

    // The proof itself, of what it proves.
    [[nodiscard]] const kernel::ProofTerm& held() const {
        return root_->proof;
    }
    // What the proof held proves, where that is not the fact itself.
    [[nodiscard]] const kernel::Proposition* whole() const {
        return sides_.empty() ? nullptr : sides_.front().whole.get();
    }
    [[nodiscard]] bool shares(const Held& other) const {
        return root_ == other.root_;
    }
    // The nodes of the proof held, counted once, no further than one step or
    // one search may hold.
    [[nodiscard]] std::size_t size() const;

  private:
    struct Root {
        kernel::ProofTerm proof;
        std::optional<std::size_t> size;
    };
    struct Side {
        std::shared_ptr<const kernel::Proposition> whole;
        bool right = false;
    };

    std::shared_ptr<Root> root_;
    // Outermost conjunction first.
    std::vector<Side> sides_;
};

// A proposition stated where evidence is being built, with evidence for it
// there.
struct Known {
    kernel::Proposition proposition;
    Held evidence;
};

[[nodiscard]] kernel::Term literal(const kernel::IntType& type, kernel::Wide value);
[[nodiscard]] kernel::Term variable(std::uint32_t index);
[[nodiscard]] kernel::Term times(const kernel::IntType& type, kernel::Term lhs, kernel::Term rhs);
[[nodiscard]] kernel::Term minus(const kernel::IntType& type, kernel::Term lhs, kernel::Term rhs);
[[nodiscard]] kernel::Term converted(const kernel::IntType& type, kernel::Term operand);

// `lhs <= rhs` at `type`, stated as the comparison holding.
[[nodiscard]] kernel::Proposition at_most(const kernel::IntType& type, kernel::Term lhs, kernel::Term rhs);

// Whether linear arithmetic reads `proposition` as a fact: an equality at an
// integer type. The kernel refuses a step that cites any other, such as one of
// floating or of structured values.
[[nodiscard]] bool arithmetic_reads(const kernel::Proposition& proposition);

// `proposition` and, by conjunction elimination, each side of it.
void split(const kernel::Proposition& proposition, const Held& evidence, std::vector<Known>& into);

// Evidence for `goal`, an equality of integers or `False`, by one linear
// arithmetic step over the equalities among `facts`, whose certificate the
// untrusted refutation search proposes.
[[nodiscard]] std::optional<kernel::ProofTerm> linear(Refuter& refuter, std::span<const kernel::Type> binders,
                                                      std::span<const Known> facts, const kernel::Proposition& goal);

// Whether `linear` gives evidence for `goal`, without building it.
[[nodiscard]] bool follows(Refuter& refuter, std::span<const kernel::Type> binders, std::span<const Known> facts,
                           const kernel::Proposition& goal);

// Evidence for a conjunction of equalities, each side the evidence of a fact
// stating exactly it or a linear step over `facts`.
[[nodiscard]] std::optional<kernel::ProofTerm> establish(Refuter& refuter, std::span<const kernel::Type> binders,
                                                         std::span<const Known> facts, const kernel::Proposition& goal);

// A closed proposition together with evidence the kernel has accepted for it.
struct Lemma {
    kernel::Proposition statement;
    kernel::ProofTerm proof;
};

// `lemma` (or, given `proof`, the evidence for its statement standing here)
// used at `arguments`: each quantifier is eliminated at the next argument and
// each premise established by a linear step over `facts`, until a conclusion
// that is neither is reached. Nothing where a premise is not established.
[[nodiscard]] std::optional<Known> apply(Refuter& refuter, std::span<const kernel::Type> binders,
                                         std::span<const Known> facts, const kernel::Proposition& statement,
                                         kernel::ProofTerm proof, std::span<const kernel::Term> arguments);

// Monotonicity of a product over a bounded range (nonlinear_lemmas.cpp). For
// `type` T, constants C <= D of T and a count N:
//
//     forall z y : T. C <= y -> y <= z -> z <= D ->
//         forall n : U. n <= N -> X*C <= X*y && X*y <= X*z && X*z <= X*D
//
// where U is T and X is n for an unsigned T, and for a signed T, U is the
// unsigned type one bit narrower and X is n converted to T, its values 0 to
// max(T). Every product of a value of X's range and one of [C, D] is a value
// of T, so none of them wraps. The proof is unsigned induction on n.
struct Monotone {
    kernel::IntType type;
    kernel::Wide low = 0;
    kernel::Wide high = 0;
    kernel::Wide count = 0;

    friend auto operator<=>(const Monotone& lhs, const Monotone& rhs) {
        return std::tuple{lhs.type.width, lhs.type.signedness, lhs.low, lhs.high, lhs.count} <=>
               std::tuple{rhs.type.width, rhs.type.signedness, rhs.low, rhs.high, rhs.count};
    }
    friend bool operator==(const Monotone&, const Monotone&) = default;
};

// The product of two values each known to lie in a range: for `type` T and
// ranges [a1, b1], [a2, b2] (nonlinear_lemmas.cpp),
//
//     forall u v : T. a1 <= u -> u <= b1 -> a2 <= v -> v <= b2 ->
//         L <= u*v && u*v <= H
//         && (u-a1)*a2 <= (u-a1)*v && (u-a1)*v <= (u-a1)*b2
//         && (b1-u)*a2 <= (b1-u)*v && (b1-u)*v <= (b1-u)*b2
//
// where L and H are the least and greatest products of the ranges' ends. The
// last four are the four McCormick inequalities, each stated where it cannot
// wrap.
struct Rectangle {
    kernel::IntType type;
    kernel::Wide low1 = 0;
    kernel::Wide high1 = 0;
    kernel::Wide low2 = 0;
    kernel::Wide high2 = 0;

    friend auto operator<=>(const Rectangle& lhs, const Rectangle& rhs) {
        return std::tuple{lhs.type.width, lhs.type.signedness, lhs.low1, lhs.high1, lhs.low2, lhs.high2} <=>
               std::tuple{rhs.type.width, rhs.type.signedness, rhs.low1, rhs.high1, rhs.low2, rhs.high2};
    }
    friend bool operator==(const Rectangle&, const Rectangle&) = default;
};

// `lhs * rhs`, or nothing where it leaves the core's 128-bit integers.
[[nodiscard]] std::optional<kernel::Wide> product(kernel::Wide lhs, kernel::Wide rhs);

// An overflowed intermediate of interval propagation is *not* an arithmetic
// fact. It is an unavailable hint; the proof search falls back to type bounds
// and the kernel validates every bound it subsequently uses.
[[nodiscard]] inline std::optional<kernel::Wide> negated_bound(kernel::Wide value) noexcept {
    kernel::Wide result = 0;
    if (__builtin_sub_overflow(kernel::Wide{0}, value, &result)) {
        return std::nullopt;
    }
    return result;
}

// For coefficient*x <= rest, calculate floor(rest/coefficient) when the
// coefficient is positive, or ceil(rest/coefficient) when it is negative.
// This helper never divides by zero, negates Wide::min or overflows a bound.
// A missing bound is a refusal to guess, not a fact asserted about x.
[[nodiscard]] inline std::optional<kernel::Wide> constraint_bound(kernel::Wide rest,
                                                                  kernel::Wide coefficient) noexcept {
    if (coefficient == 0) {
        return std::nullopt;
    }
    const auto magnitude = coefficient < 0 ? negated_bound(coefficient) : std::optional<kernel::Wide>{coefficient};
    if (!magnitude) {
        return std::nullopt;
    }
    kernel::Wide quotient = kernel::divide(rest, *magnitude);
    if (rest < 0 && kernel::remainder(rest, *magnitude) != 0) {
        // Since the remainder is nonzero, a quotient of Wide::min is
        // impossible with a strictly positive divisor.
        --quotient;
    }
    return coefficient > 0 ? std::optional<kernel::Wide>{quotient} : negated_bound(quotient);
}

// The least and greatest products of the ends of two ranges, where every one
// of them fits the core's integers.
[[nodiscard]] std::optional<std::pair<kernel::Wide, kernel::Wide>> corners(const Rectangle& rectangle);

// Lemmas built on demand and kept for the search that asked for them. Each is
// checked by the kernel when it is built, and one the kernel refuses, or whose
// constants admit a product its type cannot hold, is never offered.
class Lemmas {
  public:
    explicit Lemmas(Refuter& refuter) : refuter_(refuter) {}

    [[nodiscard]] const Lemma* monotone(const Monotone& lemma);
    [[nodiscard]] const Lemma* rectangle(const Rectangle& lemma);

    // A square over a range of either sign, by cases on the sign:
    //     forall u : T. a <= u -> u <= b -> 0 <= u*u && u*u <= max(a*a, b*b)
    [[nodiscard]] const Lemma* square(const kernel::IntType& type, kernel::Wide low, kernel::Wide high);

    // Monotonicity in one factor, for a factor that is not negative:
    //     forall f g h : T. 0 <= f -> f <= N -> C <= g -> g <= h -> h <= D -> f*g <= f*h
    [[nodiscard]] const Lemma* ordered(const Monotone& lemma);

    // At @Z, forall a >= 0, forall n >= 0, 0 <= a*n.
    [[nodiscard]] const Lemma* natural_product();

  private:
    Refuter& refuter_;
    std::map<Monotone, std::optional<Lemma>> monotone_;
    std::map<Rectangle, std::optional<Lemma>> rectangles_;
    std::map<Rectangle, std::optional<Lemma>> squares_;
    std::map<Monotone, std::optional<Lemma>> ordered_;
    std::optional<Lemma> natural_product_;
};

} // namespace cppl::automation::detail
