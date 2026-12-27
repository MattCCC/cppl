#include "bit_bounds_detail.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "nonlinear_detail.hpp"
#include "refuter.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <memory>
#include <optional>
#include <ranges>
#include <span>
#include <utility>
#include <vector>

namespace cppl::automation::detail::bit_bounds {

namespace {

k::Term divided(const k::IntType& type, k::Term value, Wide divisor) {
    return k::Term::primitive(k::PrimOp::Quotient, type, {std::move(value), detail::literal(type, divisor)});
}

// Bit `position` of `value` at the unsigned `type`, as the core states it
// (`bit` in compiler/obligations/src/bits.cpp).
k::Term bit(const k::IntType& type, const k::Term& value, std::uint16_t position) {
    k::Term down = position == 0 ? value : divided(type, value, power(position));
    if (position + 1 == type.width) {
        return down;
    }
    return k::Term::primitive(k::PrimOp::Remainder, type, {std::move(down), detail::literal(type, 2)});
}

k::Proposition equal(const k::IntType& type, k::Term lhs, k::Term rhs) {
    return k::Proposition::equality(k::Type{type}, std::move(lhs), std::move(rhs));
}

k::Term plus(const k::IntType& type, k::Term lhs, k::Term rhs) {
    return k::Term::primitive(k::PrimOp::AddWrap, type, {std::move(lhs), std::move(rhs)});
}

// `a | b` and `a ^ b` from `a & b`, as the core states them.
k::Term disjoined(const k::IntType& type, const k::Term& first, const k::Term& second, const k::Term& both) {
    return detail::minus(type, plus(type, first, second), both);
}

k::Term exclusive(const k::IntType& type, const k::Term& first, const k::Term& second, const k::Term& both) {
    return detail::minus(type, plus(type, first, second), detail::times(type, detail::literal(type, 2), both));
}

// Of a block of positions whose weights sum to `capacity`, with `first` and
// `second` the weighted sums of its bits of two values and `both` that of the
// products of those bits:
//
//     both <= first && both <= second && second <= capacity &&
//         first - both <= capacity - second
//
// Each difference is of a lesser value from a greater, so none wraps.
k::Proposition invariant(const k::IntType& type, const k::Term& both, const k::Term& first, const k::Term& second,
                         const k::Term& capacity) {
    return conjunction(detail::at_most(type, both, first),
                       conjunction(detail::at_most(type, both, second),
                                   conjunction(detail::at_most(type, second, capacity),
                                               detail::at_most(type, detail::minus(type, first, both),
                                                               detail::minus(type, capacity, second)))));
}

Known conjoined(Known left, Known right) {
    return Known{
        conjunction(std::move(left.proposition), std::move(right.proposition)),
        k::ProofTerm::conjunction_introduction(std::move(left.evidence).proof(), std::move(right.evidence).proof())};
}

// The invariant of a block of positions, where it is known, with `both` the
// sum of the products of its bits and `length` its count of positions.
struct Block {
    Known invariant;
    k::Term both;
    std::uint16_t length = 0;
};

// Two adjacent blocks a merge joins: the length of each, and how many of its
// positions may hold a set bit.
struct Shape {
    std::uint16_t lower = 0;
    std::uint16_t upper = 0;
    std::uint16_t lower_set = 0;
    std::uint16_t upper_set = 0;

    friend bool operator==(const Shape&, const Shape&) = default;
};

// What the core's bits of two values state of them, in the lemmas below, each
// built and checked by the kernel once for each type:
//
//     forall a b : T. C <= a && C <= b && a <= O && b <= O && X <= O &&
//         (a <= max - b -> O <= a + b)
//
// with `C`, `O` and `X` the core's `a & b`, `a | b` and `a ^ b`. It rests on
// the invariant of blocks of positions, each weighed from its own first
// position: a block of `n` positions from `lo` has capacity `2^n - 1`, and its
// sum of the bits of a value `v` is `v / 2^lo - 2^n * (v / 2^(lo+n))`, or
// `v / 2^lo` alone for a block that ends at the top position, so that of the
// sums only the sums of products, `a & b` and its parts, are large terms.
//
// Of two values below `2^s`, for an `s` less than the type's width, whose bits
// from position `s` on are therefore zero, the same blocks state instead
//
//     forall a b : T. a <= 2^s - 1 -> b <= 2^s - 1 ->
//         O <= 2^s - 1 && a <= O && b <= O && X <= O
//
// where the capacity of a block counts only its positions below `s`.
class Bounds {
  public:
    Bounds(Refuter& refuter, const k::IntType& type, std::uint16_t set)
        : refuter_(refuter),
          type_(type),
          set_(set),
          lemmas_(refuter) {}

    std::optional<detail::Lemma> build() {
        const auto top = static_cast<std::uint16_t>(type_.width - 1);
        const bool narrow = set_ < type_.width;
        auto leaf = build_leaf();
        auto clear = leaf && narrow ? build_clear(*leaf) : std::nullopt;
        auto halving = leaf ? build_halving() : std::nullopt;
        auto bounds = narrow ? build_narrow() : build_bounds();
        if (!halving || !bounds || (narrow && !clear)) {
            return std::nullopt;
        }
        std::vector<detail::Lemma> used;
        used.push_back(std::move(*leaf));
        used.push_back(std::move(*halving));
        if (clear) {
            used.push_back(std::move(*clear));
        }
        const std::size_t merged_from = used.size();
        // A merge lemma for each pair of blocks the halving meets.
        std::vector<Shape> shapes;
        shapes_of(0, top, shapes);
        for (const Shape& shape : shapes) {
            auto merge = build_merge(shape);
            if (!merge) {
                return std::nullopt;
            }
            used.push_back(std::move(*merge));
        }
        const k::Term first = detail::variable(1);
        const k::Term second = detail::variable(0);
        // What bounds the two values, where anything does, and then the lemmas
        // used at every position or merge, supposed once each, by cuts, the
        // last innermost.
        std::vector<k::Proposition> ranges;
        if (narrow) {
            ranges.push_back(detail::at_most(type_, first, capacity(set_)));
            ranges.push_back(detail::at_most(type_, second, capacity(set_)));
        }
        std::vector<k::Proposition> hypotheses = ranges;
        for (const detail::Lemma& lemma : used) {
            hypotheses.push_back(lemma.statement);
        }
        const std::vector<Known> in_scope = supposed(hypotheses);
        ranges_ = std::span{in_scope}.first(ranges.size());
        const std::span<const Known> lemmas = std::span{in_scope}.subspan(ranges.size());
        leaf_ = &lemmas[0];
        halving_ = &lemmas[1];
        clear_ = narrow ? &lemmas[2] : nullptr;
        merges_.clear();
        for (std::size_t index = 0; index < shapes.size(); ++index) {
            merges_.emplace_back(shapes[index], &lemmas[merged_from + index]);
        }
        const std::vector<k::Type> binders(2, k::Type{type_});
        auto all = block(binders, first, second, 0, top);
        if (!all) {
            return std::nullopt;
        }
        // Only the block invariant uses the local lemmas. Close its cuts
        // before expanding the final comparisons of the full bit sums.
        k::ProofTerm proof = std::move(all->invariant.evidence).proof();
        for (std::size_t index = used.size(); index-- > 0;) {
            proof =
                cut(used[index].statement, all->invariant.proposition, std::move(proof), std::move(used[index].proof));
        }
        const k::Term arguments[] = {first, second, all->both};
        const Known facts[] = {{std::move(all->invariant.proposition), std::move(proof)}};
        auto stated = exactly(bounds->statement, bounds->proof, arguments, facts);
        if (!stated) {
            return std::nullopt;
        }
        return checked(binders.size(), ranges, stated->proposition, std::move(stated->evidence).proof());
    }

  private:
    k::Term literal(Wide value) const {
        return detail::literal(type_, value);
    }

    // One position, from the bounds of its two bits:
    //
    //     forall u v : T. u <= 1 -> v <= 1 -> invariant(u * v, u, v, 1)
    //
    // from the McCormick inequalities of `u * v` at [0, 1] by [0, 1]
    // (nonlinear_detail.hpp), supposed by a cut so that their evidence is not
    // copied into each step that uses them.
    std::optional<detail::Lemma> build_leaf() {
        const detail::Lemma* rectangle = lemmas_.rectangle(detail::Rectangle{type_, 0, 1, 0, 1});
        if (rectangle == nullptr) {
            return std::nullopt;
        }
        const k::Term u = detail::variable(1);
        const k::Term v = detail::variable(0);
        const k::Term one = literal(1);
        const std::vector<k::Proposition> premises{detail::at_most(type_, u, one), detail::at_most(type_, v, one)};
        const k::Proposition conclusion = invariant(type_, detail::times(type_, u, v), u, v, one);
        const std::vector<k::Type> binders(2, k::Type{type_});
        const k::Term pair[] = {u, v};
        auto bits = detail::apply(refuter_, binders, supposed(premises), rectangle->statement, rectangle->proof, pair);
        if (!bits) {
            return std::nullopt;
        }
        Scope scope(premises);
        scope.suppose(bits->proposition, std::move(bits->evidence).proof());
        scope.destructure();
        auto under = detail::establish(refuter_, binders, scope.facts(), conclusion);
        return checked(binders.size(), premises, conclusion, std::move(scope).close(conclusion, std::move(under)));
    }

    // One position whose two bits are zero, as each from `set_` on is:
    //
    //     forall u v : T. u <= 0 -> v <= 0 -> invariant(u * v, u, v, 0)
    //
    // from the leaf lemma, by which `u * v <= u`.
    std::optional<detail::Lemma> build_clear(const detail::Lemma& leaf) {
        const k::Term u = detail::variable(1);
        const k::Term v = detail::variable(0);
        const k::Term none = capacity(0);
        const std::vector<k::Proposition> premises{detail::at_most(type_, u, none), detail::at_most(type_, v, none)};
        const k::Proposition conclusion = invariant(type_, detail::times(type_, u, v), u, v, none);
        const std::vector<k::Type> binders(2, k::Type{type_});
        const k::Term pair[] = {u, v};
        auto bits = detail::apply(refuter_, binders, supposed(premises), leaf.statement, leaf.proof, pair);
        if (!bits) {
            return std::nullopt;
        }
        Scope scope(premises);
        scope.suppose(bits->proposition, std::move(bits->evidence).proof());
        scope.destructure();
        auto under = detail::establish(refuter_, binders, scope.facts(), conclusion);
        return checked(binders.size(), premises, conclusion, std::move(scope).close(conclusion, std::move(under)));
    }

    // `x == 2 * h + r && r <= 1`, a value halved.
    k::Proposition halved(const k::Term& value, const k::Term& half, const k::Term& rest) const {
        return conjunction(equal(type_, value, plus(type_, detail::times(type_, literal(2), half), rest)),
                           detail::at_most(type_, rest, literal(1)));
    }

    // Every value halved, by the definitions of its quotient and remainder by
    // 2: forall x : T. halved(x, x / 2, x % 2)
    std::optional<detail::Lemma> build_halving() {
        const k::Term value = detail::variable(0);
        const k::Proposition conclusion = halved(value, divided(type_, value, 2),
                                                 k::Term::primitive(k::PrimOp::Remainder, type_, {value, literal(2)}));
        const k::Type binders[] = {k::Type{type_}};
        auto body = detail::establish(refuter_, binders, {}, conclusion);
        return body ? checked(1, {}, conclusion, std::move(*body)) : std::nullopt;
    }

    // How many of the positions `first` to `last` are below `set_`, so that a
    // value's bits there may be set.
    std::uint16_t settable(std::uint16_t first, std::uint16_t last) const {
        const auto end = std::min(static_cast<std::uint16_t>(last + 1), set_);
        return end > first ? static_cast<std::uint16_t>(end - first) : std::uint16_t{0};
    }

    // `2^n - 1`, the capacity of a block of `n` positions below `set_`.
    k::Term capacity(std::uint16_t length) const {
        return literal(power(length) - 1);
    }

    // `lower + 2^n * upper`, the sum of a block of positions whose first `n`
    // are summed by `lower` and the rest by `upper`.
    k::Term joined(const k::Term& lower, std::uint16_t length, const k::Term& upper) const {
        return plus(type_, lower, detail::times(type_, literal(power(length)), upper));
    }

    // The blocks `first` to `middle` and the positions after it to `last`.
    Shape shape_of(std::uint16_t first, std::uint16_t middle, std::uint16_t last) const {
        return Shape{static_cast<std::uint16_t>(middle - first + 1), static_cast<std::uint16_t>(last - middle),
                     settable(first, middle), settable(static_cast<std::uint16_t>(middle + 1), last)};
    }

    // The pairs of blocks the halving of the positions `first` to `last`
    // merges, each once.
    void shapes_of(std::uint16_t first, std::uint16_t last, std::vector<Shape>& shapes) const {
        if (first == last) {
            return;
        }
        const auto middle = static_cast<std::uint16_t>(first + ((last - first) / 2));
        const Shape shape = shape_of(first, middle, last);
        if (std::ranges::find(shapes, shape) == shapes.end()) {
            shapes.push_back(shape);
        }
        shapes_of(first, middle, shapes);
        shapes_of(static_cast<std::uint16_t>(middle + 1), last, shapes);
    }

    // Two adjacent blocks, the first of `n1` positions, of which `s1` and `s2`
    // are below `set_`:
    //
    //     forall A1 B1 A2 B2 C1 C2 : T.
    //         invariant(C1, A1, B1, 2^s1 - 1) && invariant(C2, A2, B2, 2^s2 - 1) ->
    //         invariant(C1 + 2^n1 * C2, A1 + 2^n1 * A2, B1 + 2^n1 * B2,
    //                   2^(s1+s2) - 1)
    //
    // Where the second block has any position below `set_`, every one of the
    // first is, so `s1` is `n1`.
    //
    // The sums of products, the only large terms, are its last arguments, so
    // that the propositions each step of its use restates are small until
    // they are reached.
    std::optional<detail::Lemma> build_merge(const Shape& shape) {
        const std::uint16_t lower = shape.lower;
        const k::Term lower_capacity = capacity(shape.lower_set);
        const k::Term upper_capacity = capacity(shape.upper_set);
        const k::Term first1 = detail::variable(5);
        const k::Term second1 = detail::variable(4);
        const k::Term first2 = detail::variable(3);
        const k::Term second2 = detail::variable(2);
        const k::Term both1 = detail::variable(1);
        const k::Term both2 = detail::variable(0);
        const std::vector<k::Proposition> premises{
            conjunction(invariant(type_, both1, first1, second1, lower_capacity),
                        invariant(type_, both2, first2, second2, upper_capacity))};
        const k::Proposition conclusion = invariant(
            type_, joined(both1, lower, both2), joined(first1, lower, first2), joined(second1, lower, second2),
            capacity(static_cast<std::uint16_t>(shape.lower_set + shape.upper_set)));
        const std::vector<k::Type> binders(6, k::Type{type_});
        Scope scope(premises);
        scope.destructure();
        // Each block's first sum is within its capacity, as its invariant
        // states: first <= capacity - second + both <= capacity.
        for (const auto& [first, bound] : {std::pair{first1, lower_capacity}, std::pair{first2, upper_capacity}}) {
            k::Proposition within = detail::at_most(type_, first, bound);
            auto evidence = detail::linear(refuter_, binders, scope.facts(), within);
            if (!evidence) {
                return std::nullopt;
            }
            scope.suppose(std::move(within), std::move(*evidence));
        }
        auto under = detail::establish(refuter_, binders, scope.facts(), conclusion);
        return checked(binders.size(), premises, conclusion, std::move(scope).close(conclusion, std::move(under)));
    }

    // What the invariant of every position states of the two values:
    //
    //     forall a b C : T. invariant(C, a, b, max) ->
    //         C <= a && C <= b && a <= O && b <= O && X <= O &&
    //         (a <= max - b -> O <= a + b)
    std::optional<detail::Lemma> build_bounds() {
        const k::Term first = detail::variable(2);
        const k::Term second = detail::variable(1);
        const k::Term both = detail::variable(0);
        const k::Term greatest = literal(k::maximum_value(type_));
        const std::vector<k::Proposition> premises{invariant(type_, both, first, second, greatest)};
        const k::Term either = disjoined(type_, first, second, both);
        const k::Proposition fits = detail::at_most(type_, first, detail::minus(type_, greatest, second));
        const k::Proposition summed = detail::at_most(type_, either, plus(type_, first, second));
        const k::Proposition bounded = conjunction(
            detail::at_most(type_, both, first),
            conjunction(
                detail::at_most(type_, both, second),
                conjunction(detail::at_most(type_, first, either),
                            conjunction(detail::at_most(type_, second, either),
                                        detail::at_most(type_, exclusive(type_, first, second, both), either)))));
        const std::vector<k::Type> binders(3, k::Type{type_});
        Scope stating(premises);
        stating.destructure();
        auto bounding = detail::establish(refuter_, binders, stating.facts(), bounded);
        auto stated = std::move(stating).close(bounded, std::move(bounding));
        std::vector<k::Proposition> fitting = premises;
        fitting.push_back(fits);
        Scope summing(fitting);
        summing.destructure();
        auto adding = detail::establish(refuter_, binders, summing.facts(), summed);
        auto sum = std::move(summing).close(summed, std::move(adding));
        if (!stated || !sum) {
            return std::nullopt;
        }
        return checked(binders.size(), premises, conjunction(bounded, implication(fits, summed)),
                       k::ProofTerm::conjunction_introduction(
                           std::move(*stated), k::ProofTerm::implication_introduction(fits, std::move(*sum))));
    }

    // What the invariant of every position states of two values below `2^s`:
    //
    // Keep the lower bounds and the XOR comparison with the upper bound.
    // All four follow from this one invariant, with no second bit proof.
    std::optional<detail::Lemma> build_narrow() {
        const k::Term first = detail::variable(2);
        const k::Term second = detail::variable(1);
        const k::Term both = detail::variable(0);
        const k::Term greatest = capacity(set_);
        const std::vector<k::Proposition> premises{invariant(type_, both, first, second, greatest)};
        const k::Term either = disjoined(type_, first, second, both);
        const k::Proposition conclusion = conjunction(
            detail::at_most(type_, either, greatest),
            conjunction(detail::at_most(type_, first, either),
                        conjunction(detail::at_most(type_, second, either),
                                    detail::at_most(type_, exclusive(type_, first, second, both), either))));
        const std::vector<k::Type> binders(3, k::Type{type_});
        Scope scope(premises);
        scope.destructure();
        auto under = detail::establish(refuter_, binders, scope.facts(), conclusion);
        return checked(binders.size(), premises, conclusion, std::move(scope).close(conclusion, std::move(under)));
    }

    // `value / 2^position`, or the value itself at position 0.
    k::Term quotient(const k::Term& value, std::uint16_t position) const {
        return position == 0 ? value : divided(type_, value, power(position));
    }

    // The sum of the bits of `value` at the positions `first` to `last`, each
    // weighed from `first`.
    k::Term sum(const k::Term& value, std::uint16_t first, std::uint16_t last) const {
        k::Term low = quotient(value, first);
        if (last + 1 == type_.width) {
            return low;
        }
        const auto next = static_cast<std::uint16_t>(last + 1);
        return detail::minus(
            type_, std::move(low),
            detail::times(type_, literal(power(static_cast<std::uint16_t>(next - first))), quotient(value, next)));
    }

    // `sum(value, p, p) == bit_p(value)` below the top position, where
    // `bit_p(value)` is the remainder of `q`, the value's quotient by 2^p, by
    // 2: `q` is twice its half and that remainder, by the halving lemma, and
    // its half is the quotient by 2^(p+1), by the definitions of the two
    // quotients. Put in place of `q` and of its half, which equality
    // elimination does, they leave two sides the kernel reads as the same
    // polynomial.
    std::optional<Known> unit(std::span<const k::Type> binders, const k::Term& value, std::uint16_t position) const {
        const k::Term whole = quotient(value, position);
        const k::Term half = divided(type_, whole, 2);
        const k::Term digit = bit(type_, value, position);
        const k::Term next = quotient(value, static_cast<std::uint16_t>(position + 1));
        const k::Term at[] = {whole};
        auto halves = exactly(halving_->proposition, halving_->evidence.proof(), at, {});
        if (!halves) {
            return std::nullopt;
        }
        k::ProofTerm doubling =
            k::ProofTerm::conjunction_elimination(halves->proposition, std::move(halves->evidence).proof(), false);
        const k::Term two = literal(2);
        const k::Term doubled = plus(type_, detail::times(type_, two, half), digit);
        // The motive, with its hole the innermost bound variable: every other
        // term is stated one binder further out.
        const auto lifted = [](const k::Term& term) {
            return k::shift(term, 1);
        };
        const k::Term hole = detail::variable(0);
        const k::Term twice_next = detail::times(type_, two, lifted(next));
        const k::Proposition outer = equal(type_, detail::minus(type_, hole, twice_next), lifted(digit));
        k::ProofTerm rewritten = k::ProofTerm::reflexivity();
        if (position > 0) {
            // Its half is the quotient by 2^(p+1).
            k::Proposition halved_is_next = equal(type_, half, next);
            auto shown = detail::linear(refuter_, binders, {}, halved_is_next);
            if (!shown) {
                return std::nullopt;
            }
            const k::Proposition inner = equal(
                type_, detail::minus(type_, plus(type_, detail::times(type_, two, hole), lifted(digit)), twice_next),
                lifted(digit));
            rewritten = k::ProofTerm::equality_elimination(k::Type{type_}, half, next, inner, std::move(*shown),
                                                           std::move(rewritten));
        }
        k::ProofTerm evidence = k::ProofTerm::equality_elimination(k::Type{type_}, whole, doubled, outer,
                                                                   std::move(doubling), std::move(rewritten));
        return Known{k::instantiate(outer, whole), std::move(evidence)};
    }

    // The invariant of the positions `first` to `last` of the two values,
    // halved as the core sums them (`sum` in compiler/obligations/src/bits.cpp).
    std::optional<Block> block(std::span<const k::Type> binders, const k::Term& lhs, const k::Term& rhs,
                               std::uint16_t first, std::uint16_t last) const {
        if (first == last) {
            return leaf(binders, lhs, rhs, first);
        }
        const auto middle = static_cast<std::uint16_t>(first + ((last - first) / 2));
        const auto upper_first = static_cast<std::uint16_t>(middle + 1);
        auto lower = block(binders, lhs, rhs, first, middle);
        auto upper = lower ? block(binders, lhs, rhs, upper_first, last) : std::nullopt;
        if (!upper) {
            return std::nullopt;
        }
        const auto merge = std::ranges::find(merges_, shape_of(first, middle, last), &Merge::first);
        if (merge == merges_.end()) {
            return std::nullopt;
        }
        const k::Term arguments[] = {sum(lhs, first, middle),
                                     sum(rhs, first, middle),
                                     sum(lhs, upper_first, last),
                                     sum(rhs, upper_first, last),
                                     lower->both,
                                     upper->both};
        const Known facts[] = {conjoined(std::move(lower->invariant), std::move(upper->invariant))};
        auto merged = exactly(merge->second->proposition, merge->second->evidence.proof(), arguments, facts);
        if (!merged) {
            return std::nullopt;
        }
        // The two blocks' sums of a value's bits, joined, are the merged
        // block's: the quotient at the blocks' meeting cancels, so the kernel
        // reads the two as the same polynomial.
        const auto length = static_cast<std::uint16_t>(lower->length + upper->length);
        const k::Term both = joined(lower->both, lower->length, upper->both);
        const k::Term first_sum = sum(lhs, first, last);
        const k::Term second_sum = sum(rhs, first, last);
        const k::Term first_joined = joined(arguments[0], lower->length, arguments[2]);
        const k::Term second_joined = joined(arguments[1], lower->length, arguments[3]);
        const auto lifted = [](const k::Term& term) {
            return k::shift(term, 1);
        };
        const k::Term hole = detail::variable(0);
        const k::Term bound = capacity(settable(first, last));
        k::ProofTerm restated = k::ProofTerm::equality_elimination(
            k::Type{type_}, first_sum, first_joined, invariant(type_, lifted(both), hole, lifted(second_joined), bound),
            k::ProofTerm::reflexivity(), std::move(merged->evidence).proof());
        restated = k::ProofTerm::equality_elimination(k::Type{type_}, second_sum, second_joined,
                                                      invariant(type_, lifted(both), lifted(first_sum), hole, bound),
                                                      k::ProofTerm::reflexivity(), std::move(restated));
        return Block{Known{invariant(type_, both, first_sum, second_sum, bound), std::move(restated)}, both, length};
    }

    // The invariant of one position, from the leaf lemma at the two bits
    // there, or the lemma of two zero bits from `set_` on, with the bits
    // restated as the sums of the position.
    std::optional<Block> leaf(std::span<const k::Type> binders, const k::Term& lhs, const k::Term& rhs,
                              std::uint16_t position) const {
        const k::Term first_bit = bit(type_, lhs, position);
        const k::Term second_bit = bit(type_, rhs, position);
        // Each bit's bound by 1 the definition of its quotient or remainder
        // decides, and its bound by 0 that of the value with them.
        const bool clear = position >= set_;
        const Known& lemma = clear ? *clear_ : *leaf_;
        const k::Term arguments[] = {first_bit, second_bit};
        auto used = detail::apply(refuter_, binders, clear ? ranges_ : std::span<const Known>{}, lemma.proposition,
                                  lemma.evidence.proof(), arguments);
        if (!used) {
            return std::nullopt;
        }
        const k::Term both = detail::times(type_, first_bit, second_bit);
        if (position + 1 == type_.width) {
            // At the top position the bit is the quotient itself, so the sum
            // is already stated by it.
            return Block{std::move(*used), both, 1};
        }
        auto first = unit(binders, lhs, position);
        auto second = first ? unit(binders, rhs, position) : std::nullopt;
        if (!second) {
            return std::nullopt;
        }
        const k::Term first_sum = sum(lhs, position, position);
        const k::Term second_sum = sum(rhs, position, position);
        const auto lifted = [](const k::Term& term) {
            return k::shift(term, 1);
        };
        const k::Term hole = detail::variable(0);
        const k::Term bound = capacity(settable(position, position));
        const k::Proposition first_motive = invariant(type_, lifted(both), hole, lifted(second_bit), bound);
        const k::Proposition second_motive = invariant(type_, lifted(both), lifted(first_sum), hole, bound);
        k::ProofTerm restated =
            k::ProofTerm::equality_elimination(k::Type{type_}, first_sum, first_bit, first_motive,
                                               std::move(first->evidence).proof(), std::move(used->evidence).proof());
        restated = k::ProofTerm::equality_elimination(k::Type{type_}, second_sum, second_bit, second_motive,
                                                      std::move(second->evidence).proof(), std::move(restated));
        return Block{Known{invariant(type_, both, first_sum, second_sum, bound), std::move(restated)}, both, 1};
    }

    // The lemma `forall (binders). premises -> conclusion` with evidence from
    // `body`, evidence for the conclusion where the premises are hypotheses,
    // where the kernel accepts it.
    std::optional<detail::Lemma> checked(std::size_t binders, const std::vector<k::Proposition>& premises,
                                         const k::Proposition& conclusion, k::ProofTerm body) const {
        k::Proposition statement = conclusion;
        for (const auto& premise : premises | std::views::reverse) {
            statement = implication(premise, std::move(statement));
            body = k::ProofTerm::implication_introduction(premise, std::move(body));
        }
        for (std::size_t index = 0; index < binders; ++index) {
            statement = k::Proposition::for_all(k::Type{type_}, std::move(statement));
            body = k::ProofTerm::forall_introduction(k::Type{type_}, std::move(body));
        }
        if (!k::check(refuter_.context(), statement, body, k::CoreLimits{})) {
            return std::nullopt;
        }
        return detail::Lemma{std::move(statement), std::move(body)};
    }

    std::optional<detail::Lemma> checked(std::size_t binders, const std::vector<k::Proposition>& premises,
                                         const k::Proposition& conclusion, std::optional<k::ProofTerm> body) const {
        return body ? checked(binders, premises, conclusion, std::move(*body)) : std::nullopt;
    }

    Refuter& refuter_;
    k::IntType type_;
    // How many of the lowest positions may hold a set bit of either value: the
    // type's width where nothing bounds them.
    std::uint16_t set_;
    detail::Lemmas lemmas_;
    using Merge = std::pair<Shape, const Known*>;
    std::span<const Known> ranges_;
    const Known* leaf_ = nullptr;
    const Known* halving_ = nullptr;
    const Known* clear_ = nullptr;
    std::vector<Merge> merges_;
};

} // namespace

// The bounds lemma for `type` of two values whose bits from position `set` on
// are zero, or of any two where `set` is the type's width. Each proof can
// hold thousands of terms. Retain at most four, enough for the four usual
// machine widths. Each use still submits the whole proof to the kernel.
std::shared_ptr<const detail::Lemma> bounds_lemma(const k::IntType& type, std::uint16_t set) {
    struct Entry {
        k::IntType type;
        std::uint16_t set;
        std::shared_ptr<const detail::Lemma> lemma;
    };
    constexpr std::size_t max_lemmas = 4;
    thread_local std::deque<Entry> built;
    for (const Entry& entry : built) {
        if (entry.type == type && entry.set == set) {
            return entry.lemma;
        }
    }

    // Closed lemmas have no definitions. Give every build the same empty
    // context and fresh search state so that eviction cannot affect a
    // caller's budgets, valuations or evidence.
    const k::Context empty;
    Refuter isolated(empty);
    auto answer = Bounds(isolated, type, set).build();
    if (!answer) {
        return nullptr;
    }
    if (built.size() == max_lemmas) {
        built.pop_front();
    }
    built.push_back(Entry{type, set, std::make_shared<const detail::Lemma>(std::move(*answer))});
    return built.back().lemma;
}

} // namespace cppl::automation::detail::bit_bounds
