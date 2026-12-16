#include "bit_bounds.hpp"

#include "cppl/kernel/arithmetic.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "nonlinear_detail.hpp"
#include "refuter.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <optional>
#include <ranges>
#include <span>
#include <tuple>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;
using Wide = k::Wide;
using detail::Known;

// Pairs of operands related for one goal. Each costs a few linear steps per
// bit, so the bound keeps a goal with many from growing the search.
constexpr std::size_t kMaxPairs = 4;
// Nodes of an operand related. The lemma is stated of each operand's bits, so
// an operand that is itself `&`, `|` or `^` of unknowns, stated over every bit
// of its own, would be restated once for each: three 64-bit operands of `&`
// took minutes and gigabytes before failing. Such an operand is related as an
// unknown in its place (`generalized`).
constexpr std::size_t kMaxOperandNodes = 64;
// Operands one goal has an unknown put in place of, each at the cost of the
// bounds of what it was.
constexpr std::size_t kMaxGeneralized = 4;

// Whether `term` has at most `budget` nodes, which it spends.
bool within(const k::Term& term, std::size_t& budget) {
    if (budget == 0) {
        return false;
    }
    --budget;
    return std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.arguments; }) {
                return std::ranges::all_of(node.arguments,
                                           [&](const k::Term& argument) { return within(argument, budget); });
            } else {
                return true;
            }
        },
        term.node);
}

bool small(const k::Term& term) {
    std::size_t budget = kMaxOperandNodes;
    return within(term, budget);
}

Wide power(std::uint16_t exponent) {
    return Wide{1} << exponent;
}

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

std::optional<Wide> literal_of(const k::Term& term) {
    const auto* literal = std::get_if<k::Literal>(&term.node);
    return literal != nullptr ? std::optional{k::literal_integer(*literal)} : std::nullopt;
}

struct Bit {
    k::Term operand;
    std::uint16_t position = 0;
};

// The operand and position of a factor of the shape `bit` states.
std::optional<Bit> read_bit(const k::IntType& type, const k::Term& factor) {
    const auto* primitive = std::get_if<k::Prim>(&factor.node);
    if (primitive == nullptr || !(primitive->type == type) || primitive->arguments.size() != 2) {
        return std::nullopt;
    }
    const auto divisor = literal_of(primitive->arguments[1]);
    const auto top = static_cast<std::uint16_t>(type.width - 1);
    if (primitive->op == k::PrimOp::Quotient && divisor && *divisor == power(top)) {
        return Bit{primitive->arguments[0], top};
    }
    if (primitive->op != k::PrimOp::Remainder || !divisor || *divisor != 2) {
        return std::nullopt;
    }
    const k::Term& inner = primitive->arguments[0];
    if (const auto* quotient = std::get_if<k::Prim>(&inner.node);
        quotient != nullptr && quotient->op == k::PrimOp::Quotient && quotient->type == type) {
        const auto by = literal_of(quotient->arguments[1]);
        for (std::uint16_t position = 1; by && position < top; ++position) {
            if (*by == power(position)) {
                return Bit{quotient->arguments[0], position};
            }
        }
    }
    return Bit{inner, 0};
}

// Two operands whose bits a goal multiplies, and the positions it does so at.
struct Pair {
    k::IntType type;
    k::Term first;
    k::Term second;
    std::vector<bool> positions;
};

void note(const k::IntType& type, const k::Monomial& monomial, std::vector<Pair>& pairs) {
    if (monomial.factors.size() != 2 || type.signedness != k::Signedness::Unsigned || type.width < 2) {
        return;
    }
    const auto lhs = read_bit(type, monomial.factors[0]);
    const auto rhs = read_bit(type, monomial.factors[1]);
    if (!lhs || !rhs || lhs->position != rhs->position || !small(lhs->operand) || !small(rhs->operand)) {
        return;
    }
    auto found = std::ranges::find_if(pairs, [&](const Pair& pair) {
        return pair.type == type && ((pair.first == lhs->operand && pair.second == rhs->operand) ||
                                     (pair.first == rhs->operand && pair.second == lhs->operand));
    });
    if (found == pairs.end()) {
        if (pairs.size() == kMaxPairs) {
            return;
        }
        pairs.push_back(Pair{type, lhs->operand, rhs->operand, std::vector<bool>(type.width, false)});
        found = pairs.end() - 1;
    }
    found->positions[lhs->position] = true;
}

// The pairs of operands whose bits a normal term multiplies.
void collect(const k::Term& term, std::vector<Pair>& pairs) {
    if (const auto* primitive = std::get_if<k::Prim>(&term.node)) {
        if (k::is_arithmetic(primitive->op) && k::is_machine(primitive->type)) {
            if (const auto read = k::polynomial(term, primitive->type, k::CoreLimits{})) {
                for (const k::Monomial& monomial : read->monomials) {
                    note(primitive->type, monomial, pairs);
                    for (const k::Term& factor : monomial.factors) {
                        collect(factor, pairs);
                    }
                }
                return;
            }
        }
        for (const k::Term& argument : primitive->arguments) {
            collect(argument, pairs);
        }
    } else if (const auto* call = std::get_if<k::Call>(&term.node)) {
        for (const k::Term& argument : call->arguments) {
            collect(argument, pairs);
        }
    }
}

k::Proposition implication(k::Proposition premise, k::Proposition conclusion) {
    return k::Proposition::implication(std::move(premise), std::move(conclusion));
}

k::Proposition conjunction(k::Proposition left, k::Proposition right) {
    return k::Proposition::conjunction(std::move(left), std::move(right));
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

// The premises as facts where they are hypotheses, the last innermost, each
// also split into its conjuncts.
std::vector<Known> supposed(const std::vector<k::Proposition>& premises) {
    std::vector<Known> facts;
    for (std::size_t index = 0; index < premises.size(); ++index) {
        detail::split(
            premises[index],
            k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises.size() - 1 - index)}),
            facts);
    }
    return facts;
}

// Evidence for `goal` from `under`, evidence for it where `premise` is the
// innermost hypothesis, and `evidence` for the premise: the premise's evidence
// then appears once, however often `under` uses it.
k::ProofTerm cut(const k::Proposition& premise, const k::Proposition& goal, k::ProofTerm under, k::ProofTerm evidence) {
    return k::ProofTerm::implication_elimination(implication(premise, goal),
                                                 k::ProofTerm::implication_introduction(premise, std::move(under)),
                                                 std::move(evidence));
}

// The hypotheses in scope, outermost first, and the cuts that put the later
// ones there. Each conjunction is eliminated once, by a cut that supposes its
// two sides, so that the steps that use a conjunct name a hypothesis rather
// than restate the conjunction it was drawn from.
class Scope {
  public:
    explicit Scope(std::vector<k::Proposition> hypotheses) : hypotheses_(std::move(hypotheses)) {}

    // `proposition`, with `evidence` for it here, as the innermost hypothesis.
    void suppose(k::Proposition proposition, k::ProofTerm evidence) {
        cuts_.push_back(Cut{proposition, std::move(evidence)});
        hypotheses_.push_back(std::move(proposition));
    }

    [[nodiscard]] std::size_t size() const {
        return hypotheses_.size();
    }

    [[nodiscard]] const k::Proposition& at(std::size_t position) const {
        return hypotheses_[position];
    }

    [[nodiscard]] k::ProofTerm hypothesis(std::size_t position) const {
        return k::ProofTerm::hypothesis(
            k::HypothesisIndex{static_cast<std::uint32_t>(hypotheses_.size() - 1 - position)});
    }

    // The two sides of every conjunction in scope, supposed, and theirs.
    void destructure() {
        for (std::size_t position = 0; position < hypotheses_.size(); ++position) {
            if (const auto* both = std::get_if<k::And>(&hypotheses_[position].node)) {
                const k::Proposition whole = hypotheses_[position];
                k::Proposition left = *both->left;
                k::Proposition right = *both->right;
                suppose(std::move(left), k::ProofTerm::conjunction_elimination(whole, hypothesis(position), false));
                suppose(std::move(right), k::ProofTerm::conjunction_elimination(whole, hypothesis(position), true));
            }
        }
    }

    // Every hypothesis in scope but a conjunction, as a fact.
    [[nodiscard]] std::vector<Known> facts() const {
        std::vector<Known> facts;
        for (std::size_t position = 0; position < hypotheses_.size(); ++position) {
            if (!std::holds_alternative<k::And>(hypotheses_[position].node)) {
                facts.push_back(Known{hypotheses_[position], hypothesis(position)});
            }
        }
        return facts;
    }

    // Evidence for `goal`, from `under`, evidence for it where every
    // hypothesis is in scope, inside the cuts that put the supposed ones there.
    [[nodiscard]] k::ProofTerm close(const k::Proposition& goal, k::ProofTerm under) && {
        for (Cut& made : cuts_ | std::views::reverse) {
            under = cut(made.proposition, goal, std::move(under), std::move(made.evidence));
        }
        return under;
    }

    [[nodiscard]] std::optional<k::ProofTerm> close(const k::Proposition& goal, std::optional<k::ProofTerm> under) && {
        return under ? std::optional{std::move(*this).close(goal, std::move(*under))} : std::nullopt;
    }

  private:
    struct Cut {
        k::Proposition proposition;
        k::ProofTerm evidence;
    };

    std::vector<k::Proposition> hypotheses_;
    std::vector<Cut> cuts_;
};

// `statement`, with `proof` its evidence, used at `arguments`, each premise it
// reaches discharged by a fact of `facts` stating it exactly.
std::optional<Known> exactly(const k::Proposition& statement, k::ProofTerm proof, std::span<const k::Term> arguments,
                             std::span<const Known> facts) {
    k::Proposition current = statement;
    for (const k::Term& argument : arguments) {
        const auto* quantified = std::get_if<k::Forall>(&current.node);
        if (quantified == nullptr) {
            return std::nullopt;
        }
        k::Proposition body = k::instantiate(*quantified->body, argument);
        proof = k::ProofTerm::forall_elimination(current, std::move(proof), argument);
        current = std::move(body);
    }
    while (const auto* premise = std::get_if<k::Implies>(&current.node)) {
        const auto stated =
            std::ranges::find_if(facts, [&](const Known& fact) { return fact.proposition == *premise->premise; });
        if (stated == facts.end()) {
            return std::nullopt;
        }
        k::Proposition conclusion = *premise->conclusion;
        proof = k::ProofTerm::implication_elimination(current, std::move(proof), stated->evidence.proof());
        current = std::move(conclusion);
    }
    return Known{std::move(current), std::move(proof)};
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
//     forall a b : T. a <= 2^s - 1 -> b <= 2^s - 1 -> O <= 2^s - 1
//
// where the capacity of a block counts only its positions below `s`.
class Bounds {
  public:
    Bounds(Refuter& refuter, const k::IntType& type, std::uint16_t set)
        : refuter_(refuter), type_(type), set_(set), lemmas_(refuter) {}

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
        const k::Term arguments[] = {first, second, all->both};
        const Known facts[] = {std::move(all->invariant)};
        auto stated = exactly(bounds->statement, bounds->proof, arguments, facts);
        if (!stated) {
            return std::nullopt;
        }
        // Each cut proves the same conclusion, the innermost first; a lemma's
        // evidence is closed, so it stands outside the hypotheses after it.
        k::ProofTerm proof = std::move(stated->evidence).proof();
        for (std::size_t index = used.size(); index-- > 0;) {
            proof = cut(used[index].statement, stated->proposition, std::move(proof), std::move(used[index].proof));
        }
        return checked(binders.size(), ranges, stated->proposition, std::move(proof));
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
        const k::Proposition conclusion =
            invariant(type_, joined(both1, lower, both2), joined(first1, lower, first2),
                      joined(second1, lower, second2),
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
    //     forall a b C : T. invariant(C, a, b, 2^s - 1) -> O <= 2^s - 1
    std::optional<detail::Lemma> build_narrow() {
        const k::Term first = detail::variable(2);
        const k::Term second = detail::variable(1);
        const k::Term both = detail::variable(0);
        const k::Term greatest = capacity(set_);
        const std::vector<k::Proposition> premises{invariant(type_, both, first, second, greatest)};
        const k::Proposition conclusion = detail::at_most(type_, disjoined(type_, first, second, both), greatest);
        const std::vector<k::Type> binders(3, k::Type{type_});
        Scope scope(premises);
        scope.destructure();
        auto under = detail::linear(refuter_, binders, scope.facts(), conclusion);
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

// The bounds lemma for `type` of two values whose bits from position `set` on
// are zero, or of any two where `set` is the type's width, built once for each
// thread that asks for it. It is closed, so whether the kernel accepts it does
// not depend on the context it was checked in, and every proof that uses it
// carries its evidence, which the kernel checks again there.
const detail::Lemma* bounds_lemma(Refuter& refuter, const k::IntType& type, std::uint16_t set) {
    thread_local std::map<std::tuple<std::uint16_t, k::Signedness, std::uint16_t>, std::optional<detail::Lemma>> built;
    const auto key = std::tuple{type.width, type.signedness, set};
    auto found = built.find(key);
    if (found == built.end()) {
        found = built.emplace(key, Bounds(refuter, type, set).build()).first;
    }
    return found->second ? &*found->second : nullptr;
}

// The pairs of operands `terms` hold `&`, `|` or `^` of, once normal: only a
// pair multiplied at every position is one.
std::vector<Pair> pairs_of(Refuter& refuter, std::span<const k::Term* const> terms) {
    std::vector<Pair> pairs;
    for (const k::Term* term : terms) {
        if (const auto normal = k::normalize(refuter.context(), *term, k::CoreLimits{})) {
            collect(*normal, pairs);
        }
    }
    std::erase_if(pairs, [](const Pair& pair) { return !std::ranges::all_of(pair.positions, std::identity{}); });
    return pairs;
}

// Evidence for `goal` from `proof`, evidence for it where `premises` are the
// hypotheses, the last innermost, and `evidence` for each of them.
k::ProofTerm discharged(const std::vector<k::Proposition>& premises, std::vector<k::ProofTerm> evidence,
                        const k::Proposition& goal, k::ProofTerm proof) {
    k::Proposition statement = goal;
    for (const k::Proposition& premise : premises | std::views::reverse) {
        statement = implication(premise, std::move(statement));
        proof = k::ProofTerm::implication_introduction(premise, std::move(proof));
    }
    for (k::ProofTerm& shown : evidence) {
        k::Proposition conclusion = *std::get<k::Implies>(statement.node).conclusion;
        proof = k::ProofTerm::implication_elimination(statement, std::move(proof), std::move(shown));
        statement = std::move(conclusion);
    }
    return proof;
}

// `value <= 2^n - 1` at `type`.
k::Proposition below_power(const k::IntType& type, const k::Term& value, std::uint16_t exponent) {
    return detail::at_most(type, value, detail::literal(type, power(exponent) - 1));
}

// The least `n` from 1 for which `facts` show `value`, of the unsigned `type`,
// below `2^n`, or the type's width where they show none less.
std::uint16_t settable_positions(Refuter& refuter, std::span<const k::Type> binders, std::span<const Known> facts,
                                 const k::IntType& type, const k::Term& value) {
    const auto shown = [&](std::uint16_t exponent) {
        return detail::follows(refuter, binders, facts, below_power(type, value, exponent));
    };
    auto least = static_cast<std::uint16_t>(type.width - 1);
    if (!shown(least)) {
        return type.width;
    }
    std::uint16_t low = 1;
    while (low < least) {
        const auto middle = static_cast<std::uint16_t>(low + ((least - low) / 2));
        if (shown(middle)) {
            least = middle;
        } else {
            low = static_cast<std::uint16_t>(middle + 1);
        }
    }
    return least;
}

// What the facts of a path and the bounds of pairs of operands show together.
//
// The bounds lemma of each type and the facts are supposed, as the premises of
// an implication the goal concludes, and then discharged, so that the evidence
// of each appears once however many of its conjuncts a linear step uses.
class Related {
  public:
    Related(Refuter& refuter, std::span<const k::Type> binders, std::span<const k::ArithmeticFact> facts,
            std::vector<Pair> pairs)
        : refuter_(refuter), binders_(binders), pairs_(std::move(pairs)) {
        for (const Pair& pair : pairs_) {
            if (lemma_of(pair.type) != lemmas_.end()) {
                continue;
            }
            const detail::Lemma* bounds = bounds_lemma(refuter_, pair.type, pair.type.width);
            if (bounds == nullptr) {
                continue;
            }
            lemmas_.emplace_back(pair.type, premises_.size());
            premises_.push_back(bounds->statement);
            evidence_.push_back(bounds->proof);
        }
        for (const auto& fact : facts) {
            premises_.push_back(fact.proposition);
            evidence_.push_back(*fact.evidence);
        }
        scope_ = Scope(premises_);
        // Each pair's bounds, from its type's lemma, supposed.
        for (const Pair& pair : pairs_) {
            const auto lemma = lemma_of(pair.type);
            if (lemma == lemmas_.end()) {
                continue;
            }
            const k::Term arguments[] = {pair.first, pair.second};
            auto stated = exactly(premises_[lemma->second], scope_.hypothesis(lemma->second), arguments, {});
            if (!stated) {
                continue;
            }
            fitting_.push_back(*std::get<k::And>(stated->proposition.node).right);
            scope_.suppose(std::move(stated->proposition), std::move(stated->evidence).proof());
        }
        draw();
    }

    // Supposes as well, of each pair whose operands the path bounds below a
    // power of two its type holds, that `a | b` is below the least such.
    // Whether there is any.
    bool narrow() {
        // The path's facts alone bound an operand: what the lemmas state of
        // the pairs' bits would only be read again in each question.
        std::vector<Known> path;
        for (std::size_t position = lemmas_.size(); position < premises_.size(); ++position) {
            detail::split(scope_.at(position), scope_.hypothesis(position), path);
        }
        // Each pair a lemma bounds, and the position of the lemma in scope.
        std::vector<std::pair<const Pair*, std::size_t>> bounded;
        for (const Pair& pair : pairs_) {
            const auto first = settable_positions(refuter_, binders_, path, pair.type, pair.first);
            if (first == pair.type.width) {
                continue;
            }
            const auto set = std::max(first, settable_positions(refuter_, binders_, path, pair.type, pair.second));
            const detail::Lemma* bounds = set < pair.type.width ? bounds_lemma(refuter_, pair.type, set) : nullptr;
            if (bounds == nullptr) {
                continue;
            }
            std::size_t position = premises_.size();
            while (position < scope_.size() && scope_.at(position) != bounds->statement) {
                ++position;
            }
            if (position == scope_.size()) {
                // A closed lemma's evidence stands anywhere.
                scope_.suppose(bounds->statement, bounds->proof);
            }
            bounded.emplace_back(&pair, position);
        }
        if (bounded.empty()) {
            return false;
        }
        draw();
        const std::size_t drawn = known_.size();
        for (const auto& [pair, position] : bounded) {
            const k::Term arguments[] = {pair->first, pair->second};
            if (auto below = detail::apply(refuter_, binders_, std::span{known_}.first(drawn), scope_.at(position),
                                           scope_.hypothesis(position), arguments)) {
                known_.push_back(std::move(*below));
            }
        }
        return known_.size() > drawn;
    }

    // Whether a linear step shows `goal`, without building it.
    [[nodiscard]] bool shows(const k::Proposition& goal) const {
        return detail::follows(refuter_, binders_, known_, goal);
    }

    [[nodiscard]] std::uint16_t settable(const k::IntType& type, const k::Term& value) const {
        return settable_positions(refuter_, binders_, known_, type, value);
    }

    // Evidence for `goal`, an equality or a conjunction of them.
    [[nodiscard]] std::optional<k::ProofTerm> prove(const k::Proposition& goal) && {
        auto under = detail::establish(refuter_, binders_, known_, goal);
        if (!under) {
            return std::nullopt;
        }
        return discharged(premises_, std::move(evidence_), goal, std::move(scope_).close(goal, std::move(*under)));
    }

  private:
    using TypeLemma = std::pair<k::IntType, std::size_t>;

    [[nodiscard]] std::vector<TypeLemma>::const_iterator lemma_of(const k::IntType& type) const {
        return std::ranges::find(lemmas_, type, &TypeLemma::first);
    }

    // Each fact drawn from what is in scope by the eliminations that reach it,
    // so that only the conjunctions above a fact a step uses are restated.
    void draw() {
        std::vector<Known> known;
        for (std::size_t position = 0; position < scope_.size(); ++position) {
            detail::split(scope_.at(position), scope_.hypothesis(position), known);
        }
        // `a | b <= a + b` where the path shows that `a + b` does not wrap.
        const std::size_t drawn = known.size();
        for (std::size_t index = 0; index < drawn; ++index) {
            if (!std::ranges::contains(fitting_, known[index].proposition)) {
                continue;
            }
            if (auto fitted = detail::apply(refuter_, binders_, std::span{known}.first(drawn), known[index].proposition,
                                            known[index].evidence.proof(), {})) {
                known.push_back(std::move(*fitted));
            }
        }
        known_ = std::move(known);
    }

    Refuter& refuter_;
    std::span<const k::Type> binders_;
    std::vector<Pair> pairs_;
    // Each type's general bounds lemma, by its position among the premises,
    // where the lemmas stand before the facts.
    std::vector<TypeLemma> lemmas_;
    std::vector<k::Proposition> premises_;
    std::vector<k::ProofTerm> evidence_;
    Scope scope_{std::vector<k::Proposition>{}};
    std::vector<k::Proposition> fitting_;
    std::vector<Known> known_;
};

// An operand of `&`, `|` or `^` in `term`, as the core states them, that is too
// large to relate and holds no other such operand, with its type.
struct Operand {
    k::IntType type;
    k::Term value;
};

std::optional<Operand> large_operand(const k::Term& term) {
    const auto* primitive = std::get_if<k::Prim>(&term.node);
    const std::vector<k::Term>* parts = primitive != nullptr ? &primitive->arguments : nullptr;
    if (const auto* call = std::get_if<k::Call>(&term.node)) {
        parts = &call->arguments;
    }
    if (parts == nullptr || small(term)) {
        return std::nullopt;
    }
    for (const k::Term& part : *parts) {
        if (auto inner = large_operand(part)) {
            return inner;
        }
    }
    if (primitive == nullptr || primitive->op != k::PrimOp::MulWrap || primitive->arguments.size() != 2 ||
        primitive->type.signedness != k::Signedness::Unsigned || primitive->type.width < 2) {
        return std::nullopt;
    }
    auto lhs = read_bit(primitive->type, primitive->arguments[0]);
    auto rhs = read_bit(primitive->type, primitive->arguments[1]);
    if (!lhs || !rhs || lhs->position != rhs->position) {
        return std::nullopt;
    }
    for (Bit* read : {&*lhs, &*rhs}) {
        if (!small(read->operand)) {
            return Operand{primitive->type, std::move(read->operand)};
        }
    }
    return std::nullopt;
}

std::optional<k::ProofTerm> related(Refuter& refuter, std::span<const k::Type> binders,
                                    std::span<const k::ArithmeticFact> facts, const k::Proposition& goal,
                                    std::size_t generalizations);

// Evidence for `goal` where it states `&`, `|` or `^` of an operand `v` too
// large to relate, as `x & y` is in `x & y & z`: the goal of an unknown in its
// place, by the same search, from what relates `v` to its own operands and
// bounds it, and from the facts that state `v`:
//
//     forall t : T. (t <= x && t <= y) -> goal[t]
//
// used at `v`, of which its own bounds show the premise.
std::optional<k::ProofTerm> generalized(Refuter& refuter, std::span<const k::Type> binders,
                                        std::span<const k::ArithmeticFact> facts, const k::Proposition& goal,
                                        std::size_t generalizations) {
    const auto& equality = std::get<k::Eq>(goal.node);
    if (generalizations == 0) {
        return std::nullopt;
    }
    auto operand = large_operand(equality.lhs);
    if (!operand) {
        operand = large_operand(equality.rhs);
    }
    if (!operand) {
        return std::nullopt;
    }
    // The goal with a hole, the innermost bound variable, for the operand.
    const auto motive = obligations::rewrite_context(goal, operand->value);
    if (!motive) {
        return std::nullopt;
    }
    const k::IntType& type = operand->type;
    const k::Term& value = operand->value;

    // The facts are supposed, so that they stand under the new binder too.
    std::vector<k::Proposition> premises;
    std::vector<k::ProofTerm> evidence;
    for (const auto& fact : facts) {
        premises.push_back(fact.proposition);
        evidence.push_back(*fact.evidence);
    }
    const auto at = [&](std::size_t position, std::size_t inner) {
        return k::ProofTerm::hypothesis(
            k::HypothesisIndex{static_cast<std::uint32_t>(premises.size() - 1 - position + inner)});
    };
    std::vector<k::ArithmeticFact> here;
    for (std::size_t position = 0; position < premises.size(); ++position) {
        here.push_back(k::ArithmeticFact{premises[position], k::Box<k::ProofTerm>{at(position, 0)}});
    }

    // What holds of the operand, each stated of the hole.
    const k::Term* stated[] = {&value};
    std::vector<Pair> pairs = pairs_of(refuter, stated);
    std::erase_if(pairs, [&](const Pair& pair) { return !(pair.type == type); });
    const std::vector<Pair> relating = pairs;
    Related bounds(refuter, binders, here, std::move(pairs));
    const k::Term hole = detail::variable(0);
    std::vector<k::Proposition> holding;
    bool bounded = false;
    for (const Pair& pair : relating) {
        for (const k::Term* part : {&pair.first, &pair.second}) {
            const k::Term lifted = k::shift(*part, 1);
            if (bounds.shows(detail::at_most(type, value, *part))) {
                holding.push_back(detail::at_most(type, hole, lifted));
                bounded = true;
            }
            if (bounds.shows(detail::at_most(type, *part, value))) {
                holding.push_back(detail::at_most(type, lifted, hole));
            }
        }
    }
    if (!bounded) {
        bounds.narrow();
        if (const std::uint16_t set = bounds.settable(type, value); set < type.width) {
            holding.push_back(below_power(type, hole, set));
        }
    }
    for (const k::Proposition& premise : premises) {
        if (auto restated = obligations::rewrite_context(premise, value)) {
            holding.push_back(std::move(*restated));
        }
    }

    // The goal of the unknown, under one more binder and, where anything holds
    // of it, one more hypothesis.
    std::vector<k::Type> under(binders.begin(), binders.end());
    under.emplace_back(type);
    const auto supposing = static_cast<std::size_t>(!holding.empty());
    std::vector<k::ArithmeticFact> there;
    for (std::size_t position = 0; position < premises.size(); ++position) {
        there.push_back(
            k::ArithmeticFact{k::shift(premises[position], 1), k::Box<k::ProofTerm>{at(position, supposing)}});
    }
    k::Proposition premise;
    if (!holding.empty()) {
        premise = holding.back();
        for (std::size_t index = holding.size() - 1; index-- > 0;) {
            premise = conjunction(holding[index], std::move(premise));
        }
        for (Known& side : supposed({premise})) {
            if (detail::arithmetic_reads(side.proposition)) {
                there.push_back(k::ArithmeticFact{std::move(side.proposition),
                                                  k::Box<k::ProofTerm>{std::move(side.evidence).proof()}});
            }
        }
    }
    auto proof = related(refuter, under, there, *motive, generalizations - 1);
    if (!proof) {
        return std::nullopt;
    }
    k::Proposition body = *motive;
    if (!holding.empty()) {
        proof = k::ProofTerm::implication_introduction(premise, std::move(*proof));
        body = implication(premise, std::move(body));
    }
    proof = k::ProofTerm::forall_introduction(k::Type{type}, std::move(*proof));
    proof = k::ProofTerm::forall_elimination(k::Proposition::for_all(k::Type{type}, body), std::move(*proof), value);
    if (!holding.empty()) {
        auto holds = std::move(bounds).prove(k::instantiate(premise, value));
        if (!holds) {
            return std::nullopt;
        }
        proof = k::ProofTerm::implication_elimination(k::instantiate(body, value), std::move(*proof),
                                                      std::move(*holds));
    }
    return discharged(premises, std::move(evidence), goal, std::move(*proof));
}

std::optional<k::ProofTerm> related(Refuter& refuter, std::span<const k::Type> binders,
                                    std::span<const k::ArithmeticFact> facts, const k::Proposition& goal,
                                    std::size_t generalizations) {
    if (auto proof = generalized(refuter, binders, facts, goal, generalizations)) {
        return proof;
    }
    const auto& equality = std::get<k::Eq>(goal.node);
    const k::Term* sides[] = {&equality.lhs, &equality.rhs};
    std::vector<Pair> pairs = pairs_of(refuter, sides);
    if (pairs.empty()) {
        return std::nullopt;
    }
    Related bounds(refuter, binders, facts, std::move(pairs));
    if (!bounds.shows(goal) && !(bounds.narrow() && bounds.shows(goal))) {
        return std::nullopt;
    }
    return std::move(bounds).prove(goal);
}

} // namespace

std::optional<kernel::ProofTerm> bitwise_evidence(Refuter& refuter, std::span<const kernel::Type> binders,
                                                  std::span<const kernel::ArithmeticFact> facts,
                                                  const kernel::Proposition& goal) {
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if (equality == nullptr || !equality->type.is_integer()) {
        return std::nullopt;
    }
    return related(refuter, binders, facts, goal, kMaxGeneralized);
}

} // namespace cppl::automation
