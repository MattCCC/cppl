#include "bit_bounds.hpp"

#include "bit_bounds_detail.hpp"
#include "cppl/kernel/arithmetic.hpp"
#include "cppl/kernel/box.hpp"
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
#include <memory>
#include <optional>
#include <ranges>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;
using Wide = k::Wide;
using detail::Known;
using detail::bit_bounds::bounds_lemma;
using detail::bit_bounds::conjunction;
using detail::bit_bounds::exactly;
using detail::bit_bounds::implication;
using detail::bit_bounds::power;
using detail::bit_bounds::Scope;
using detail::bit_bounds::supposed;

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

// In x ^ y = x + y - 2 * (x & y), doubling the top bit's weight
// gives zero modulo 2^width. Look for products at every lower position.
// This only selects candidates. The kernel checks the resulting bound
// against the full term, including all its coefficients.
std::vector<Pair> pairs_of(Refuter& refuter, std::span<const k::Term* const> terms) {
    std::vector<Pair> pairs;
    for (const k::Term* term : terms) {
        if (const auto normal = k::normalize(refuter.context(), *term, k::CoreLimits{})) {
            collect(*normal, pairs);
        }
    }
    std::erase_if(pairs, [](const Pair& pair) {
        return !std::ranges::all_of(pair.positions | std::views::take(pair.type.width - 1), std::identity{});
    });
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
    enum class Range : std::uint8_t { General, Restricted };

    Related(Refuter& refuter, std::span<const k::Type> binders, std::span<const k::ArithmeticFact> facts,
            std::vector<Pair> pairs, Range range = Range::General)
        : refuter_(refuter),
          binders_(binders),
          pairs_(std::move(pairs)) {
        for (const Pair& pair : pairs_) {
            if (range == Range::Restricted || lemma_of(pair.type) != lemmas_.end()) {
                continue;
            }
            auto bounds = bounds_lemma(pair.type, pair.type.width);
            if (bounds == nullptr) {
                continue;
            }
            lemmas_.emplace_back(pair.type, premises_.size());
            premises_.push_back(bounds->statement);
            bounds_.push_back(std::move(bounds));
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
            const auto bounds = set < pair.type.width ? bounds_lemma(pair.type, set) : nullptr;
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
                detail::split(below->proposition, below->evidence, known_);
            }
        }
        return known_.size() > drawn;
    }

    // Whether a linear step shows `goal`, without building it.
    [[nodiscard]] bool shows(const k::Proposition& goal) const {
        if (const auto* both = std::get_if<k::And>(&goal.node)) {
            return shows(*both->left) && shows(*both->right);
        }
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
        // A failed search needs only the bounds' statements. Copy the
        // large evidence once, when we know both the goal and its proof.
        std::vector<k::ProofTerm> proofs;
        proofs.reserve(premises_.size());
        for (const auto& bounds : bounds_) {
            proofs.push_back(bounds->proof);
        }
        for (auto& evidence : evidence_) {
            proofs.push_back(std::move(evidence));
        }
        return discharged(premises_, std::move(proofs), goal, std::move(scope_).close(goal, std::move(*under)));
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
    std::vector<std::shared_ptr<const detail::Lemma>> bounds_;
    std::vector<k::Proposition> premises_;
    std::vector<k::ProofTerm> evidence_;
    Scope scope_{std::vector<k::Proposition>{}};
    std::vector<k::Proposition> fitting_;
    std::vector<Known> known_;
};

// Where a single restricted lemma suffices, avoid carrying the full-width
// lemma as well. The original search still handles mixed pairs and bounds.
std::optional<k::ProofTerm> restricted(Refuter& refuter, std::span<const k::Type> binders,
                                       std::span<const k::ArithmeticFact> facts, const std::vector<Pair>& pairs,
                                       const k::Proposition& goal) {
    if (pairs.size() != 1) {
        return std::nullopt;
    }
    Refuter isolated(refuter.context());
    Related bounds(isolated, binders, facts, pairs, Related::Range::Restricted);
    if (!bounds.narrow() || !bounds.shows(goal)) {
        return std::nullopt;
    }
    return std::move(bounds).prove(goal);
}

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

// A common operand only selects a lemma. The whole goal is rewritten
// and every comparison still needs its own arithmetic certificate.
const k::Eq* first_equation(const k::Proposition& goal) {
    const auto* part = &goal;
    while (const auto* both = std::get_if<k::And>(&part->node)) {
        part = &*both->left;
    }
    return std::get_if<k::Eq>(&part->node);
}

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
                                        const k::Eq& equality, std::size_t generalizations) {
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
    here.reserve(premises.size());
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
    there.reserve(premises.size());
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
        const auto actual = k::instantiate(premise, value);
        auto holds = !bounded ? restricted(refuter, binders, here, relating, actual) : std::nullopt;
        if (!holds) {
            holds = std::move(bounds).prove(actual);
        }
        if (!holds) {
            return std::nullopt;
        }
        proof =
            k::ProofTerm::implication_elimination(k::instantiate(body, value), std::move(*proof), std::move(*holds));
    }
    return discharged(premises, std::move(evidence), goal, std::move(*proof));
}

std::optional<k::ProofTerm> related(Refuter& refuter, std::span<const k::Type> binders,
                                    std::span<const k::ArithmeticFact> facts, const k::Proposition& goal,
                                    std::size_t generalizations) {
    const auto* equality = first_equation(goal);
    if (equality == nullptr) {
        return std::nullopt;
    }
    if (auto proof = generalized(refuter, binders, facts, goal, *equality, generalizations)) {
        return proof;
    }
    const k::Term* sides[] = {&equality->lhs, &equality->rhs};
    std::vector<Pair> pairs = pairs_of(refuter, sides);
    if (pairs.empty()) {
        return std::nullopt;
    }
    Related bounds(refuter, binders, facts, pairs);
    if (!bounds.shows(goal)) {
        if (auto proof = restricted(refuter, binders, facts, pairs, goal)) {
            return proof;
        }
        if (!bounds.narrow() || !bounds.shows(goal)) {
            return std::nullopt;
        }
    }
    return std::move(bounds).prove(goal);
}

const k::Prim* comparison(const k::Proposition& goal) {
    const auto* equality = first_equation(goal);
    if (equality == nullptr || !equality->type.is_integer()) {
        return nullptr;
    }
    const auto* test = std::get_if<k::Prim>(&equality->lhs.node);
    return test != nullptr && (test->op == k::PrimOp::LessEqual || test->op == k::PrimOp::GreaterEqual) &&
                   test->arguments.size() == 2
               ? test
               : nullptr;
}

bool compares(const k::Proposition& goal, const k::Term& term, std::size_t depth) {
    if (const auto* both = std::get_if<k::And>(&goal.node)) {
        return depth != 0 && compares(*both->left, term, depth - 1) && compares(*both->right, term, depth - 1);
    }
    const auto* test = comparison(goal);
    return test != nullptr && std::ranges::contains(test->arguments, term);
}

} // namespace

bool shared_bit_operand(const kernel::Proposition& goal) {
    const auto* first = comparison(goal);
    return first != nullptr && std::ranges::any_of(first->arguments, [&](const k::Term& term) {
               return !small(term) && compares(goal, term, 2);
           });
}

std::optional<kernel::ProofTerm> bitwise_conjunction(const kernel::Context& context,
                                                     std::span<const kernel::Type> binders,
                                                     std::span<const kernel::ArithmeticFact> facts,
                                                     const kernel::Proposition& goal) {
    Refuter isolated(context);
    return related(isolated, binders, facts, goal, kMaxGeneralized);
}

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
