#include "converted_booleans.hpp"

#include "cppl/kernel/box.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "refuter.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;

const k::Type kTruth{k::kBoolean};

k::Term truth(k::Wide value) {
    return k::Term::literal(k::kBoolean, value);
}

k::Proposition valued(const k::Term& boolean, k::Wide value) {
    return k::Proposition::equality(kTruth, boolean, truth(value));
}

// Whether `boolean` holds exactly when it equals 1, and fails exactly when
// it equals 0, as the kernel states a case on it (`predicate`).
bool plain(const k::Term& boolean) {
    return k::predicate(boolean, true) == valued(boolean, 1) && k::predicate(boolean, false) == valued(boolean, 0);
}

// Two Booleans an integer fact relates through one conversion, and whether
// it makes them equal or opposite.
struct Related {
    k::Term first;
    k::Term second;
    bool same = true;
};

// `side` as `T(b)` for a Boolean `b` and the integer type `T`.
std::optional<k::Term> converted(const k::Context& context, std::span<const k::Type> binders, const k::Term& side,
                                 const k::IntType& target) {
    const auto* conversion = std::get_if<k::Prim>(&side.node);
    if (conversion == nullptr || conversion->op != k::PrimOp::Convert || conversion->type != target ||
        conversion->arguments.size() != 1)
        return std::nullopt;
    const auto type = k::type_of(context, binders, conversion->arguments.front());
    if (!type || *type != kTruth)
        return std::nullopt;
    return conversion->arguments.front();
}

// `T(a) == T(b)` as the integer equality itself, as the comparison stated
// true or false, or `T(a) != T(b)` stated true or false.
std::optional<Related> related(const k::Context& context, std::span<const k::Type> binders,
                               const k::Proposition& fact) {
    const auto* equality = std::get_if<k::Eq>(&fact.node);
    if (equality == nullptr || !equality->type.is_integer())
        return std::nullopt;
    const auto pair = [&](const k::Term& lhs, const k::Term& rhs, const k::IntType& target,
                          bool same) -> std::optional<Related> {
        auto first = converted(context, binders, lhs, target);
        auto second = first ? converted(context, binders, rhs, target) : std::nullopt;
        if (!second || *first == *second)
            return std::nullopt;
        return Related{std::move(*first), std::move(*second), same};
    };
    if (equality->type != kTruth)
        return pair(equality->lhs, equality->rhs, equality->type.integer_type(), true);
    const auto* stated = std::get_if<k::Literal>(&equality->rhs.node);
    const auto* comparison = std::get_if<k::Prim>(&equality->lhs.node);
    if (stated == nullptr || comparison == nullptr || comparison->arguments.size() != 2 ||
        (comparison->op != k::PrimOp::Equal && comparison->op != k::PrimOp::NotEqual) ||
        (stated->value != 0 && stated->value != 1))
        return std::nullopt;
    const bool equal = (comparison->op == k::PrimOp::Equal) == (stated->value == 1);
    return pair(comparison->arguments[0], comparison->arguments[1], comparison->type, equal);
}

// The value a fact states `boolean` has.
std::optional<k::Wide> stated_value(const k::Proposition& fact, const k::Term& boolean) {
    const auto* equality = std::get_if<k::Eq>(&fact.node);
    if (equality == nullptr || equality->type != kTruth || equality->lhs != boolean)
        return std::nullopt;
    const auto* literal = std::get_if<k::Literal>(&equality->rhs.node);
    if (literal == nullptr || (literal->value != 0 && literal->value != 1))
        return std::nullopt;
    return literal->value;
}

// `value == boolean` from `boolean == value`: equality elimination at the
// context `value == -`, whose instance at `value` is reflexivity.
k::ProofTerm reversed(const k::Term& boolean, k::Wide value, k::ProofTerm stated) {
    auto motive = k::Proposition::equality(kTruth, truth(value), k::Term::variable(k::VarIndex{0}));
    return k::ProofTerm::equality_elimination(kTruth, boolean, truth(value), std::move(motive), std::move(stated),
                                              k::ProofTerm::reflexivity());
}

// `fact` with `boolean` replaced by `value`, from evidence for `fact` and
// for `boolean == value`.
std::optional<std::pair<k::Proposition, k::ProofTerm>> substituted(const k::Proposition& fact, k::ProofTerm evidence,
                                                                   const k::Term& boolean, k::Wide value,
                                                                   k::ProofTerm stated) {
    auto motive = obligations::rewrite_context(fact, boolean);
    if (!motive)
        return std::nullopt;
    auto instance = k::instantiate(*motive, truth(value));
    if (instance == fact)
        return std::nullopt;
    auto proof = k::ProofTerm::equality_elimination(kTruth, truth(value), boolean, std::move(*motive),
                                                    reversed(boolean, value, std::move(stated)), std::move(evidence));
    return std::pair{std::move(instance), std::move(proof)};
}

k::ProofTerm hypothesis(std::uint32_t index) {
    return k::ProofTerm::hypothesis(k::HypothesisIndex{index});
}

// Evidence for any goal from evidence for `fact`, which arithmetic refutes, or
// nothing where it does not.
std::optional<k::ProofTerm> refuted(Refuter& refuter, std::span<const k::Type> binders, k::Proposition fact,
                                    k::ProofTerm evidence) {
    const std::array<k::Proposition, 1> stated{fact};
    auto certificate = refuter.refute(binders, stated, k::Proposition::falsity());
    if (!certificate)
        return std::nullopt;
    std::vector<k::ArithmeticFact> facts;
    facts.push_back(k::ArithmeticFact{std::move(fact), k::Box<k::ProofTerm>{std::move(evidence)}});
    return k::ProofTerm::falsity_elimination(
        k::ProofTerm::linear_arithmetic(std::move(facts), std::move(*certificate)));
}

// Evidence for `boolean == value` by cases on `boolean`, from `impossible`,
// which closes any goal under the hypothesis that it has the other value.
k::ProofTerm by_cases(const k::Term& boolean, k::Wide value, k::ProofTerm impossible) {
    auto when_true = k::ProofTerm::implication_introduction(valued(boolean, value), hypothesis(0));
    auto when_false = k::ProofTerm::implication_introduction(valued(boolean, 1 - value), std::move(impossible));
    if (value == 0)
        std::swap(when_true, when_false);
    return k::ProofTerm::conditional_elimination(kTruth, boolean, truth(1), truth(0),
                                                 k::shift(valued(boolean, value), 1), std::move(when_true),
                                                 std::move(when_false));
}

// Evidence, under the hypotheses `fact` (index 2) and `known == value`
// (index 1) and `other == opposite` (index 0), that these cannot all hold.
std::optional<k::ProofTerm> impossible(Refuter& refuter, std::span<const k::Type> binders, const k::Proposition& fact,
                                       const k::Term& known, k::Wide value, const k::Term& other, k::Wide opposite) {
    auto first = substituted(fact, hypothesis(2), known, value, hypothesis(1));
    if (!first)
        return std::nullopt;
    auto both = substituted(first->first, std::move(first->second), other, opposite, hypothesis(0));
    if (!both)
        return std::nullopt;
    return refuted(refuter, binders, std::move(both->first), std::move(both->second));
}

// Evidence for `other == result` from evidence for `fact`, which relates
// `known` and `other`, and for `known == value`. The step is closed as the
// implication `fact -> known == value -> other == result`, proven under its
// own two hypotheses alone and applied to the evidence in scope, so that
// evidence is cited where it stands and never under a further hypothesis.
std::optional<k::ProofTerm> derived(Refuter& refuter, std::span<const k::Type> binders, const k::ArithmeticFact& fact,
                                    const k::ArithmeticFact& stated, const k::Term& known, k::Wide value,
                                    const k::Term& other, k::Wide result) {
    auto opposite = impossible(refuter, binders, fact.proposition, known, value, other, 1 - result);
    if (!opposite)
        return std::nullopt;
    const auto premise = valued(known, value);
    const auto step = k::Proposition::implication(premise, valued(other, result));
    const auto lemma = k::Proposition::implication(fact.proposition, step);
    auto proof = k::ProofTerm::implication_introduction(
        fact.proposition,
        k::ProofTerm::implication_introduction(premise, by_cases(other, result, std::move(*opposite))));
    auto applied = k::ProofTerm::implication_elimination(lemma, std::move(proof), *fact.evidence);
    return k::ProofTerm::implication_elimination(step, std::move(applied), *stated.evidence);
}

// `b` where `side` is a conversion of `!b` to an integer type, through any
// further conversions and negations around them. Arithmetic reads `T(b)` as the
// value of `b`, and `!b` as a Boolean of its own.
std::optional<k::Term> converted_negation(const k::Context& context, std::span<const k::Type> binders,
                                          const k::Term& side) {
    const k::Term* term = &side;
    bool converts = false;
    bool negates = false;
    while (const auto* step = std::get_if<k::Prim>(&term->node)) {
        if (step->arguments.size() != 1 || (step->op != k::PrimOp::Convert && step->op != k::PrimOp::Not))
            break;
        converts = converts || step->op == k::PrimOp::Convert;
        negates = negates || (converts && step->op == k::PrimOp::Not);
        term = &step->arguments.front();
    }
    if (!negates || !plain(*term))
        return std::nullopt;
    const auto type = k::type_of(context, binders, *term);
    return type && *type == kTruth ? std::optional{*term} : std::nullopt;
}

// The Boolean `b` where `fact` compares a conversion of `!b` with a constant,
// `T(!b) != 0` or `T(!b) == 1`, or states such a comparison true or false.
std::optional<k::Term> negation_compared(const k::Context& context, std::span<const k::Type> binders,
                                         const k::Proposition& fact) {
    const auto* equality = std::get_if<k::Eq>(&fact.node);
    if (equality == nullptr || !equality->type.is_integer())
        return std::nullopt;
    const k::Term* lhs = &equality->lhs;
    const k::Term* rhs = &equality->rhs;
    if (const auto* comparison = std::get_if<k::Prim>(&lhs->node);
        comparison != nullptr && k::is_comparison(comparison->op) && comparison->arguments.size() == 2) {
        lhs = &comparison->arguments[0];
        rhs = &comparison->arguments[1];
    }
    if (std::holds_alternative<k::Literal>(lhs->node))
        std::swap(lhs, rhs);
    return std::holds_alternative<k::Literal>(rhs->node) ? converted_negation(context, binders, *lhs) : std::nullopt;
}

// `boolean == value` with evidence, where arithmetic refutes `fact` with the
// other value in the place of `boolean`. Closed as the implication
// `fact -> boolean == value` and applied, as `derived` is.
std::optional<k::ArithmeticFact> decided(Refuter& refuter, std::span<const k::Type> binders,
                                         const k::ArithmeticFact& fact, const k::Term& boolean, k::Wide value) {
    auto opposite = substituted(fact.proposition, hypothesis(1), boolean, 1 - value, hypothesis(0));
    auto impossible =
        opposite ? refuted(refuter, binders, std::move(opposite->first), std::move(opposite->second)) : std::nullopt;
    if (!impossible)
        return std::nullopt;
    const auto conclusion = valued(boolean, value);
    auto proof =
        k::ProofTerm::implication_introduction(fact.proposition, by_cases(boolean, value, std::move(*impossible)));
    return k::ArithmeticFact{
        conclusion, k::Box<k::ProofTerm>{k::ProofTerm::implication_elimination(
                        k::Proposition::implication(fact.proposition, conclusion), std::move(proof), *fact.evidence)}};
}

} // namespace

std::vector<k::ArithmeticFact> converted_boolean_facts(Refuter& refuter, std::span<const k::Type> binders,
                                                       const std::vector<k::ArithmeticFact>& known) {
    std::vector<k::ArithmeticFact> found;
    const auto stated_anywhere = [&](const k::Proposition& proposition) {
        return std::ranges::contains(known, proposition, &k::ArithmeticFact::proposition) ||
               std::ranges::contains(found, proposition, &k::ArithmeticFact::proposition);
    };
    std::vector<std::pair<std::size_t, Related>> relations;
    for (std::size_t index = 0; index < known.size(); ++index) {
        const k::Proposition& proposition = known[index].proposition;
        if (auto relation = related(refuter.context(), binders, proposition)) {
            relations.emplace_back(index, std::move(*relation));
            continue;
        }
        const auto boolean = negation_compared(refuter.context(), binders, proposition);
        // Where the other value is stated, the one the fact decides refutes it.
        for (const k::Wide value : {k::Wide{1}, k::Wide{0}}) {
            if (!boolean || found.size() >= kMaxConvertedBooleanFacts)
                break;
            if (stated_anywhere(valued(*boolean, value)))
                continue;
            if (auto fact = decided(refuter, binders, known[index], *boolean, value)) {
                found.push_back(std::move(*fact));
                break;
            }
        }
    }
    if (relations.empty())
        return found;
    // A derived value may decide a further relation; each round reads the
    // facts the one before it found, and a round that finds none ends it.
    for (bool progress = true; progress && found.size() < kMaxConvertedBooleanFacts;) {
        progress = false;
        for (const auto& [index, relation] : relations) {
            for (const bool forward : {true, false}) {
                const k::Term& given = forward ? relation.first : relation.second;
                const k::Term& other = forward ? relation.second : relation.first;
                if (!plain(other) || found.size() >= kMaxConvertedBooleanFacts)
                    continue;
                const auto read = [&](const k::ArithmeticFact& fact) -> bool {
                    const auto value = stated_value(fact.proposition, given);
                    if (!value)
                        return false;
                    const k::Wide result = relation.same ? *value : 1 - *value;
                    const auto conclusion = valued(other, result);
                    if (stated_anywhere(conclusion))
                        return false;
                    auto proof = derived(refuter, binders, known[index], fact, given, *value, other, result);
                    if (!proof)
                        return false;
                    found.push_back(k::ArithmeticFact{conclusion, k::Box<k::ProofTerm>{std::move(*proof)}});
                    return true;
                };
                const std::size_t before = found.size();
                for (const auto& fact : known)
                    if (read(fact))
                        break;
                if (found.size() == before) {
                    for (std::size_t at = 0; at < before; ++at)
                        if (read(found[at]))
                            break;
                }
                progress = progress || found.size() != before;
            }
        }
    }
    return found;
}

} // namespace cppl::automation
