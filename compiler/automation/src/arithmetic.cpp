#include "arithmetic.hpp"

#include "boolean_cases.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/refutation/refute.hpp"
#include "decidable_sides.hpp"
#include "decided_cases.hpp"
#include "float_bounds.hpp"
#include "float_rows.hpp"
#include "nonlinear.hpp"
#include "quotients.hpp"
#include "relevance.hpp"
#include "selections.hpp"
#include "witnesses.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <ranges>
#include <set>
#include <tuple>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;
using Wide = k::Wide;

constexpr std::size_t kMaxRewrites = 32;
constexpr std::size_t kMaxDerivations = 48;
// Case analyses one proof search may open. Each one doubles the work below it,
// so the bound keeps a failing search from growing without end.
constexpr std::size_t kMaxCaseSplits = 24;
// Case analyses on a selection among a shift's counts, one per condition and
// at most one per count below the width the counted type reaches, so they are
// bounded apart from the splits above, which they would exhaust.
constexpr std::size_t kMaxCountSplits = 128;
// Case analyses on a selection a premise states something about, which are
// attempted only where nothing else closed a goal, so each one is bounded on
// its own and does not draw on the splits above.
constexpr std::size_t kMaxSelectionSplits = 16;
// Implications in scope whose premise is proven rather than found, which are
// likewise attempted only where nothing else closed a goal.
constexpr std::size_t kMaxImpliedPremises = 16;

// The eliminations a fact's evidence takes before the fact is restated as a
// premise of its own ahead of a conjunction's split (`Prover::restating`).
// Lowering this restates more facts, never more than are in scope.
constexpr std::size_t kRestatedEliminations = 4;
// Witnesses one proof search may try for existential goals, each by proving
// the goal's instance at it, so a search for one that does not exist ends.
constexpr std::size_t kMaxWitnessAttempts = 48;

struct Premise {
    k::Proposition proposition;
    std::size_t binders = 0;
    // The disjunctions of this premise already being taken cases on, by their
    // position among `disjunctions_of` it. Its hypothesis stays where it is,
    // so the indices of the others do not move, but the analysis does not open
    // one of them a second time.
    std::vector<std::size_t> opened = {};
    // Whether the selection this premise states something about is already
    // being taken cases on.
    bool selected = false;
    // The existentials of this premise already being opened, by their position
    // among `existentials_of` it, exactly as `opened` records disjunctions.
    std::vector<std::size_t> witnessed = {};
    // Whether this premise restates a fact already in scope (`restating`),
    // which offers it to arithmetic as a hypothesis and to nothing else.
    bool restated = false;
};

// An equality usable for rewriting, with its evidence at the leaf.
struct Equality {
    k::Type type;
    k::Term lhs;
    k::Term rhs;
    k::ProofTerm evidence;
};

struct Rewrite {
    Equality equality;
    k::Proposition motive;
};

class Prover {
  public:
    Prover(const k::Context& context, bool rewriting, bool decided_first)
        : context_(context),
          rewriting_(rewriting),
          decided_first_(decided_first) {}

    std::optional<k::ProofTerm> prove(const k::Proposition& goal) {
        if (const auto* quantified = std::get_if<k::Forall>(&goal.node)) {
            binders_.push_back(quantified->binder);
            auto body = prove(*quantified->body);
            binders_.pop_back();
            if (!body)
                return std::nullopt;
            return k::ProofTerm::forall_introduction(quantified->binder, std::move(*body));
        }
        if (const auto* implication = std::get_if<k::Implies>(&goal.node)) {
            premises_.push_back(Premise{*implication->premise, binders_.size()});
            auto body = prove(*implication->conclusion);
            premises_.pop_back();
            if (!body)
                return std::nullopt;
            return k::ProofTerm::implication_introduction(*implication->premise, std::move(*body));
        }
        if (const auto* conjunction = std::get_if<k::And>(&goal.node)) {
            if (searching_ == 0) {
                if (auto fact = restating()) {
                    auto body = under_premise(fact->proposition, [&] { return prove(goal); }, true);
                    if (!body)
                        return std::nullopt;
                    return k::ProofTerm::implication_elimination(k::Proposition::implication(fact->proposition, goal),
                                                                 std::move(*body), std::move(*fact->evidence));
                }
            }
            // A side proven gives back what it spent, so each claim of a
            // conjunction is searched within the same bounds as on its own,
            // and a failing one still ends the search at its first side.
            const auto budget = std::tuple{splits_, selection_splits_, implied_premises_, witness_attempts_};
            auto left = prove(*conjunction->left);
            if (!left)
                return std::nullopt;
            std::tie(splits_, selection_splits_, implied_premises_, witness_attempts_) = budget;
            auto right = prove(*conjunction->right);
            if (!right)
                return std::nullopt;
            return k::ProofTerm::conjunction_introduction(std::move(*left), std::move(*right));
        }
        ++searching_;
        auto searched = search(goal);
        --searching_;
        return searched;
    }

  private:
    // Evidence for a goal that is not a quantifier, an implication or a
    // conjunction.
    std::optional<k::ProofTerm> search(const k::Proposition& goal) {
        // An existential premise in scope is opened before the goal is
        // approached, because its witness may be what closes it. Opening one
        // loses nothing, so what the goal gets under it is the answer.
        if (auto opened = by_premise_witness(goal)) {
            return std::move(*opened);
        }
        // A disjunctive premise in scope is taken apart before the goal is
        // approached, because each side may be what closes it.
        if (auto cases = by_premise_cases(goal)) {
            return cases;
        }
        if (const auto* existential = std::get_if<k::Exists>(&goal.node)) {
            if (auto assumed = by_assumption(goal)) {
                return assumed;
            }
            return by_witness(*existential);
        }
        if (std::holds_alternative<k::Or>(goal.node)) {
            if (auto chosen = by_disjunction(goal)) {
                return chosen;
            }
            if (auto branch = by_conditional(goal)) {
                return branch;
            }
            return by_implied_or_selection(goal);
        }
        if (auto branch = by_conditional(goal)) {
            return branch;
        }
        if (auto closed = rewriting_ ? rewrite_then_close(goal) : by_arithmetic(goal)) {
            return closed;
        }
        // Products of unknowns, related to their factors by lemmas the kernel
        // proves (nonlinear.hpp). Tried once, on the goal as it is stated.
        if (auto products = rewriting_ ? std::nullopt : nonlinear_evidence(context_, binders_, facts(), goal)) {
            return products;
        }
        // Quotients by unknown divisors, by the integer lemma table (quotients.hpp).
        if (auto quotients = rewriting_ ? std::nullopt : quotient_evidence(context_, binders_, facts(), goal)) {
            return quotients;
        }
        return by_implied_or_selection(goal);
    }

    // The premises in scope, restated at the leaf, each with its hypothesis,
    // and the conclusion of every implication among them whose premise is
    // available exactly as stated, by implication elimination: a postcondition
    // relating a Boolean result to a proposition, with the path's fact about
    // that result (SPEC.md RUNTIMECHECK-006, RUNTIMECHECK-011). Each
    // implication is used at most once.
    std::vector<std::pair<k::Proposition, k::ProofTerm>> in_scope() const {
        std::vector<std::pair<k::Proposition, k::ProofTerm>> available;
        for (std::size_t index = 0; index < premises_.size(); ++index) {
            const Premise& premise = premises_[index];
            offer_sides(
                k::shift(premise.proposition, static_cast<std::uint32_t>(binders_.size() - premise.binders)),
                k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises_.size() - 1 - index)}),
                available);
        }
        std::vector<bool> used(available.size(), false);
        for (bool progress = true; progress;) {
            progress = false;
            for (std::size_t index = 0; index < available.size(); ++index) {
                used.resize(available.size(), false);
                const auto* implication = std::get_if<k::Implies>(&available[index].first.node);
                if (used[index] || implication == nullptr) {
                    continue;
                }
                const auto premise = std::ranges::find_if(
                    available, [&](const auto& entry) { return entry.first == *implication->premise; });
                if (premise == available.end()) {
                    continue;
                }
                used[index] = true;
                k::Proposition conclusion = *implication->conclusion;
                k::ProofTerm evidence = k::ProofTerm::implication_elimination(available[index].first,
                                                                              available[index].second, premise->second);
                offer_sides(conclusion, std::move(evidence), available);
                progress = true;
            }
        }
        return available;
    }

    // What is in scope that arithmetic reads: its equality leaves.
    std::vector<k::ArithmeticFact> facts() const {
        return facts_of(in_scope());
    }

    // The equality leaves of `scope`, each once.
    static std::vector<k::ArithmeticFact> facts_of(std::vector<std::pair<k::Proposition, k::ProofTerm>> scope) {
        std::vector<k::ArithmeticFact> result;
        for (auto& [proposition, evidence] : scope) {
            if (!std::holds_alternative<k::Eq>(proposition.node)) {
                continue;
            }
            const auto known = std::ranges::find_if(
                result, [&](const k::ArithmeticFact& fact) { return fact.proposition == proposition; });
            if (known == result.end()) {
                result.push_back(k::ArithmeticFact{std::move(proposition), k::Box<k::ProofTerm>{std::move(evidence)}});
            } else if (eliminations(evidence) < eliminations(*known->evidence)) {
                known->evidence = k::Box<k::ProofTerm>{std::move(evidence)};
            }
        }
        return result;
    }

    // How many eliminations `evidence` reaches its fact through.
    static std::size_t eliminations(const k::ProofTerm& evidence) {
        if (const auto* conjunction = std::get_if<k::ConjunctionElimination>(&evidence.node)) {
            return 1 + eliminations(*conjunction->evidence);
        }
        if (const auto* implication = std::get_if<k::ImplicationElimination>(&evidence.node)) {
            return 1 + eliminations(*implication->evidence) + eliminations(*implication->premise);
        }
        return 0;
    }

    // A fact in scope that a goal about to be split into its conjuncts would
    // otherwise reach in each of them through `kRestatedEliminations` or more
    // eliminations, each copying what it eliminates from. Restated as a premise
    // by a cut, it is reached by its hypothesis instead, and the chain is in the
    // proof once. The kernel checks the cut like any other step.
    std::optional<k::ArithmeticFact> restating() const {
        for (auto& fact : facts()) {
            if (eliminations(*fact.evidence) >= kRestatedEliminations) {
                return std::move(fact);
            }
        }
        return std::nullopt;
    }

    // The disjunctions a premise states, itself or as a side of a conjunction,
    // each with the evidence conjunction elimination reaches it by: a
    // postcondition `r <= a && r <= b && (r == a || r == b)` is supposed whole,
    // and its disjunction is still a case analysis to take.
    static void disjunctions_of(const k::Proposition& proposition, k::ProofTerm evidence,
                                std::vector<std::pair<k::Proposition, k::ProofTerm>>& found) {
        if (std::holds_alternative<k::Or>(proposition.node)) {
            found.emplace_back(proposition, std::move(evidence));
        } else if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
            disjunctions_of(*conjunction->left, k::ProofTerm::conjunction_elimination(proposition, evidence, false),
                            found);
            disjunctions_of(*conjunction->right,
                            k::ProofTerm::conjunction_elimination(proposition, std::move(evidence), true), found);
        }
    }

    // Evidence for `goal` by taking cases on a disjunction a premise in scope
    // states. The goal is established under each side separately; nothing
    // here learns which side holds, and the kernel checks each case against
    // its own side.
    std::optional<k::ProofTerm> by_premise_cases(const k::Proposition& goal) {
        for (std::size_t index = premises_.size(); index > 0; --index) {
            const auto shifted = k::shift(premises_[index - 1].proposition,
                                          static_cast<std::uint32_t>(binders_.size() - premises_[index - 1].binders));
            std::vector<std::pair<k::Proposition, k::ProofTerm>> found;
            disjunctions_of(
                shifted,
                k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises_.size() - index)}),
                found);
            for (std::size_t position = 0; position < found.size(); ++position) {
                if (std::ranges::contains(premises_[index - 1].opened, position)) {
                    continue;
                }
                if (++splits_.cases > kMaxCaseSplits) {
                    return std::nullopt;
                }
                const auto& disjunction = std::get<k::Or>(found[position].first.node);
                // The disjunction is used up by this analysis. Its premise's
                // hypothesis stays in place, so the indices of the premises
                // around it do not move, but the search does not open it again.
                premises_[index - 1].opened.push_back(position);
                auto left = under_premise(*disjunction.left, [&] { return prove(goal); });
                std::optional<k::ProofTerm> right;
                if (left) {
                    right = under_premise(*disjunction.right, [&] { return prove(goal); });
                }
                premises_[index - 1].opened.pop_back();
                if (!left || !right) {
                    continue;
                }
                return k::ProofTerm::disjunction_elimination(found[position].first, found[position].second,
                                                             std::move(*left), std::move(*right));
            }
        }
        return std::nullopt;
    }

    // Evidence for `goal` by opening an existential a premise in scope states
    // (SPEC.md 9): the goal, lifted past a fresh binder for the witness so it
    // cannot name it, under the body's premise about it, as the kernel derives.
    // Empty when there is nothing to open.
    std::optional<std::optional<k::ProofTerm>> by_premise_witness(const k::Proposition& goal) {
        for (std::size_t index = premises_.size(); index > 0; --index) {
            const auto shifted = k::shift(premises_[index - 1].proposition,
                                          static_cast<std::uint32_t>(binders_.size() - premises_[index - 1].binders));
            std::vector<std::pair<k::Proposition, k::ProofTerm>> found;
            existentials_of(
                shifted,
                k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises_.size() - index)}),
                found);
            for (std::size_t position = 0; position < found.size(); ++position) {
                if (std::ranges::contains(premises_[index - 1].witnessed, position)) {
                    continue;
                }
                const auto& existential = std::get<k::Exists>(found[position].first.node);
                premises_[index - 1].witnessed.push_back(position);
                binders_.push_back(existential.binder);
                auto inner = under_premise(*existential.body, [&] { return prove(k::shift(goal, 1)); });
                binders_.pop_back();
                premises_[index - 1].witnessed.pop_back();
                if (!inner) {
                    return std::optional<k::ProofTerm>{};
                }
                return k::ProofTerm::existential_elimination(
                    found[position].first, found[position].second,
                    k::ProofTerm::forall_introduction(existential.binder, std::move(*inner)));
            }
        }
        return std::nullopt;
    }

    // Evidence for `goal` that a premise in scope, or a side of one, states
    // exactly.
    std::optional<k::ProofTerm> by_assumption(const k::Proposition& goal) const {
        std::vector<std::pair<k::Proposition, k::ProofTerm>> available;
        for (std::size_t index = 0; index < premises_.size(); ++index) {
            offer_sides(
                k::shift(premises_[index].proposition,
                         static_cast<std::uint32_t>(binders_.size() - premises_[index].binders)),
                k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises_.size() - 1 - index)}),
                available);
        }
        const auto match = std::ranges::find_if(available, [&](const auto& entry) { return entry.first == goal; });
        if (match == available.end()) {
            return std::nullopt;
        }
        return match->second;
    }

    // The premises in scope, each stated under the binders opened since.
    [[nodiscard]] std::vector<k::Proposition> premises_in_scope() const {
        std::vector<k::Proposition> stated;
        stated.reserve(premises_.size());
        for (const Premise& premise : premises_) {
            stated.push_back(
                k::shift(premise.proposition, static_cast<std::uint32_t>(binders_.size() - premise.binders)));
        }
        return stated;
    }

    // Evidence for an existential goal by a concrete witness (SPEC.md
    // EXISTS-003): each candidate is tried by proving the goal's body at it,
    // and the first that is proven is introduced with that evidence, which the
    // kernel checks whole. A witness is never assumed, and finding none proves
    // nothing.
    std::optional<k::ProofTerm> by_witness(const k::Exists& existential) {
        const std::vector<k::Proposition> stated = premises_in_scope();
        for (const k::Term& witness : witness_candidates(context_, binders_, existential, stated)) {
            if (++witness_attempts_ > kMaxWitnessAttempts) {
                return std::nullopt;
            }
            const k::Proposition instance = k::instantiate(*existential.body, witness);
            const Splits spent = splits_;
            auto proof = by_assumption(instance);
            if (!proof) {
                proof = prove(instance);
            }
            if (proof) {
                return k::ProofTerm::existential_introduction(existential.binder, witness, *existential.body,
                                                              std::move(*proof));
            }
            splits_ = spent;
        }
        return std::nullopt;
    }

    // Evidence for a goal about a selection, by taking cases on its condition.
    // Each branch supposes the condition's own truth and states the goal with
    // that branch's value in place of the selection, which is what the kernel
    // derives from the motive itself. A disjunction no side of which holds
    // alone is about the selection in its sides: `r == 0 || x > 0`, where `r`
    // is `x > 0 ? 1 : 0`, holds by one side in each case.
    std::optional<k::ProofTerm> by_conditional(const k::Proposition& goal) {
        if (auto decided = decided_first_ ? decided_case_split(goal, boolean_search(), decided_) : std::nullopt) {
            return decided;
        }
        const auto selection = selection_in(goal, counting_);
        if (!selection || (selection->count ? ++splits_.counts > kMaxCountSplits : ++splits_.cases > kMaxCaseSplits)) {
            return std::nullopt;
        }
        const auto& branch = std::get<k::Prim>(selection->term.node);
        auto motive = obligations::rewrite_context(goal, selection->term);
        if (!motive) {
            return std::nullopt;
        }
        const auto arm = [&](bool taken) {
            if (selection->count) {
                counting_.push_back(*selection->count);
            }
            // A case the premises already exclude closes by their refutation.
            auto proof = under_premise(k::predicate(branch.arguments[0], taken), [&] {
                auto excluded = by_arithmetic(k::Proposition::falsity());
                return excluded ? std::optional{k::ProofTerm::falsity_elimination(std::move(*excluded))}
                                : prove(k::instantiate(*motive, branch.arguments[taken ? 1 : 2]));
            });
            if (selection->count) {
                counting_.pop_back();
            }
            return proof;
        };
        auto when_true = arm(true);
        if (!when_true) {
            return std::nullopt;
        }
        auto when_false = arm(false);
        if (!when_false) {
            return std::nullopt;
        }
        return k::ProofTerm::conditional_elimination(k::Type{branch.type}, branch.arguments[0], branch.arguments[1],
                                                     branch.arguments[2], *motive, std::move(*when_true),
                                                     std::move(*when_false));
    }

    // What is tried once nothing else closed a goal: an implication in scope
    // whose premise is proven, then a case analysis on a premise's selection.
    std::optional<k::ProofTerm> by_implied_or_selection(const k::Proposition& goal) {
        if (auto implied = by_implied_premise(goal)) {
            return implied;
        }
        if (auto selected = by_premise_selection(goal)) {
            return selected;
        }
        // Then cases on a comparison a premise states as a value.
        const BooleanSearch search = boolean_search();
        // A failed attempt gives back what its cases spent of the budgets
        // above; its own are bounded apart (`BooleanBudget`).
        const auto spent = std::tuple{splits_, selection_splits_, implied_premises_, witness_attempts_};
        auto split = boolean_case_split(goal, search, boolean_budget_);
        if (!split) {
            std::tie(splits_, selection_splits_, implied_premises_, witness_attempts_) = spent;
        }
        return split;
    }

    // The search as a case analysis on a comparison or a selection uses it.
    BooleanSearch boolean_search() {
        return BooleanSearch{
            [this] { return premises_in_scope(); },
            [this](k::Proposition premise, const auto& body) { return under_premise(std::move(premise), body); },
            [this](const k::Proposition& next) { return prove(next); },
            [this](const k::Proposition& next) { return by_arithmetic(next); }};
    }

    // Evidence for `goal` from an implication in scope, a premise, a side of
    // one or the conclusion of one whose premise is in scope, whose own
    // premise is not in scope as stated but is proven here: a callee's
    // `(s == closed && e != button) -> r == closed`, called where `s == closed`
    // is supposed and `e` is `timeout`, or its `o.has_value() -> (t >= v ->
    // *o == v)`, called with `t` and `v` equal where the path has shown the
    // value held. Its conclusion is then supposed for the goal, and the kernel
    // checks both steps of that cut. An implication being used this way is not
    // used again inside the proof of its own premise or under its conclusion.
    // A failed attempt gives back the case and selection splits it spent;
    // `kMaxImpliedPremises` bounds it.
    std::optional<k::ProofTerm> by_implied_premise(const k::Proposition& goal) {
        const auto available = in_scope();
        const std::vector<k::ArithmeticFact> known = facts();
        std::vector<bool> decided(available.size(), false);
        for (const bool searched : {false, true}) {
            for (std::size_t index = 0; index < available.size(); ++index) {
                const auto& [proposition, evidence] = available[index];
                const auto* implication = std::get_if<k::Implies>(&proposition.node);
                if (implication == nullptr || decided[index] || std::ranges::contains(implying_, proposition) ||
                    std::ranges::any_of(available,
                                        [&](const auto& entry) { return entry.first == *implication->premise; })) {
                    continue;
                }
                std::optional<k::ProofTerm> premise;
                if (!searched) {
                    premise = by_arithmetic_alone(*implication->premise, known);
                    if (!premise) {
                        continue;
                    }
                    decided[index] = true;
                }
                if (++implied_premises_ > kMaxImpliedPremises) {
                    return std::nullopt;
                }
                const Splits spent = splits_;
                const std::size_t selections = selection_splits_;
                implying_.push_back(proposition);
                if (searched) {
                    premise = without_cases(boolean_budget_, [&] { return prove(*implication->premise); });
                }
                std::optional<k::ProofTerm> body;
                if (premise) {
                    body = under_premise(*implication->conclusion, [&] { return prove(goal); });
                }
                implying_.pop_back();
                if (!premise || !body) {
                    splits_ = spent;
                    selection_splits_ = selections;
                    continue;
                }
                return k::ProofTerm::implication_elimination(
                    k::Proposition::implication(*implication->conclusion, goal), std::move(*body),
                    k::ProofTerm::implication_elimination(proposition, evidence, std::move(*premise)));
            }
        }
        return std::nullopt;
    }

    // Evidence for `goal` by arithmetic alone, a conjunction side by side.
    std::optional<k::ProofTerm> by_arithmetic_alone(const k::Proposition& goal,
                                                    const std::vector<k::ArithmeticFact>& known) const {
        if (const auto* conjunction = std::get_if<k::And>(&goal.node)) {
            auto left = by_arithmetic_alone(*conjunction->left, known);
            auto right = left ? by_arithmetic_alone(*conjunction->right, known) : std::nullopt;
            if (!right)
                return std::nullopt;
            return k::ProofTerm::conjunction_introduction(std::move(*left), std::move(*right));
        }
        return by_arithmetic(goal, known);
    }

    // Evidence for `goal` by taking cases on a selection a premise states
    // something about: a route taken where `any`, for `any = x > 0 ? true :
    // y > 0`, supposes `(x > 0 ? true : y > 0) == true`, which says something
    // of `x` and `y` only case by case. Each branch supposes the condition's outcome
    // and the premise with that branch's value in place of the selection,
    // and the kernel derives `premise -> goal` from the motive itself.
    //
    // Attempted only where nothing else closed the goal, so a proof that needs
    // no such split is found exactly as before. A failed attempt gives back
    // the case splits its branches spent.
    std::optional<k::ProofTerm> by_premise_selection(const k::Proposition& goal) {
        for (std::size_t index = premises_.size(); index > 0; --index) {
            if (premises_[index - 1].selected || premises_[index - 1].restated) {
                continue;
            }
            const auto premise = k::shift(premises_[index - 1].proposition,
                                          static_cast<std::uint32_t>(binders_.size() - premises_[index - 1].binders));
            const auto* equality = std::get_if<k::Eq>(&premise.node);
            const auto selection = equality != nullptr ? first_selection(*equality) : std::nullopt;
            if (!selection) {
                continue;
            }
            auto stated = obligations::rewrite_context(premise, *selection);
            if (!stated) {
                continue;
            }
            if (++selection_splits_ > kMaxSelectionSplits) {
                return std::nullopt;
            }
            const auto& branch = std::get<k::Prim>(selection->node);
            const auto arm = [&](bool taken) {
                return under_premise(k::predicate(branch.arguments[0], taken), [&] {
                    return under_premise(k::instantiate(*stated, branch.arguments[taken ? 1 : 2]),
                                         [&] { return prove(goal); });
                });
            };
            const Splits spent = splits_;
            premises_[index - 1].selected = true;
            auto when_true = arm(true);
            auto when_false = when_true ? arm(false) : std::nullopt;
            premises_[index - 1].selected = false;
            if (!when_true || !when_false) {
                splits_ = spent;
                continue;
            }
            auto cases = k::ProofTerm::conditional_elimination(
                k::Type{branch.type}, branch.arguments[0], branch.arguments[1], branch.arguments[2],
                k::Proposition::implication(*stated, k::shift(goal, 1)), std::move(*when_true), std::move(*when_false));
            return k::ProofTerm::implication_elimination(
                k::Proposition::implication(premise, goal), std::move(cases),
                k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises_.size() - index)}));
        }
        return std::nullopt;
    }

    // Runs `body` with `premise` in scope, and wraps what it returns in the
    // introduction that puts the premise there. The premise is recorded at the
    // current binder depth, so the hypothesis indices the leaves use match the
    // introductions the proof term actually has.
    template <typename Body>
    std::optional<k::ProofTerm> under_premise(k::Proposition premise, Body&& body, bool restated = false) {
        premises_.push_back(Premise{premise, binders_.size()});
        premises_.back().restated = restated;
        auto proof = std::forward<Body>(body)();
        premises_.pop_back();
        if (!proof) {
            return std::nullopt;
        }
        return k::ProofTerm::implication_introduction(std::move(premise), std::move(*proof));
    }

    // Case analysis on a boolean `condition`, as a selection between one and
    // zero whose motive ignores the value. Both branch proofs are implications
    // from the condition's own truth, which is what the kernel derives for them.
    static k::ProofTerm cases_on(const k::Term& condition, const k::Proposition& goal, k::ProofTerm when_true,
                                 k::ProofTerm when_false) {
        return k::ProofTerm::conditional_elimination(k::Type{k::kBoolean}, condition, k::Term::literal(k::kBoolean, 1),
                                                     k::Term::literal(k::kBoolean, 0), k::shift(goal, 1),
                                                     std::move(when_true), std::move(when_false));
    }

    // Evidence for a disjunctive goal by establishing one of its sides. Which
    // side holds is not decided here: each is attempted and the kernel accepts
    // only evidence that really establishes the side it names.
    std::optional<k::ProofTerm> by_disjunction(const k::Proposition& goal) {
        const auto& disjunction = std::get<k::Or>(goal.node);
        for (const bool right : {false, true}) {
            const k::Proposition& side = right ? *disjunction.right : *disjunction.left;
            if (auto evidence = prove(side)) {
                return k::ProofTerm::disjunction_introduction(std::move(*evidence), right);
            }
        }
        // No side holds on its own. Where a decidability principle covers the
        // sides, the goal is still provable by taking them as cases.
        if (!can_decide(goal)) {
            return std::nullopt;
        }
        return derive_decidable_cases(goal);
    }

    // The case analysis `can_decide` promised. No side holds alone, so the goal
    // is proven by splitting on the first side's decision: where it holds the
    // goal is that side, and where it fails that failure is a premise for the
    // rest.
    //
    // The split is on a comparison the machine decides, so the two branches are
    // exhaustive by construction. Each branch is closed by the ordinary search,
    // and every step is a kernel rule checked independently.
    //
    // Every case comes from a decidability principle applied to a machine
    // comparison. Nothing here grants `P || not P` for an arbitrary `P`: a goal
    // that needs excluded middle over an undecided proposition stays unproven
    // (`SPEC.md` 7.8, `FOUNDATIONS.md` 2.6).
    std::optional<k::ProofTerm> derive_decidable_cases(const k::Proposition& goal) {
        if (++splits_.cases > kMaxCaseSplits) {
            return std::nullopt;
        }
        const auto& disjunction = std::get<k::Or>(goal.node);
        const auto decision = decide(*disjunction.left);
        if (!decision) {
            return std::nullopt;
        }
        // Each branch establishes the whole disjunction, by the side its own
        // premise settles. The introduction of that side sits inside the
        // introduction of the premise, because the kernel states each branch of
        // a case analysis as an implication from the condition's own truth.
        auto when_true = under_premise(k::predicate(*decision, true), [&] {
            auto side = prove(*disjunction.left);
            if (!side) {
                return side;
            }
            return std::optional{k::ProofTerm::disjunction_introduction(std::move(*side), false)};
        });
        if (!when_true) {
            return std::nullopt;
        }
        auto when_false = under_premise(k::predicate(*decision, false), [&] {
            // The remaining sides are the rest of the same enumeration, so they
            // are continued directly rather than judged as a domain again.
            auto side = std::holds_alternative<k::Or>(disjunction.right->node) ? by_side_or_cases(*disjunction.right)
                                                                               : prove(*disjunction.right);
            if (!side) {
                return side;
            }
            return std::optional{k::ProofTerm::disjunction_introduction(std::move(*side), true)};
        });
        if (!when_false) {
            return std::nullopt;
        }
        return cases_on(*decision, goal, std::move(*when_true), std::move(*when_false));
    }

    // One side of an enumeration, or a further split of the sides that remain.
    // The domain was judged where the whole disjunction was in hand.
    std::optional<k::ProofTerm> by_side_or_cases(const k::Proposition& goal) {
        const auto& disjunction = std::get<k::Or>(goal.node);
        for (const bool right : {false, true}) {
            const k::Proposition& side = right ? *disjunction.right : *disjunction.left;
            if (auto evidence = prove(side)) {
                return k::ProofTerm::disjunction_introduction(std::move(*evidence), right);
            }
        }
        return derive_decidable_cases(goal);
    }

    // A goal arithmetic cannot state, such as an equality of structured values,
    // still follows from premises that are contradictory on their own: they are
    // refuted into `False` with no goal taking part, and the goal is closed from
    // that by falsity elimination.
    std::optional<k::ProofTerm> by_arithmetic(const k::Proposition& goal) const {
        return by_arithmetic(goal, facts());
    }

    // The same from `known`, attempting first the facts connected to the goal
    // (relevance.hpp), whose evidence alone then enters the proof.
    std::optional<k::ProofTerm> by_arithmetic(const k::Proposition& goal,
                                              const std::vector<k::ArithmeticFact>& known) const {
        const auto* equality = std::get_if<k::Eq>(&goal.node);
        if (equality == nullptr && !std::holds_alternative<k::Falsity>(goal.node)) {
            return std::nullopt;
        }
        const bool stated = equality == nullptr || equality->type.is_integer();
        if (stated && equality != nullptr) {
            const std::vector<bool> connected = connected_facts(known, goal);
            if (std::ranges::contains(connected, false)) {
                if (auto proof = refuted(known, connected, goal)) {
                    return proof;
                }
            }
        }
        auto proof = refuted(known, std::vector<bool>(known.size(), true), stated ? goal : k::Proposition::falsity());
        if (!proof) {
            return std::nullopt;
        }
        return stated ? proof : k::ProofTerm::falsity_elimination(std::move(*proof));
    }

    // Evidence for `goal` by linear arithmetic from the facts of `known` that
    // `chosen` marks.
    std::optional<k::ProofTerm> refuted(const std::vector<k::ArithmeticFact>& known, const std::vector<bool>& chosen,
                                        const k::Proposition& goal) const {
        std::vector<k::Proposition> propositions;
        for (std::size_t index = 0; index < known.size(); ++index) {
            if (chosen[index]) {
                propositions.push_back(known[index].proposition);
            }
        }
        const auto system = k::arithmetic_system(context_, propositions, goal, k::CoreLimits{}, binders_);
        if (!system) {
            return std::nullopt;
        }
        auto certificate = refutation::refute(*system);
        if (!certificate) {
            return std::nullopt;
        }
        std::vector<k::ArithmeticFact> used;
        for (std::size_t index = 0; index < known.size(); ++index) {
            if (chosen[index]) {
                used.push_back(known[index]);
            }
        }
        return k::ProofTerm::linear_arithmetic(std::move(used), std::move(*certificate));
    }

    bool definitional(const k::Proposition& goal) const {
        const auto* equality = std::get_if<k::Eq>(&goal.node);
        if (equality == nullptr)
            return false;
        const auto lhs = k::normalize(context_, equality->lhs, k::CoreLimits{});
        const auto rhs = k::normalize(context_, equality->rhs, k::CoreLimits{});
        return lhs && rhs && *lhs == *rhs;
    }

    k::Type type_of_variable(std::uint32_t index) const {
        return binders_[binders_.size() - 1 - index];
    }

    // Rewrites with the premises' equalities, and with equalities between
    // variables that arithmetic establishes, until nothing applies; then closes
    // what is left definitionally or by arithmetic.
    std::optional<k::ProofTerm> rewrite_then_close(const k::Proposition& goal) {
        std::vector<Equality> known;
        for (const auto& fact : facts()) {
            const auto& equality = std::get<k::Eq>(fact.proposition.node);
            if (equality.type == k::Type{k::kBoolean})
                continue;
            known.push_back(Equality{equality.type, equality.lhs, equality.rhs, *fact.evidence});
        }
        // The float comparisons and classes literal bounds decide, each by
        // rows of the kernel's table, rewritten first (float_bounds.hpp).
        FloatDecisions floats = float_decisions(goal, float_search());
        for (FloatDecision& decided : floats.decided) {
            known.push_back(Equality{k::Type{k::kBoolean}, std::move(decided.atom), std::move(decided.value),
                                     std::move(decided.evidence)});
        }

        std::vector<Rewrite> steps;
        k::Proposition current = goal;
        std::size_t derivations = 0;
        for (int round = 0; round < 4; ++round) {
            const bool changed = rewrite(current, known, steps);
            std::vector<Equality> derived = derive(current, known, derivations);
            if (derived.empty() && !changed)
                break;
            for (auto& equality : derived)
                known.push_back(std::move(equality));
        }

        // A goal arithmetic does not close may be a row of the float lemma
        // table once rewritten (float_rows.hpp).
        std::optional<k::ProofTerm> proof =
            definitional(current) ? k::ProofTerm::reflexivity() : by_arithmetic(current).or_else([&] {
                return float_row_evidence(current, float_search(), float_budget_);
            });
        if (!proof)
            return float_cases(goal, floats.cases, float_search(), float_budget_);
        for (auto& step : std::views::reverse(steps)) {
            proof = k::ProofTerm::equality_elimination(step.equality.type, step.equality.lhs, step.equality.rhs,
                                                       step.motive, step.equality.evidence, std::move(*proof));
        }
        return proof;
    }

    FloatSearch float_search() {
        return {&context_, [this] { return premises_in_scope(); }, binders_,
                [this](const k::Proposition& next) { return prove(next); }};
    }

    // Rewrites left to right wherever a left side occurs, never with an
    // equality whose right side contains its left side.
    static bool rewrite(k::Proposition& current, const std::vector<Equality>& known, std::vector<Rewrite>& steps) {
        bool changed = false;
        for (std::size_t budget = 0; budget < kMaxRewrites; ++budget) {
            bool applied = false;
            for (const auto& equality : std::views::reverse(known)) {
                if (equality.lhs == equality.rhs || occurs(equality.rhs, equality.lhs))
                    continue;
                auto motive = obligations::rewrite_context(current, equality.lhs);
                if (!motive)
                    continue;
                current = k::instantiate(*motive, equality.rhs);
                steps.push_back(Rewrite{equality, std::move(*motive)});
                applied = true;
                break;
            }
            if (!applied)
                break;
            changed = true;
        }
        return changed;
    }

    // Equalities between a variable of the goal and another variable of the
    // same type, where arithmetic over the premises proves them.
    std::vector<Equality> derive(const k::Proposition& current, const std::vector<Equality>& known,
                                 std::size_t& derivations) const {
        std::vector<Equality> derived;
        const auto* equality = std::get_if<k::Eq>(&current.node);
        if (equality == nullptr)
            return derived;
        std::set<std::uint32_t> mentioned;
        variables_of(equality->lhs, mentioned);
        variables_of(equality->rhs, mentioned);
        for (const std::uint32_t variable : mentioned) {
            if (variable >= binders_.size())
                continue;
            for (std::uint32_t other = 0; other < binders_.size(); ++other) {
                if (other == variable || !(type_of_variable(other) == type_of_variable(variable))) {
                    continue;
                }
                const auto lhs = k::Term::variable(k::VarIndex{variable});
                const auto rhs = k::Term::variable(k::VarIndex{other});
                const bool already = std::ranges::any_of(known, [&](const Equality& e) {
                    return (e.lhs == lhs && e.rhs == rhs) || (e.lhs == rhs && e.rhs == lhs);
                });
                if (already || ++derivations > kMaxDerivations)
                    continue;
                const k::Type type = type_of_variable(variable);
                const auto proposition = k::Proposition::equality(type, lhs, rhs);
                if (auto proof = by_arithmetic(proposition)) {
                    derived.push_back(Equality{type, lhs, rhs, std::move(*proof)});
                }
            }
        }
        return derived;
    }

    const k::Context& context_;
    bool rewriting_;
    // Whether a selection the premises decide is taken cases on before any
    // other (decided_cases.hpp).
    bool decided_first_;
    DecidedBudget decided_;
    std::vector<k::Type> binders_;
    std::vector<Premise> premises_;
    // Case analyses opened, and those on a selection among counts apart.
    struct Splits {
        std::size_t cases = 0;
        std::size_t counts = 0;
    } splits_;
    // The counts whose selections are being taken cases on (selections.hpp).
    std::vector<k::Term> counting_;
    std::size_t selection_splits_ = 0;
    std::size_t implied_premises_ = 0;
    std::size_t witness_attempts_ = 0;
    // How many searches the current goal is inside (`prove`).
    std::size_t searching_ = 0;
    std::vector<k::Proposition> implying_;
    BooleanBudget boolean_budget_;
    FloatBudget float_budget_;
};

} // namespace

std::optional<kernel::ProofTerm> arithmetic_evidence(const kernel::Context& context, const kernel::Proposition& goal,
                                                     bool rewriting, bool decided_first) {
    Prover prover(context, rewriting, decided_first);
    return prover.prove(goal);
}

} // namespace cppl::automation
