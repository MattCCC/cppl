#include "disjunctions.hpp"

#include "boolean_cases.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "decidable_sides.hpp"

#include <functional>
#include <optional>
#include <utility>
#include <variant>

namespace cppl::automation {

namespace {

namespace k = kernel;

class Disjunctions {
  public:
    Disjunctions(const BooleanSearch& search, const std::function<bool()>& opening, bool directed)
        : search_(search),
          opening_(opening),
          directed_(directed) {}

    // Evidence for a disjunctive goal by establishing one of its sides. Which
    // side holds is not decided here: each is attempted and the kernel accepts
    // only evidence that really establishes the side it names.
    std::optional<k::ProofTerm> by_disjunction(const k::Proposition& goal) {
        const auto& disjunction = std::get<k::Or>(goal.node);
        // In the decided-first pass, the sides of a disjunction the cases
        // below reach are tried by arithmetic alone, each side that is itself
        // a disjunction not at all: those cases prove each side in full.
        const bool enumerated = directed_ && can_decide(goal, true);
        for (const bool right : {false, true}) {
            const k::Proposition& side = right ? *disjunction.right : *disjunction.left;
            if (enumerated && std::holds_alternative<k::Or>(side.node)) {
                continue;
            }
            if (auto evidence = enumerated ? search_.arithmetic(side) : search_.prove(side)) {
                return k::ProofTerm::disjunction_introduction(std::move(*evidence), right);
            }
        }
        // No side holds on its own. Where a decidability principle covers the
        // sides, the goal is still provable by taking them as cases.
        if (!can_decide(goal, directed_)) {
            return std::nullopt;
        }
        return derive_decidable_cases(goal);
    }

  private:
    // Case analysis on a boolean `condition`, as a selection between one and
    // zero whose motive ignores the value. Both branch proofs are implications
    // from the condition's own truth, which is what the kernel derives for them.
    static k::ProofTerm cases_on(const k::Term& condition, const k::Proposition& goal, k::ProofTerm when_true,
                                 k::ProofTerm when_false) {
        return k::ProofTerm::conditional_elimination(k::Type{k::kBoolean}, condition, k::Term::literal(k::kBoolean, 1),
                                                     k::Term::literal(k::kBoolean, 0), k::shift(goal, 1),
                                                     std::move(when_true), std::move(when_false));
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
        const auto& disjunction = std::get<k::Or>(goal.node);
        if (const auto* inner = std::get_if<k::Or>(&disjunction.left->node); inner != nullptr && directed_) {
            return by_reassociation(*inner, *disjunction.right);
        }
        if (!opening_()) {
            return std::nullopt;
        }
        const auto decision = decide(*disjunction.left);
        if (!decision) {
            return std::nullopt;
        }
        // Each branch establishes the whole disjunction, by the side its own
        // premise settles. The introduction of that side sits inside the
        // introduction of the premise, because the kernel states each branch of
        // a case analysis as an implication from the condition's own truth.
        auto when_true = search_.supposing(k::predicate(*decision, true), [&] {
            auto side = search_.prove(*disjunction.left);
            if (!side) {
                return side;
            }
            return std::optional{k::ProofTerm::disjunction_introduction(std::move(*side), false)};
        });
        if (!when_true) {
            return std::nullopt;
        }
        auto when_false = search_.supposing(k::predicate(*decision, false), [&] {
            // The remaining sides are the rest of the same enumeration, so they
            // are continued directly rather than judged as a domain again.
            auto side = std::holds_alternative<k::Or>(disjunction.right->node) ? by_side_or_cases(*disjunction.right)
                                                                               : search_.prove(*disjunction.right);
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

    // `(a || b) || c`, as C++ associates `||`, by cases on `a || (b || c)`,
    // whose first side is the one a decision splits on, and disjunction
    // elimination from that: each side of it introduces the same side of the
    // goal.
    std::optional<k::ProofTerm> by_reassociation(const k::Or& inner, const k::Proposition& last) {
        const k::Proposition rest = k::Proposition::disjunction(*inner.right, last);
        const k::Proposition rotated = k::Proposition::disjunction(*inner.left, rest);
        auto evidence = derive_decidable_cases(rotated);
        if (!evidence) {
            return std::nullopt;
        }
        const auto here = k::ProofTerm::hypothesis(k::HypothesisIndex{0});
        const auto inner_side = [&](bool right) {
            return k::ProofTerm::disjunction_introduction(k::ProofTerm::disjunction_introduction(here, right), false);
        };
        auto from_rest = k::ProofTerm::disjunction_elimination(
            rest, here, k::ProofTerm::implication_introduction(*inner.right, inner_side(true)),
            k::ProofTerm::implication_introduction(last, k::ProofTerm::disjunction_introduction(here, true)));
        return k::ProofTerm::disjunction_elimination(
            rotated, std::move(*evidence), k::ProofTerm::implication_introduction(*inner.left, inner_side(false)),
            k::ProofTerm::implication_introduction(rest, std::move(from_rest)));
    }

    // One side of an enumeration, or a further split of the sides that remain.
    // The domain was judged where the whole disjunction was in hand.
    // In the decided-first pass, as in `by_disjunction`, sides are tried by
    // arithmetic alone and the sides that remain only by the split, so the
    // search is linear in the sides.
    std::optional<k::ProofTerm> by_side_or_cases(const k::Proposition& goal) {
        const auto& disjunction = std::get<k::Or>(goal.node);
        for (const bool right : {false, true}) {
            const k::Proposition& side = right ? *disjunction.right : *disjunction.left;
            if (right && directed_ && std::holds_alternative<k::Or>(side.node)) {
                continue;
            }
            if (auto evidence = directed_ ? search_.arithmetic(side) : search_.prove(side)) {
                return k::ProofTerm::disjunction_introduction(std::move(*evidence), right);
            }
        }
        return derive_decidable_cases(goal);
    }

    const BooleanSearch& search_;
    const std::function<bool()>& opening_;
    bool directed_;
};

} // namespace

std::optional<kernel::ProofTerm> disjunction_evidence(const kernel::Proposition& goal, const BooleanSearch& search,
                                                      const std::function<bool()>& opening, bool directed) {
    return Disjunctions(search, opening, directed).by_disjunction(goal);
}

} // namespace cppl::automation
