// Derivations by the existential rules: a witness introduced, and an
// existential opened for a goal that cannot name its witness.

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "kernel_generator_detail.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <variant>

namespace cppl::testing::kernel_generator {

using detail::Derivation;
using detail::Generator;
using detail::kBoolean;
using detail::Scope;

namespace {

// Whether `proposition`, stated under one more binder than its surroundings,
// does not mention that binder: removing it and putting it back restores it.
bool independent_of_innermost(const k::Proposition& proposition) {
    const k::Proposition outside = k::instantiate(proposition, k::Term::literal(kBoolean, 0));
    return k::shift(outside, 1) == proposition;
}

} // namespace

// Evidence for some proposition, abstracted over a witness it mentions, or
// does not. The body states the derived proposition with the witness's
// occurrences replaced by the bound variable, so the witness's instance is
// exactly what the evidence establishes. Perturbed, the witness is another
// term or of another type, the binder is restated as another type, or the
// body as another proposition.
Derivation Generator::existential_introduction(Scope& scope, unsigned depth) {
    const std::size_t mark = scope.hypotheses.size();
    Derivation instance = premise(scope, depth);
    k::Type bound = binder();
    std::optional<k::Term> witness = argument(scope, bound);
    if (!witness) {
        bound = as_type(small_integer());
        witness = integer_term(scope.locals, bound.integer_type(), 2);
    }
    k::Proposition body = abstract(k::shift(instance.proposition, 1), k::shift(*witness, 1), 0);
    const k::Proposition goal = k::Proposition::exists(bound, body);
    k::Type stated = bound;
    k::Term given = *witness;
    if (perturb()) {
        switch (below(4)) {
            case 0:
                if (auto other = argument(scope, bound)) {
                    given = std::move(*other);
                }
                break;
            case 1:
                given = literal(any_integer());
                break;
            case 2:
                stated = binder();
                break;
            default:
                scope.locals.push_back(bound);
                body = proposition(scope.locals, 2);
                scope.locals.pop_back();
                break;
        }
    }
    return discharge(
        scope, mark,
        Derivation{goal, k::ProofTerm::existential_introduction(std::move(stated), std::move(given), std::move(body),
                                                                std::move(instance.proof))});
}

// An existential from scope, supposed, or introduced here, opened for a goal
// derived under a fresh binder for its witness and the body's premise about
// it. A goal that mentions the witness cannot leave that scope, so it is
// replaced by reflexivity unless perturbed into claiming the witness escaped,
// which the kernel must refuse. Perturbed otherwise, the existential is
// restated as a universal with the same body, or the goal as another.
Derivation Generator::existential_elimination(Scope& scope, unsigned depth) {
    const std::size_t mark = scope.hypotheses.size();
    k::Proposition existential = k::Proposition::falsity();
    k::ProofTerm evidence = k::ProofTerm::reflexivity();
    const auto existing =
        find(scope, [](const k::Proposition& p) { return std::holds_alternative<k::Exists>(p.node); });
    const std::uint32_t source = below(3);
    if (source == 0 && existing) {
        existential = available(scope, *existing);
        evidence = use(scope, *existing);
    } else if (source == 1) {
        const k::Type bound = binder();
        scope.locals.push_back(bound);
        k::Proposition body = proposition(scope.locals, 2);
        scope.locals.pop_back();
        existential = k::Proposition::exists(bound, std::move(body));
        evidence = use(scope, suppose(scope, existential));
    } else {
        Derivation introduced = existential_introduction(scope, depth);
        existential = std::move(introduced.proposition);
        evidence = std::move(introduced.proof);
    }
    const auto* opened = std::get_if<k::Exists>(&existential.node);
    if (opened == nullptr) {
        // A perturbed introduction may have discharged premises into an
        // implication; there is nothing to open.
        return discharge(scope, mark, Derivation{existential, std::move(evidence)});
    }

    scope.locals.push_back(opened->binder);
    const std::size_t inner_mark = scope.hypotheses.size();
    suppose(scope, *opened->body);
    Derivation inner = derive(scope, depth - 1);
    inner = discharge(scope, inner_mark, std::move(inner));
    scope.locals.pop_back();

    // `inner` is `body -> Q'` under the witness's binder.
    const auto& implication = std::get<k::Implies>(inner.proposition.node);
    const k::Proposition& under = *implication.conclusion;
    // Where the goal mentions the witness, it is claimed at some term in its
    // place, which is the witness escaping its scope.
    const std::optional<k::Term> filler = argument(scope, opened->binder);
    k::Proposition goal = k::instantiate(under, filler ? *filler : k::Term::literal(kBoolean, 0));
    k::ProofTerm consequence = k::ProofTerm::forall_introduction(opened->binder, std::move(inner.proof));
    k::Proposition restated = existential;
    if (!independent_of_innermost(under) && !perturb()) {
        return discharge(scope, mark, reflexivity(scope, 0));
    }
    if (perturb()) {
        if (one_in(2)) {
            restated = k::Proposition::for_all(opened->binder, *opened->body);
        } else {
            goal = proposition(scope.locals, 1);
        }
    }
    return discharge(
        scope, mark,
        Derivation{std::move(goal), k::ProofTerm::existential_elimination(std::move(restated), std::move(evidence),
                                                                          std::move(consequence))});
}

} // namespace cppl::testing::kernel_generator
