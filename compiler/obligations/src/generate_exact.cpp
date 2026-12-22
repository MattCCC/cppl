// `exact` with evidence that states the goal behind premises.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "generate_detail.hpp"

#include <cstddef>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail::generation {

// SPEC: PROOF-012, PROOF-016. `exact e;` accepts the evidence `let h : G = e;`
// accepts for its goal `G`: where `e` states `G` behind premises, as a law with
// an `expects` clause does, each premise is established where the statement
// stands, from the premises standing there, and the kernel checks the evidence
// that establishes it. No premise becomes a goal of its own, which is what
// distinguishes `exact` from `apply`.
std::optional<std::optional<kernel::ProofTerm>> exact_in_scope(Body& body, const vir::ProofStep& step,
                                                               const vir::Reference& reference,
                                                               const std::vector<vir::Expr>& arguments,
                                                               const kernel::Proposition& goal,
                                                               diagnostics::Engine& engine) {
    std::vector<kernel::Type> binders;
    const kernel::Proposition* inner = under_quantifiers(goal, binders);
    const std::size_t depth = body.depth + binders.size();
    std::optional<kernel::ProofTerm> term;
    {
        const Underneath introduced(body, binders);
        std::optional<Instantiation> evidence = named_evidence(body, step, reference, engine);
        if (!evidence.has_value())
            return std::optional<kernel::ProofTerm>{};
        std::optional<Instantiation> instantiated = instantiate_evidence(
            body.proof, reference, std::move(*evidence), arguments, depth, body.definitions, body.program, engine);
        if (!instantiated.has_value())
            return std::optional<kernel::ProofTerm>{};

        const auto states = [&](const kernel::Proposition& stated) {
            return stated == *inner || convertible(body.context, stated, *inner);
        };
        // Only evidence whose conclusion, behind its premises, is the goal is
        // read this way; any other is refused where the statement is.
        const kernel::Proposition* tail = &instantiated->proposition;
        while (!states(*tail)) {
            const auto* implication = std::get_if<kernel::Implies>(&tail->node);
            if (implication == nullptr)
                return std::nullopt;
            tail = &*implication->conclusion;
        }
        if (tail == &instantiated->proposition)
            return std::nullopt;

        if (!certify_instantiation(body, *instantiated, step.location, reference.name, engine))
            return std::optional<kernel::ProofTerm>{};
        if (std::optional<Instantiation> member =
                at_members(body, candidates_of(body, arguments), *instantiated, states)) {
            instantiated = std::move(member);
        }
        std::optional<kernel::Proposition> unproven;
        if (!states(instantiated->proposition) &&
            !discharge_named_premises(body.context, instantiated->proposition, instantiated->term, body.binders,
                                      standing_assumptions(body), body.automation, inner, &unproven)) {
            report(engine, diagnostics::Category::ProofFailure, step.location,
                   "'" + reference.name + "' establishes the goal only under premises not proven here",
                   with_owed(body, reference, arguments, unproven,
                             "every premise before its conclusion must be proven where 'exact' stands (SPEC.md "
                             "PROOF-016): " +
                                 kernel::describe(instantiated->proposition)));
            return std::optional<kernel::ProofTerm>{};
        }
        term = instantiated->proposition == *inner
                   ? std::move(instantiated->term)
                   : converted(instantiated->proposition, *inner, std::move(instantiated->term));
    }
    return std::optional<kernel::ProofTerm>{quantify(binders, std::move(*term))};
}

} // namespace cppl::obligations::detail::generation
