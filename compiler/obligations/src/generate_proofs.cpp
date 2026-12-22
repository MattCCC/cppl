// Proving a written proof body: its statements, the premises it supposes,
// and the evidence it names and transports.

#include "cppl/decomposition/decomposition.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "generate_detail.hpp"
#include "law_evidence.hpp"
#include "lowering.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <iterator>
#include <map>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations {

using detail::generation::ApplicationStep;
using detail::generation::at_members;
using detail::generation::Body;
using detail::generation::Candidate;
using detail::generation::candidates_of;
using detail::generation::certify_instantiation;
using detail::generation::converted;
using detail::generation::convertible;
using detail::generation::established_here;
using detail::generation::inferred_arguments;
using detail::generation::InferredArguments;
using detail::generation::instantiate_evidence;
using detail::generation::Instantiation;
using detail::generation::kConverted;
using detail::generation::kRange;
using detail::generation::kUnnamed;
using detail::generation::lower_proposition;
using detail::generation::lower_truth;
using detail::generation::named_evidence;
using detail::generation::open_ranges;
using detail::generation::Opened;
using detail::generation::outer_equality;
using detail::generation::owes_definedness;
using detail::generation::premises_before_the_goal;
using detail::generation::prove;
using detail::generation::quantify;
using detail::generation::report;
using detail::generation::transport;
using detail::generation::under_quantifiers;
using detail::generation::Underneath;
using detail::generation::unspelled_membership;
using detail::generation::Watched;

namespace {

// Remembers what a statement called the premise numbered `position`.
void call_premise(Watched& watched, std::uint32_t position, const std::string& name) {
    if (watched.trace != nullptr) {
        watched.premises[position] = name;
    }
}

// Where a trusted premise stands among the hypotheses in scope. The trusted
// premises are introduced before anything the body assumes, so each counts back
// past every standing premise.
std::optional<kernel::HypothesisIndex> trusted_hypothesis(const Body& body, vir::LawId law) {
    if (body.trusted == nullptr)
        return std::nullopt;
    const auto found =
        std::ranges::find_if(*body.trusted, [law](const TrustedPremise& premise) { return premise.law == law; });
    if (found == body.trusted->end())
        return std::nullopt;
    const auto position = static_cast<std::size_t>(std::distance(body.trusted->begin(), found));
    return kernel::HypothesisIndex{
        static_cast<std::uint32_t>(body.assumptions.size() + (body.trusted->size() - 1 - position))};
}

// Proves what stands behind the definedness a goal owes in front of it, with the
// goal's quantifiers and memberships introduced. The condition is established
// from what stands here, as an evidence argument's is.
template <typename Statement>
std::optional<kernel::ProofTerm> beyond_requirement(Body& body, const vir::ProofStep& step, const Opened& opened,
                                                    const kernel::And& owed, diagnostics::Engine& engine,
                                                    const Statement& statement) {
    std::optional<kernel::ProofTerm> term;
    {
        const Underneath introduced(body, opened.binders);
        for (const kernel::Proposition& membership : opened.memberships) {
            body.assumptions.emplace_back(kRange, membership);
        }
        std::optional<kernel::ProofTerm> required = established_here(body, *owed.left);
        if (!required.has_value()) {
            report(engine, diagnostics::Category::ProofFailure, step.location,
                   "an operation in the goal of proof '" + body.proof.name + "' is not shown to be defined here",
                   "what the goal states requires " + kernel::describe(*owed.left));
            return std::nullopt;
        }
        term = statement(*owed.right);
        if (!term.has_value()) {
            return std::nullopt;
        }
        term = kernel::ProofTerm::conjunction_introduction(std::move(*required), std::move(*term));
    }
    for (const kernel::Proposition& membership : std::views::reverse(opened.memberships)) {
        term = kernel::ProofTerm::implication_introduction(membership, std::move(*term));
    }
    return quantify(opened.binders, std::move(*term));
}

// `assume h : P;` names the premise the goal supposes. It introduces the
// quantifiers standing in front of that premise, because a premise stated of
// the proof's parameters is only visible underneath them.
//
// Nothing is assumed that the goal did not already suppose: the proposition
// written here is compared with the goal's own premise, and the hypothesis
// exists only because the implication introduction below puts it there.
//
// The membership of a parameter stands in front of the premise its declaration
// writes. It may be named like any other premise; where the statement names the
// premise behind it instead, it is introduced unnamed. An implication whose
// premise evaluates an operation owes that operation's definedness in front of
// it; that condition is established here, and the premise named is what the
// statement states where it holds.
std::optional<kernel::ProofTerm> suppose(Body& body, const vir::ProofStep& step, const vir::AssumeStep& assumed,
                                         const kernel::Proposition& goal, std::uint32_t position,
                                         diagnostics::Engine& engine) {
    std::vector<kernel::Type> binders;
    const kernel::Proposition* inner = under_quantifiers(goal, binders);
    const std::size_t depth = body.depth + binders.size();

    // SPEC: FORALL-001, PROOF-008. The statement's own quantifiers
    // start after the source parameters. Quantifiers opened on the
    // goal do not take a source position. Shift only the free variables.
    const auto parameters = std::min(body.source_parameters, depth);
    const auto extra = static_cast<std::uint32_t>(depth - parameters);
    auto written = lower_proposition(assumed.proposition, body.program, body.definitions, parameters);
    if (!written) {
        report(engine, diagnostics::Category::UnsupportedSemantics, step.location,
               "the assumed proposition cannot be stated: " + written.error().reason);
        return std::nullopt;
    }
    if (extra != 0)
        *written = kernel::shift(*written, extra);
    std::optional<kernel::Proposition> truth;
    if (body.partial) {
        if (auto stated = lower_truth(assumed.proposition, body.program, body.definitions, parameters))
            truth = kernel::shift(*stated, extra);
    }
    const auto states = [&](const kernel::Proposition& premise) {
        return premise == *written || premise == truth;
    };
    // Case premises already stand in the context. Naming one does not create
    // another assumption or consume an implication from the enclosing goal.
    const auto standing = [&](std::uint32_t unnamed) -> std::optional<std::size_t> {
        for (std::size_t index = body.assumptions.size(); index > 0; --index) {
            const auto& premise = body.assumptions[index - 1];
            if (premise.first != unnamed)
                continue;
            const auto shifted = kernel::shift(premise.second, static_cast<std::uint32_t>(binders.size()));
            if (states(shifted) || convertible(body.context, shifted, *written))
                return index - 1;
        }
        return std::nullopt;
    };
    const auto named = [&](std::size_t index) -> std::optional<kernel::ProofTerm> {
        const auto premise = kernel::shift(body.assumptions[index].second, static_cast<std::uint32_t>(binders.size()));
        if (!states(premise)) {
            // Introduce the converted statement only for the remaining
            // proof. The original premise supplies its evidence, even
            // when the goal has introduced more binders since the split.
            const Underneath introduced(body, binders);
            body.assumptions[index].first = kConverted;
            const auto offset = static_cast<std::uint32_t>(body.assumptions.size() - 1 - index);
            auto source = kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{offset});
            body.assumptions.emplace_back(position, written.value());
            auto rest = prove(body, *inner, engine);
            if (!rest)
                return std::nullopt;
            auto use = kernel::ProofTerm::implication_introduction(*written, std::move(*rest));
            auto result = kernel::ProofTerm::implication_elimination(kernel::Proposition::implication(*written, *inner),
                                                                     std::move(use),
                                                                     converted(premise, *written, std::move(source)));
            return quantify(binders, std::move(result));
        }
        const std::uint32_t unnamed = std::exchange(body.assumptions[index].first, position);
        auto result = prove(body, goal, engine);
        body.assumptions[index].first = unnamed;
        return result;
    };
    if (const auto supplied = standing(kUnnamed)) {
        return named(*supplied);
    }
    const auto* implication = std::get_if<kernel::Implies>(&inner->node);
    std::vector<kernel::Proposition> passed;
    if (implication == nullptr || !states(*implication->premise)) {
        const Opened opened = open_ranges(body, goal);
        const auto* behind = std::get_if<kernel::Implies>(&opened.conclusion->node);
        const auto* owed = body.partial ? std::get_if<kernel::And>(&opened.conclusion->node) : nullptr;
        const auto* beyond = owed != nullptr ? std::get_if<kernel::Implies>(&owed->right->node) : nullptr;
        const auto found = std::ranges::find_if(opened.memberships, states);
        if (beyond != nullptr && found == opened.memberships.end() && states(*beyond->premise)) {
            return beyond_requirement(body, step, opened, *owed, engine, [&](const kernel::Proposition& rest) {
                return suppose(body, step, assumed, rest, position, engine);
            });
        }
        const bool written_behind = behind != nullptr && states(*behind->premise);
        if (found == opened.memberships.end() && !written_behind) {
            if (const auto ranged = standing(kRange))
                return named(*ranged);
        }
        if (found != opened.memberships.end() || written_behind ||
            (behind != nullptr && convertible(body.context, *behind->premise, *written))) {
            passed.assign(opened.memberships.begin(), found);
            const kernel::Proposition* at = inner;
            for (std::size_t index = 0; index < passed.size(); ++index)
                at = &*std::get<kernel::Implies>(at->node).conclusion;
            implication = std::get_if<kernel::Implies>(&at->node);
        }
    }
    if (implication == nullptr) {
        report(engine, diagnostics::Category::ProofFailure, step.location,
               "'" + assumed.name + "' has no matching premise to stand for",
               "the goal here is " + kernel::describe(*inner));
        return std::nullopt;
    }

    // The goal may be an implication from what `P` converts to; `P` then stands by
    // conversion of the premise the goal itself supposes (SPEC.md 15.6.4).
    const bool stated = states(*implication->premise);
    if (!stated && !convertible(body.context, *implication->premise, *written)) {
        report(engine, diagnostics::Category::ProofFailure, step.location,
               "'" + assumed.name + "' does not name the premise this goal supposes",
               "it states " + kernel::describe(*written) + ", and the premise is " +
                   kernel::describe(*implication->premise));
        return std::nullopt;
    }

    std::optional<kernel::ProofTerm> rest;
    {
        // The premise is stated underneath the binders just introduced, so it
        // joins the standing premises after they have been shifted past them.
        const Underneath introduced(body, binders);
        for (const kernel::Proposition& membership : passed) {
            body.assumptions.emplace_back(kRange, membership);
        }
        body.assumptions.emplace_back(stated ? position : kConverted, *implication->premise);
        if (!stated)
            body.assumptions.emplace_back(position, written.value());
        rest = prove(body, *implication->conclusion, engine);
    }
    if (!rest.has_value()) {
        return std::nullopt;
    }

    if (!stated) {
        rest = kernel::ProofTerm::implication_elimination(
            kernel::Proposition::implication(*written, *implication->conclusion),
            kernel::ProofTerm::implication_introduction(*written, std::move(*rest)),
            converted(*implication->premise, *written, kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{0})));
    }

    kernel::ProofTerm term = kernel::ProofTerm::implication_introduction(*implication->premise, std::move(*rest));
    for (const kernel::Proposition& membership : std::views::reverse(passed)) {
        term = kernel::ProofTerm::implication_introduction(membership, std::move(term));
    }
    return quantify(binders, std::move(term));
}

// Runs a statement that uses evidence, or splits the goal, where the
// memberships the goal supposes of its variables stand. The goal the statement
// is given is unchanged, so a later `assume` may still name one of them.
template <typename Statement>
std::optional<kernel::ProofTerm> with_ranges(Body& body, const kernel::Proposition& goal, const Statement& statement) {
    const Opened opened = open_ranges(body, goal);
    const auto stands = [&body](const kernel::Proposition& membership) {
        return std::ranges::any_of(body.assumptions,
                                   [&membership](const auto& premise) { return premise.second == membership; });
    };
    if (opened.memberships.empty() || (opened.binders.empty() && std::ranges::all_of(opened.memberships, stands))) {
        return statement(goal);
    }
    const std::size_t count = opened.memberships.size();
    std::optional<kernel::ProofTerm> term;
    {
        const Underneath introduced(body, opened.binders);
        for (const kernel::Proposition& membership : opened.memberships) {
            body.assumptions.emplace_back(kRange, membership);
        }
        term = statement(*opened.inner);
    }
    if (!term.has_value()) {
        return std::nullopt;
    }
    kernel::Proposition current = *opened.inner;
    for (std::size_t index = 0; index < count; ++index) {
        kernel::Proposition conclusion = *std::get<kernel::Implies>(current.node).conclusion;
        term = kernel::ProofTerm::implication_elimination(
            std::move(current), std::move(*term),
            kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{static_cast<std::uint32_t>(count - 1 - index)}));
        current = std::move(conclusion);
    }
    for (const kernel::Proposition& membership : std::views::reverse(opened.memberships)) {
        term = kernel::ProofTerm::implication_introduction(membership, std::move(*term));
    }
    return quantify(opened.binders, std::move(*term));
}

// Eliminates the premises of the evidence a statement uses, in order, until it
// states `target`. Each is a goal the statements that follow close, except a
// membership no statement can spell, and one that stands here unnamed because
// an `assume` named the premise behind it: those are established here.
std::optional<kernel::ProofTerm> consume(Body& body, const vir::ProofStep& step, const std::string& name,
                                         const std::vector<vir::Expr>& arguments, Instantiation state,
                                         std::size_t premises, const kernel::Proposition& target,
                                         const InferredArguments& inferred, diagnostics::Engine& engine) {
    if (!certify_instantiation(body, state, step.location, name, engine)) {
        return std::nullopt;
    }
    std::vector<Candidate> candidates = premises > 0 ? candidates_of(body, arguments) : std::vector<Candidate>{};
    for (const kernel::Term& term : inferred.terms) {
        if (const auto type = kernel::type_of(body.context, body.binders, term)) {
            candidates.push_back(Candidate{*type, term});
        }
    }
    std::size_t eliminated = 0;
    const auto instantiated = [&] {
        while (eliminated < inferred.terms.size()) {
            const auto* quantified = std::get_if<kernel::Forall>(&state.proposition.node);
            if (quantified == nullptr) {
                return;
            }
            const kernel::Term& argument = inferred.terms[eliminated++];
            kernel::Proposition stated = kernel::instantiate(*quantified->body, argument);
            state.term =
                kernel::ProofTerm::forall_elimination(std::move(state.proposition), std::move(state.term), argument);
            state.proposition = std::move(stated);
        }
    };
    instantiated();
    const std::size_t count =
        inferred.steps.empty() ? premises
                               : static_cast<std::size_t>(std::ranges::count(inferred.steps, ApplicationStep::Premise));
    std::size_t ordinal = 0;
    const std::size_t steps = inferred.steps.empty() ? premises : inferred.steps.size();
    for (std::size_t index = 0; index < steps; ++index) {
        if (const auto* pair = std::get_if<kernel::And>(&state.proposition.node)) {
            // A direct reading takes the right side after the definedness
            // condition. An inferred application records each projection.
            const bool right = inferred.steps.empty() || inferred.steps[index] == ApplicationStep::Right;
            kernel::Proposition stated = right ? *pair->right : *pair->left;
            state.term =
                kernel::ProofTerm::conjunction_elimination(std::move(state.proposition), std::move(state.term), right);
            state.proposition = std::move(stated);
            instantiated();
            continue;
        }
        const auto* implication = std::get_if<kernel::Implies>(&state.proposition.node);
        if (!implication)
            return std::nullopt;
        ++ordinal;
        const kernel::Proposition premise = *implication->premise;
        kernel::Proposition conclusion = *implication->conclusion;

        const auto states_premise = [&premise](const auto& assumption) {
            return assumption.second == premise;
        };
        const auto names_premise = [&](const auto& assumption) {
            return assumption.first != kRange && states_premise(assumption);
        };
        std::optional<kernel::ProofTerm> discharged;
        if (std::ranges::any_of(body.assumptions, states_premise) &&
            std::ranges::none_of(body.assumptions, names_premise)) {
            discharged = established_here(body, premise);
        } else if (const vir::Type* collection = unspelled_membership(body, premise, candidates)) {
            discharged = established_here(body, premise);
            if (!discharged.has_value()) {
                report(engine, diagnostics::Category::ProofFailure, step.location,
                       "an argument of '" + name + "' is not shown to be a value of '" + vir::describe(*collection) +
                           "'",
                       "its membership requires " + kernel::describe(premise));
            }
        } else {
            if (body.watched.trace != nullptr && count > 1) {
                body.watched.branch = "premise " + std::to_string(ordinal) + " of '" + name + "'";
            }
            discharged = prove(body, premise, engine);
        }
        if (!discharged.has_value()) {
            return std::nullopt;
        }
        state.term = kernel::ProofTerm::implication_elimination(std::move(state.proposition), std::move(state.term),
                                                                std::move(*discharged));
        state.proposition = std::move(conclusion);
        instantiated();
    }
    if (convertible(body.context, state.proposition, target)) {
        return converted(state.proposition, target, std::move(state.term));
    }
    return std::move(state.term);
}

// `exact` and `apply` where neither the goal as it stands nor the goal beneath
// its quantifiers is what the evidence states: the goal is read beneath the
// memberships it supposes, and `exact` establishes those its arguments owe. A
// goal that owes an operation's definedness is then read beyond that condition,
// which is established here. What `apply` leaves out of its evidence's arguments is
// read off the goal (SPEC.md 15.6.3). Absent where no reading reaches the goal.
std::optional<std::optional<kernel::ProofTerm>> use_in_range(Body& body, const vir::ProofStep& step,
                                                             const vir::Reference& reference,
                                                             const std::vector<vir::Expr>& arguments, bool exact,
                                                             const kernel::Proposition& goal, std::string& reason,
                                                             diagnostics::Engine& engine) {
    const Opened opened = open_ranges(body, goal);
    std::optional<kernel::ProofTerm> term;
    {
        const Underneath introduced(body, opened.binders);
        for (const kernel::Proposition& membership : opened.memberships) {
            body.assumptions.emplace_back(kRange, membership);
        }
        std::optional<Instantiation> evidence = named_evidence(body, step, reference, engine);
        if (!evidence.has_value()) {
            return std::nullopt;
        }
        std::optional<Instantiation> state =
            instantiate_evidence(body.proof, reference.name, std::move(*evidence), arguments, body.depth,
                                 body.definitions, body.program, engine);
        if (!state.has_value()) {
            return std::nullopt;
        }
        const std::vector<Candidate> candidates = candidates_of(body, arguments);
        std::optional<std::size_t> premises;
        InferredArguments inferred;
        const auto reading = [&](const kernel::Proposition& target) -> std::optional<Instantiation> {
            auto found = at_members(body, candidates, *state, [&](const kernel::Proposition& stated) {
                std::string unstated;
                premises = premises_before_the_goal(body.context, stated, target, exact, unstated, body.partial);
                return premises.has_value();
            });
            if (found.has_value() || exact) {
                return found;
            }
            auto read = inferred_arguments(body, state->proposition, target, reason);
            if (!read.has_value()) {
                return std::nullopt;
            }
            premises = read->steps.size();
            inferred = std::move(*read);
            return state;
        };
        const kernel::Proposition* target = opened.conclusion;
        std::optional<kernel::ProofTerm> required;
        std::optional<Instantiation> reached = reading(*target);
        if (const auto* owed = std::get_if<kernel::And>(&target->node);
            !reached.has_value() && body.partial && owed != nullptr) {
            target = &*owed->right;
            reached = reading(*target);
            required = reached.has_value() ? established_here(body, *owed->left) : std::nullopt;
            if (!required.has_value()) {
                return std::nullopt;
            }
        }
        if (!reached.has_value() || !premises.has_value()) {
            return std::nullopt;
        }
        term =
            consume(body, step, reference.name, arguments, std::move(*reached), *premises, *target, inferred, engine);
        if (term.has_value() && required.has_value()) {
            term = kernel::ProofTerm::conjunction_introduction(std::move(*required), std::move(*term));
        }
    }
    if (!term.has_value()) {
        return std::optional<kernel::ProofTerm>{};
    }
    for (const kernel::Proposition& membership : std::views::reverse(opened.memberships)) {
        term = kernel::ProofTerm::implication_introduction(membership, std::move(*term));
    }
    return std::optional<kernel::ProofTerm>{quantify(opened.binders, std::move(*term))};
}

} // namespace

namespace detail::generation {

// The evidence a statement names, before it is instantiated: a proof this unit
// has already built, what stands for a law, or a premise standing in scope.
std::optional<Instantiation> named_evidence(const Body& body, const vir::ProofStep& step,
                                            const vir::Reference& reference, diagnostics::Engine& engine) {
    if (const auto* assumed = std::get_if<vir::HypothesisRef>(&reference.node)) {
        const auto found = std::ranges::find_if(
            body.assumptions, [&assumed](const auto& entry) { return entry.first == assumed->assumption; });
        if (found == body.assumptions.end()) {
            const auto restated = std::ranges::find_if(
                body.restated, [&assumed](const auto& entry) { return entry.first == assumed->assumption; });
            report(engine, diagnostics::Category::ProofFailure, step.location,
                   "the premise '" + reference.name + "' names is not in scope here",
                   restated != body.restated.end()
                       ? "induction over '" + restated->second +
                             "' supposes it of the value each arm proves; name it " + "there with 'assume'"
                       : "it was assumed for a goal that has already been closed");
            return std::nullopt;
        }

        // A premise is named from the inside out, so its index counts back from
        // the most recently assumed one.
        const auto position = static_cast<std::uint32_t>(
            body.assumptions.size() - 1 - static_cast<std::size_t>(std::distance(body.assumptions.begin(), found)));
        return Instantiation{found->second, kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{position})};
    }

    // Every trusted law this proof rests on was collected from its statements
    // before it was lowered, so a law missing here is a fault in that
    // collection. It is refused rather than left out of what the kernel checks.
    const auto unaccounted = [&](const std::string& law) {
        report(engine, diagnostics::Category::Internal, step.location,
               "trusted law '" + law + "' is used by proof '" + body.proof.name + "' but is not among its premises");
        return std::nullopt;
    };

    if (const auto* trusted = std::get_if<vir::TrustedLawRef>(&reference.node)) {
        const std::optional<kernel::HypothesisIndex> index = trusted_hypothesis(body, trusted->law);
        if (!index.has_value()) {
            return unaccounted(reference.name);
        }
        const auto& premise = *std::ranges::find_if(
            *body.trusted, [&trusted](const TrustedPremise& candidate) { return candidate.law == trusted->law; });
        return Instantiation{premise.proposition, kernel::ProofTerm::hypothesis(*index)};
    }

    // Evidence established relative to trusted laws is used relative to the
    // same ones: each premise it supposes is discharged by this body's own
    // supposition of that law, so the dependency carries over and is never
    // dropped on the way (TRUST.md TCB-TRUST-003).
    const auto carried = [&](kernel::ProofTerm term, const std::vector<TrustedPremise>& assumptions,
                             const kernel::Proposition& goal) -> std::optional<Instantiation> {
        kernel::Proposition current = relative_to(assumptions, goal);
        for (const TrustedPremise& premise : assumptions) {
            const std::optional<kernel::HypothesisIndex> index = trusted_hypothesis(body, premise.law);
            if (!index.has_value()) {
                return unaccounted(premise.name);
            }
            kernel::Proposition conclusion = *std::get<kernel::Implies>(current.node).conclusion;
            term = kernel::ProofTerm::implication_elimination(std::move(current), std::move(term),
                                                              kernel::ProofTerm::hypothesis(*index));
            current = std::move(conclusion);
        }
        return Instantiation{goal, std::move(term)};
    };

    // A law is evidence only as what was found to establish it. One nothing was
    // found for refused this proof before it was lowered, so one missing here
    // is a fault in that, and is refused (SPEC.md LAW-002).
    if (const auto* law = std::get_if<vir::LawRef>(&reference.node)) {
        if (body.laws == nullptr || !body.laws->contains(law->law)) {
            report(engine, diagnostics::Category::Internal, step.location,
                   "law '" + reference.name + "' is used by proof '" + body.proof.name + "' without evidence");
            return std::nullopt;
        }
        const EstablishedLaw& used = body.laws->at(law->law);
        return carried(used.term, used.assumptions, used.goal);
    }

    const auto source = body.built_index.find(std::get<vir::ProofRef>(reference.node).proof.value);
    const WrittenProof& used = body.built[source->second];
    return carried(used.term, used.assumptions, used.goal);
}

} // namespace detail::generation

namespace {

// What `refl;` offers for the goal (GRAMMAR.md 5.1). Where what the body proves
// owes the definedness of an operation it evaluates, the owed condition stands
// in front of the equality; it is established as the definedness of an
// evidence argument is, and the equality itself is closed by reflexivity alone.
kernel::ProofTerm reflexive_evidence(Body& body, const kernel::Proposition& goal, unsigned depth = 0) {
    std::vector<kernel::Type> binders;
    const kernel::Proposition* inner = under_quantifiers(goal, binders);
    if (depth > 64 || std::holds_alternative<kernel::Eq>(inner->node)) {
        return definitional_evidence(goal);
    }
    const Underneath introduced(body, binders);
    std::vector<const kernel::Proposition*> premises;
    while (const auto* implication = std::get_if<kernel::Implies>(&inner->node)) {
        premises.push_back(&*implication->premise);
        body.assumptions.emplace_back(kUnnamed, *implication->premise);
        inner = &*implication->conclusion;
    }
    const auto closed = [&]() -> kernel::ProofTerm {
        if (std::holds_alternative<kernel::Forall>(inner->node)) {
            return reflexive_evidence(body, *inner, depth + 1);
        }
        const auto* conjunction = std::get_if<kernel::And>(&inner->node);
        if (conjunction == nullptr) {
            return definitional_evidence(*inner);
        }
        auto owed = detail::generation::scoped_evidence(body.context, *conjunction->left, body.binders,
                                                        standing_assumptions(body), body.automation);
        return kernel::ProofTerm::conjunction_introduction(owed.has_value() ? std::move(*owed)
                                                                            : definitional_evidence(*conjunction->left),
                                                           definitional_evidence(*conjunction->right));
    };
    kernel::ProofTerm term = closed();
    for (const kernel::Proposition* premise : std::views::reverse(premises)) {
        term = kernel::ProofTerm::implication_introduction(*premise, std::move(term));
    }
    return quantify(binders, std::move(term));
}

// `let h : P = e;` or `let h : P = { ... }` establishes `P`, then proves the
// goal with `P` standing as a premise named `h` (RFC 0024).
//
// The goal's quantifiers are introduced first, as `assume` introduces them,
// because `P` is stated of the proof's parameters. The evidence for `P` is
// built like any other: `e` must prove exactly `P`, as `exact` requires, or the
// body closes `P` as a goal of its own. What results is the implication
// `P -> goal`, introduced over the rest of the body and eliminated at that
// evidence, so the kernel checks both and nothing is supposed.
std::optional<kernel::ProofTerm> establish(Body& body, const vir::ProofStep& step, const vir::LetStep& let,
                                           const kernel::Proposition& goal, diagnostics::Engine& engine) {
    std::vector<kernel::Type> binders;
    const kernel::Proposition* inner = under_quantifiers(goal, binders);
    const std::size_t depth = body.depth + binders.size();

    const auto parameters = std::min(body.source_parameters, depth);
    auto written = lower_proposition(let.proposition, body.program, body.definitions, parameters);
    if (!written) {
        report(engine, diagnostics::Category::UnsupportedSemantics, step.location,
               "the proposition '" + let.name + "' names cannot be stated: " + written.error().reason);
        return std::nullopt;
    }

    if (depth > parameters)
        *written = kernel::shift(*written, static_cast<std::uint32_t>(depth - parameters));
    std::optional<kernel::ProofTerm> established;
    std::optional<kernel::ProofTerm> rest;
    {
        const Underneath introduced(body, binders);
        if (let.evidence.has_value()) {
            std::optional<Instantiation> evidence = named_evidence(body, step, *let.evidence, engine);
            if (!evidence.has_value()) {
                return std::nullopt;
            }
            std::optional<Instantiation> instantiated =
                instantiate_evidence(body.proof, let.evidence->name, std::move(*evidence), let.arguments, depth,
                                     body.definitions, body.program, engine);
            if (!instantiated.has_value() ||
                !certify_instantiation(body, *instantiated, step.location, let.evidence->name, engine)) {
                return std::nullopt;
            }
            const auto states = [&](const kernel::Proposition& stated) {
                return stated == *written || convertible(body.context, stated, *written);
            };
            if (std::optional<Instantiation> member =
                    at_members(body, candidates_of(body, let.arguments), *instantiated, states)) {
                instantiated = std::move(member);
            }
            // SPEC: PROOF-012, PROOF-016. Stop at the stated proposition,
            // even if it is itself an implication. Every preceding premise
            // must have evidence in the scope before this binding.
            if (!states(instantiated->proposition) &&
                std::holds_alternative<kernel::Implies>(instantiated->proposition.node)) {
                const auto* target = std::holds_alternative<kernel::Eq>(written->node) ? nullptr : &*written;
                if (!detail::generation::discharge_named_premises(
                        body.context, instantiated->proposition, instantiated->term, body.binders,
                        standing_assumptions(body), body.automation, target)) {
                    report(engine, diagnostics::Category::ProofFailure, step.location,
                           "'" + let.evidence->name + "' does not prove what '" + let.name + "' states",
                           "every application premise must be proven here");
                    return std::nullopt;
                }
            }
            if (instantiated->proposition == *written) {
                established = std::move(instantiated->term);
            } else if (convertible(body.context, instantiated->proposition, *written)) {
                established = converted(instantiated->proposition, *written, std::move(instantiated->term));
            } else {
                report(engine, diagnostics::Category::ProofFailure, step.location,
                       "'" + let.evidence->name + "' does not prove what '" + let.name + "' states",
                       "it establishes " + kernel::describe(instantiated->proposition) + ", and '" + let.name +
                           "' states " + kernel::describe(*written));
                return std::nullopt;
            }
        } else {
            // The body is a proof of `P` of its own. It sees every premise
            // standing here; what it assumes goes out of scope with it.
            Body nested = body;
            nested.steps = &let.body;
            nested.cursor = 0;
            nested.body_location = step.location;
            nested.partial = owes_definedness(body.program, body.definitions, let.proposition, parameters);
            if (body.watched.trace != nullptr) {
                nested.watched.branch = "to establish '" + let.name + "'";
            }
            established = prove(nested, *written, engine);
            if (!established.has_value()) {
                return std::nullopt;
            }
            if (nested.cursor != let.body.size()) {
                report(engine, diagnostics::Category::ProofFailure, (*nested.steps)[nested.cursor].location,
                       "'" + let.name + "' is already established before this statement",
                       "a 'let' body ends with the statement that closes its proposition");
                return std::nullopt;
            }
        }

        const std::uint32_t position = body.assumed++;
        call_premise(body.watched, position, let.name);
        body.assumptions.emplace_back(position, *written);
        rest = prove(body, *inner, engine);
    }
    if (!rest.has_value()) {
        return std::nullopt;
    }

    kernel::Proposition used = kernel::Proposition::implication(*written, *inner);
    kernel::ProofTerm introduced = kernel::ProofTerm::implication_introduction(*written, std::move(*rest));
    return quantify(binders, kernel::ProofTerm::implication_elimination(std::move(used), std::move(introduced),
                                                                        std::move(*established)));
}

} // namespace

namespace {

// SPEC: PROOF-011, DEP-007. When the equality needs no argument or
// membership from the quantified goal, keep the entire proposition,
// including its guards, available to the following proof statement.
std::optional<kernel::ProofTerm> rewrite_in_scope(Body& body, const vir::ProofStep& step,
                                                  const vir::RewriteStep& rewritten, const kernel::Proposition& goal,
                                                  diagnostics::Engine& engine) {
    if (body.depth >= body.source_parameters && std::holds_alternative<kernel::Forall>(goal.node)) {
        if (auto equality = outer_equality(body, step, rewritten))
            return transport(body, step, rewritten, goal, engine, std::move(equality));
    }
    return with_ranges(body, goal, [&](const kernel::Proposition& stated) {
        return transport(body, step, rewritten, stated, engine);
    });
}

// Evidence for `goal` from the body's next statement, and from those that close
// what it leaves.
std::optional<kernel::ProofTerm> prove_next(Body& body, const kernel::Proposition& goal, diagnostics::Engine& engine) {
    const vir::Proof& proof = body.proof;

    if (body.cursor >= body.steps->size()) {
        report(engine, diagnostics::Category::ProofFailure, body.body_location,
               "proof '" + proof.name + "' leaves a goal open",
               "nothing in its body establishes " + kernel::describe(goal));
        return std::nullopt;
    }

    const vir::ProofStep& step = (*body.steps)[body.cursor++];

    if (const auto* product = std::get_if<vir::ProductStep>(&step.node)) {
        const auto descriptor = decomposition::decompose({product->subject, step.location});
        if (!std::holds_alternative<decomposition::ProductDecomposition>(descriptor)) {
            report(engine, diagnostics::Category::ProofFailure, step.location, "malformed product decomposition");
            return std::nullopt;
        }
        Body nested = body;
        nested.steps = &product->steps;
        nested.cursor = 0;
        nested.body_location = step.location;
        auto result = prove(nested, goal, engine);
        if (result && nested.cursor != product->steps.size()) {
            report(engine, diagnostics::Category::ProofFailure, step.location, "unused product proof statements");
            return std::nullopt;
        }
        return result;
    }

    if (const auto* cases = std::get_if<vir::CasesStep>(&step.node)) {
        return with_ranges(body, goal, [&](const kernel::Proposition& stated) {
            return prove_cases(body, step, *cases, stated, engine);
        });
    }

    if (const auto* induction = std::get_if<vir::InductionStep>(&step.node))
        return prove_induction(body, step, *induction, goal, engine);

    if (std::holds_alternative<vir::ReflexivityStep>(step.node)) {
        return body.partial ? reflexive_evidence(body, goal) : definitional_evidence(goal);
    }

    if (const auto* assumed = std::get_if<vir::AssumeStep>(&step.node)) {
        const std::uint32_t position = body.assumed++;
        call_premise(body.watched, position, assumed->name);
        return suppose(body, step, *assumed, goal, position, engine);
    }

    if (const auto* let = std::get_if<vir::LetStep>(&step.node)) {
        return with_ranges(
            body, goal, [&](const kernel::Proposition& stated) { return establish(body, step, *let, stated, engine); });
    }

    if (const auto* rewritten = std::get_if<vir::RewriteStep>(&step.node)) {
        // A first statement can mention source parameters even when the
        // written conclusion begins with quantifiers of its own.
        std::vector<kernel::Type> parameters;
        const auto* written = &goal;
        while (body.depth + parameters.size() < body.source_parameters) {
            const auto* parameter = std::get_if<kernel::Forall>(&written->node);
            if (!parameter)
                break;
            parameters.push_back(parameter->binder);
            written = &*parameter->body;
        }
        if (parameters.empty() || !std::holds_alternative<kernel::Forall>(written->node))
            return rewrite_in_scope(body, step, *rewritten, goal, engine);
        const Underneath introduced(body, parameters);
        auto term = rewrite_in_scope(body, step, *rewritten, *written, engine);
        if (!term)
            return std::nullopt;
        return quantify(parameters, std::move(*term));
    }

    if (const auto* contradiction = std::get_if<vir::ContradictionStep>(&step.node)) {
        return with_ranges(body, goal, [&](const kernel::Proposition& stated) {
            return prove_contradiction(body, step, *contradiction, stated, engine);
        });
    }

    const auto* exact = std::get_if<vir::ExactStep>(&step.node);
    const vir::Reference& reference = exact != nullptr ? exact->evidence : std::get<vir::ApplyStep>(step.node).evidence;
    const std::vector<vir::Expr>& arguments =
        exact != nullptr ? exact->arguments : std::get<vir::ApplyStep>(step.node).arguments;

    std::vector<kernel::Type> binders;
    const kernel::Proposition* inner = under_quantifiers(goal, binders);
    const std::size_t depth = body.depth + binders.size();

    std::optional<Instantiation> evidence = named_evidence(body, step, reference, engine);
    if (!evidence.has_value()) {
        return std::nullopt;
    }
    Instantiation inner_evidence = *evidence;
    if (!binders.empty()) {
        inner_evidence.proposition =
            kernel::shift(inner_evidence.proposition, static_cast<std::uint32_t>(binders.size()));
    }

    std::optional<Instantiation> instantiated = instantiate_evidence(
        proof, reference.name, std::move(inner_evidence), arguments, depth, body.definitions, body.program, engine);
    if (!instantiated.has_value()) {
        return std::nullopt;
    }

    // Two readings of the statement, in a fixed order: the goal as it stands,
    // then the goal with its own quantifiers introduced. An argument may be a
    // closed term, or it may mention a variable, in which case the statement it
    // leaves means something only underneath the binders it was stated in and
    // the second reading is the only one available. Which reading the goal asks
    // for is settled by comparing propositions, never by searching.
    std::string reason;
    std::optional<std::size_t> discharge;
    std::optional<kernel::Proposition> outer_statement;
    if (binders.empty()) {
        discharge = premises_before_the_goal(body.context, instantiated->proposition, goal, exact != nullptr, reason);
    } else if (!instantiated->open) {
        // Closed source arguments can be used without opening the goal's
        // quantifiers. Rebuild that reading from the original evidence at its
        // original depth; never reuse an already shifted open hypothesis.
        auto outer = instantiate_evidence(proof, reference.name, std::move(*evidence), arguments, body.depth,
                                          body.definitions, body.program, engine);
        if (!outer)
            return std::nullopt;
        discharge = premises_before_the_goal(body.context, outer->proposition, goal, exact != nullptr, reason);
        if (discharge)
            instantiated = std::move(outer);
        else
            outer_statement = std::move(outer->proposition);
    }
    if (discharge.has_value()) {
        binders.clear();
    } else if (!binders.empty()) {
        std::string deeper;
        discharge = premises_before_the_goal(body.context, instantiated->proposition, *inner, exact != nullptr, deeper);
        if (!discharge && reason.empty())
            reason = std::move(deeper);
    }
    // The reading in which the goal's parameters are introduced and the
    // quantifiers it writes for itself are not: an argument may name the first
    // alone, and evidence quantified alike answers the goal as it is written.
    const std::size_t named = body.source_parameters > body.depth ? body.source_parameters - body.depth : 0;
    if (!discharge.has_value() && named < binders.size() && instantiated->open) {
        const kernel::Proposition* written = &goal;
        for (std::size_t introduced = 0; introduced < named; ++introduced) {
            written = &*std::get<kernel::Forall>(written->node).body;
        }
        evidence->proposition = kernel::shift(evidence->proposition, static_cast<std::uint32_t>(named));
        auto quantified = instantiate_evidence(proof, reference.name, std::move(*evidence), arguments,
                                               body.depth + named, body.definitions, body.program, engine);
        if (!quantified.has_value()) {
            return std::nullopt;
        }
        std::string unused;
        discharge = premises_before_the_goal(body.context, quantified->proposition, *written, exact != nullptr, unused);
        if (discharge.has_value()) {
            instantiated = std::move(quantified);
            binders.resize(named);
            inner = written;
        }
    }

    // Quantified evidence of the goal's own shape may state it only at arguments
    // left out, which the goal decides.
    if (discharge.has_value() && exact == nullptr &&
        std::holds_alternative<kernel::Forall>(instantiated->proposition.node) &&
        !convertible(body.context, instantiated->proposition, goal)) {
        if (auto inferred = use_in_range(body, step, reference, arguments, false, goal, reason, engine)) {
            return std::move(*inferred);
        }
    }

    if (!discharge.has_value()) {
        if (auto ranged = use_in_range(body, step, reference, arguments, exact != nullptr, goal, reason, engine)) {
            return std::move(*ranged);
        }
        if (exact != nullptr) {
            if (auto scoped = detail::generation::exact_in_scope(body, step, reference, arguments, goal, engine))
                return std::move(*scoped);
        }
        // Compare both formulas at one depth. A shift across the target's
        // own binders can otherwise make two different indices look equal.
        const auto& stated = outer_statement ? *outer_statement : instantiated->proposition;
        const auto& target = outer_statement ? goal : *inner;
        std::string note = "it establishes " + kernel::describe(stated);
        // A binder a proposition writes for itself has no name a statement can
        // use, so evidence left quantified over one cannot be instantiated here.
        if (std::holds_alternative<kernel::Forall>(stated.node) &&
            !std::holds_alternative<kernel::Forall>(target.node)) {
            note += ", which stays quantified over a variable no statement here can name";
        }
        note += ", and the goal is " + kernel::describe(target);
        report(engine, diagnostics::Category::ProofFailure, step.location,
               exact != nullptr ? "'" + reference.name + "' does not prove what proof '" + proof.name + "' claims"
                                : "the conclusion of '" + reference.name + "' cannot be applied to what proof '" +
                                      proof.name + "' claims: " + reason,
               std::move(note));
        return std::nullopt;
    }

    // Argument definedness is discharged in the reading selected above, before
    // any implication is consumed or any remaining goal is closed. A premise
    // left by the reading that introduced the goal's quantifiers is stated
    // underneath them.
    std::optional<kernel::ProofTerm> term;
    {
        const kernel::Proposition& target = binders.empty() ? goal : *inner;
        const Underneath introduced(body, binders);
        term = consume(body, step, reference.name, arguments, std::move(*instantiated), *discharge, target, {}, engine);
    }
    if (!term.has_value()) {
        return std::nullopt;
    }
    return quantify(binders, std::move(*term));
}

} // namespace

std::optional<kernel::ProofTerm> detail::generation::prove(Body& body, const kernel::Proposition& goal,
                                                           diagnostics::Engine& engine) {
    return watching(body, goal, [&] { return prove_next(body, goal, engine); });
}

} // namespace cppl::obligations
