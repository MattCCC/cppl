// Proving a written proof body: its statements, the premises it supposes,
// and the evidence it names and transports.

#include "contradiction.hpp"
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
#include "cppl/source/math_domain.hpp"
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
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations {

using detail::generation::at_members;
using detail::generation::Body;
using detail::generation::Candidate;
using detail::generation::candidates_of;
using detail::generation::certify_instantiation;
using detail::generation::converted;
using detail::generation::convertible;
using detail::generation::established_here;
using detail::generation::inferred_arguments;
using detail::generation::instantiate_evidence;
using detail::generation::Instantiation;
using detail::generation::kRange;
using detail::generation::kUnnamed;
using detail::generation::lower_proposition;
using detail::generation::lower_truth;
using detail::generation::named_evidence;
using detail::generation::open_ranges;
using detail::generation::Opened;
using detail::generation::owes_definedness;
using detail::generation::premises_before_the_goal;
using detail::generation::prove;
using detail::generation::quantify;
using detail::generation::report;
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

    auto written = lower_proposition(assumed.proposition, body.program, body.definitions, depth);
    if (!written) {
        report(engine, diagnostics::Category::UnsupportedSemantics, step.location,
               "the assumed proposition cannot be stated: " + written.error().reason);
        return std::nullopt;
    }
    std::optional<kernel::Proposition> truth;
    if (body.partial) {
        if (auto stated = lower_truth(assumed.proposition, body.program, body.definitions, depth))
            truth = std::move(*stated);
    }
    const auto states = [&](const kernel::Proposition& premise) {
        return premise == *written || premise == truth;
    };
    // Case premises already stand in the context. Naming one does not create
    // another assumption or consume an implication from the enclosing goal.
    const auto standing = [&](std::uint32_t unnamed) -> std::optional<std::size_t> {
        for (std::size_t index = body.assumptions.size(); index > 0; --index) {
            const auto& premise = body.assumptions[index - 1];
            if (premise.first == unnamed &&
                states(kernel::shift(premise.second, static_cast<std::uint32_t>(binders.size()))))
                return index - 1;
        }
        return std::nullopt;
    };
    const auto named = [&](std::size_t index) {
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
        body.assumptions.emplace_back(stated ? position : kRange, *implication->premise);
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
                                         const std::vector<kernel::Term>& inferred, diagnostics::Engine& engine) {
    if (!certify_instantiation(body, state, step.location, name, engine)) {
        return std::nullopt;
    }
    std::vector<Candidate> candidates = premises > 0 ? candidates_of(body, arguments) : std::vector<Candidate>{};
    for (const kernel::Term& term : inferred) {
        if (const auto type = kernel::type_of(body.context, body.binders, term)) {
            candidates.push_back(Candidate{*type, term});
        }
    }
    std::size_t eliminated = 0;
    const auto instantiated = [&] {
        while (eliminated < inferred.size()) {
            const auto* quantified = std::get_if<kernel::Forall>(&state.proposition.node);
            if (quantified == nullptr) {
                return;
            }
            const kernel::Term& argument = inferred[eliminated++];
            kernel::Proposition stated = kernel::instantiate(*quantified->body, argument);
            state.term =
                kernel::ProofTerm::forall_elimination(std::move(state.proposition), std::move(state.term), argument);
            state.proposition = std::move(stated);
        }
    };
    instantiated();
    const std::size_t count = premises;
    for (; premises > 0; --premises) {
        if (const auto* owed = std::get_if<kernel::And>(&state.proposition.node)) {
            kernel::Proposition stated = *owed->right;
            state.term =
                kernel::ProofTerm::conjunction_elimination(std::move(state.proposition), std::move(state.term), true);
            state.proposition = std::move(stated);
            instantiated();
            continue;
        }
        const auto& implication = std::get<kernel::Implies>(state.proposition.node);
        const kernel::Proposition premise = *implication.premise;
        kernel::Proposition conclusion = *implication.conclusion;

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
                body.watched.branch = "premise " + std::to_string(count - premises + 1) + " of '" + name + "'";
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
        std::vector<kernel::Term> inferred;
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
            premises = read->premises;
            inferred = std::move(read->terms);
            return *state;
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
        if (!reached.has_value()) {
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

// `rewrite e;` transforms the goal with an equality and leaves what it
// transformed it into to prove.
//
// Gather only terms stated at the actual depth of the rewrite. Under a
// nested quantifier, a subterm's free-variable indices would be different.
// A goal's leading quantifiers have already been opened by transport.
// Limit the walk before accumulating copies of large terms.
void rewrite_arguments(const kernel::Term& term, std::vector<kernel::Term>& terms, std::size_t& remaining,
                       unsigned depth) {
    if (depth > 64 || remaining == 0)
        return;
    --remaining;
    if (terms.size() < 128 && !std::ranges::contains(terms, term))
        terms.push_back(term);
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.arguments; }) {
                for (const auto& argument : node.arguments)
                    rewrite_arguments(argument, terms, remaining, depth + 1);
            }
        },
        term.node);
}
void rewrite_arguments(const kernel::Proposition& proposition, std::vector<kernel::Term>& terms, std::size_t& remaining,
                       unsigned depth = 0) {
    if (depth > 64 || remaining == 0)
        return;
    --remaining;
    std::visit(
        [&](const auto& node) {
            if constexpr (requires {
                              node.lhs;
                              node.rhs;
                          }) {
                rewrite_arguments(node.lhs, terms, remaining, depth + 1);
                rewrite_arguments(node.rhs, terms, remaining, depth + 1);
            } else if constexpr (requires {
                                     node.premise;
                                     node.conclusion;
                                 }) {
                rewrite_arguments(*node.premise, terms, remaining, depth + 1);
                rewrite_arguments(*node.conclusion, terms, remaining, depth + 1);
            } else if constexpr (requires {
                                     node.left;
                                     node.right;
                                 }) {
                rewrite_arguments(*node.left, terms, remaining, depth + 1);
                rewrite_arguments(*node.right, terms, remaining, depth + 1);
            }
        },
        proposition.node);
}

// Whether `term` reads a mathematical collection: its length, whether it holds
// a key, or what it holds at one.
bool observes_collection(const kernel::Term& term) {
    const auto identity = [](const kernel::Type& domain) -> std::string_view {
        const auto* value = std::get_if<kernel::ValueType>(&domain.node);
        return value != nullptr ? std::string_view{value->identity} : std::string_view{};
    };
    if (const auto* element = std::get_if<kernel::Element>(&term.node))
        return identity(element->domain) == source::kMathLookup;
    const auto* projected = std::get_if<kernel::Projection>(&term.node);
    return projected != nullptr && source::is_math_collection(identity(projected->domain));
}

// What a rewrite looks for in evidence that is not itself an equality: the
// first equality it offers whose left side the goal states, other than those
// already used. Where `collections` is set, only one that reads a collection.
struct Sought {
    const std::vector<kernel::Term>& candidates;
    const std::vector<detail::Standing>& standing;
    const std::vector<kernel::Term>& rewritten;
    bool collections = false;
};

bool offers(const kernel::Proposition& named, const kernel::Proposition& goal, const Sought& sought,
            unsigned depth = 0) {
    if (const auto* equality = std::get_if<kernel::Eq>(&named.node))
        return (!sought.collections || observes_collection(equality->lhs)) &&
               !std::ranges::contains(sought.rewritten, equality->lhs) && rewrite_context(goal, equality->lhs);
    if (const auto* conjunction = std::get_if<kernel::And>(&named.node))
        return depth < 32 && (offers(*conjunction->left, goal, sought, depth + 1) ||
                              offers(*conjunction->right, goal, sought, depth + 1));
    if (const auto* implication = std::get_if<kernel::Implies>(&named.node))
        return depth < 32 && offers(*implication->conclusion, goal, sought, depth + 1);
    // What a quantified equality offers is decided at each of its instances.
    return std::holds_alternative<kernel::Forall>(named.node);
}

std::optional<Instantiation> observation_equality(const Body& body, const kernel::Proposition& named,
                                                  const kernel::ProofTerm& evidence, const kernel::Proposition& goal,
                                                  const Sought& sought, std::size_t& remaining, unsigned depth = 0) {
    if (remaining == 0 || depth > 32 || !offers(named, goal, sought))
        return std::nullopt;
    --remaining;
    if (std::holds_alternative<kernel::Eq>(named.node))
        return Instantiation{named, evidence};
    if (const auto* conjunction = std::get_if<kernel::And>(&named.node)) {
        for (const bool right : {false, true}) {
            const auto& side = right ? *conjunction->right : *conjunction->left;
            const auto used = kernel::ProofTerm::conjunction_elimination(named, evidence, right);
            if (auto result = observation_equality(body, side, used, goal, sought, remaining, depth + 1))
                return result;
        }
    } else if (const auto* universal = std::get_if<kernel::Forall>(&named.node)) {
        for (const auto& candidate : sought.candidates) {
            if (remaining == 0)
                break;
            --remaining;
            const auto type = kernel::type_of(body.context, body.binders, candidate);
            if (!type || *type != universal->binder)
                continue;
            const auto stated = kernel::instantiate(*universal->body, candidate);
            const auto used = kernel::ProofTerm::forall_elimination(named, evidence, candidate);
            if (auto result = observation_equality(body, stated, used, goal, sought, remaining, depth + 1))
                return result;
        }
    } else if (const auto* implication = std::get_if<kernel::Implies>(&named.node)) {
        auto premise = detail::generation::scoped_evidence(body.context, *implication->premise, body.binders,
                                                           sought.standing, body.automation);
        if (premise) {
            auto used = kernel::ProofTerm::implication_elimination(named, evidence, std::move(*premise));
            return observation_equality(body, *implication->conclusion, used, goal, sought, remaining, depth + 1);
        }
    }
    return std::nullopt;
}

// One equality a rewrite transports the goal through.
struct Transported {
    kernel::Eq equality;
    kernel::Proposition motive;
    kernel::ProofTerm evidence;
};

// An equality of collections is the equality of everything read of them
// (SPEC.md CXXTYPE-016), so rewriting with one rewrites every reading of the
// left side the goal makes, each by an equality elimination of its own.
constexpr std::size_t kMaxObservationRewrites = 64;

// The quantifiers the goal leads with are introduced first, because evidence
// stated of the proof's parameters only reaches the goal underneath them. The
// equality is not asserted here: it is evidence like any other, and the kernel
// checks it along with the context this builds.
std::optional<kernel::ProofTerm> transport(Body& body, const vir::ProofStep& step, const vir::RewriteStep& named,
                                           const kernel::Proposition& goal, diagnostics::Engine& engine) {
    std::vector<kernel::Type> binders;
    const kernel::Proposition* inner = under_quantifiers(goal, binders);
    // Both the named evidence and its application premises are resolved under
    // the new binders, not merely its arguments. This also shifts a standing
    // equality or implication before it is used beneath a nested quantifier.
    const Underneath introduced(body, binders);
    const std::size_t depth = body.depth;

    std::optional<Instantiation> evidence = named_evidence(body, step, named.evidence, engine);
    if (!evidence.has_value()) {
        return std::nullopt;
    }

    std::optional<Instantiation> instantiated =
        instantiate_evidence(body.proof, named.evidence.name, std::move(*evidence), named.arguments, depth,
                             body.definitions, body.program, engine);
    if (!instantiated.has_value() ||
        !certify_instantiation(body, *instantiated, step.location, named.evidence.name, engine)) {
        return std::nullopt;
    }

    const auto standing = standing_assumptions(body);
    kernel::Proposition remaining = *inner;
    std::vector<Transported> transported;
    const auto through = [&](const Instantiation& stated) {
        const auto& equality = std::get<kernel::Eq>(stated.proposition.node);
        std::optional<kernel::Proposition> motive = rewrite_context(remaining, equality.lhs);
        if (!motive.has_value())
            return false;
        remaining = kernel::instantiate(*motive, equality.rhs);
        transported.push_back(Transported{equality, std::move(*motive), stated.term});
        return true;
    };
    if (!std::holds_alternative<kernel::Eq>(instantiated->proposition.node)) {
        std::vector<kernel::Term> candidates;
        std::size_t walk_budget = 4096;
        rewrite_arguments(*inner, candidates, walk_budget);
        for (std::size_t index = 0; index < body.binders.size() && candidates.size() < 128; ++index) {
            auto variable = kernel::Term::variable(kernel::VarIndex{static_cast<std::uint32_t>(index)});
            if (!std::ranges::contains(candidates, variable))
                candidates.push_back(std::move(variable));
        }
        std::vector<kernel::Term> rewritten;
        const auto next = [&](bool collections) {
            std::size_t search_budget = 512;
            const auto observed =
                observation_equality(body, instantiated->proposition, instantiated->term, remaining,
                                     Sought{candidates, standing, rewritten, collections}, search_budget);
            if (!observed || !through(*observed))
                return false;
            rewritten.push_back(transported.back().equality.lhs);
            return true;
        };
        bool found = true;
        while (found && transported.size() < kMaxObservationRewrites)
            found = next(true);
        if (transported.empty())
            next(false);
        if (transported.empty()) {
            report(engine, diagnostics::Category::ProofFailure, step.location,
                   "'" + named.evidence.name +
                       "' does not establish an equality, so there is nothing for it to rewrite",
                   "every application premise must be proven here, and an observation equality must match the goal: " +
                       kernel::describe(instantiated->proposition));
            return std::nullopt;
        }
    } else if (!through(*instantiated)) {
        report(engine, diagnostics::Category::ProofFailure, step.location,
               "'" + named.evidence.name + "' rewrites " +
                   kernel::describe(std::get<kernel::Eq>(instantiated->proposition.node).lhs) +
                   ", which does not occur in the goal",
               "the goal here is " + kernel::describe(*inner));
        return std::nullopt;
    }

    std::optional<kernel::ProofTerm> rest = prove(body, remaining, engine);
    if (!rest.has_value()) {
        return std::nullopt;
    }
    for (Transported& by : std::views::reverse(transported)) {
        rest = kernel::ProofTerm::equality_elimination(by.equality.type, by.equality.lhs, by.equality.rhs,
                                                       std::move(by.motive), std::move(by.evidence), std::move(*rest));
    }
    return quantify(binders, std::move(*rest));
}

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

    auto written = lower_proposition(let.proposition, body.program, body.definitions, depth);
    if (!written) {
        report(engine, diagnostics::Category::UnsupportedSemantics, step.location,
               "the proposition '" + let.name + "' names cannot be stated: " + written.error().reason);
        return std::nullopt;
    }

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
            // A let of a concrete equality may consume an implication only
            // when its premises hold here. An explicitly written implication
            // remains an implication, and is never silently strengthened.
            if (std::holds_alternative<kernel::Eq>(written->node) && instantiated->proposition != *written) {
                if (!detail::generation::discharge_named_premises(body.context, instantiated->proposition,
                                                                  instantiated->term, body.binders,
                                                                  standing_assumptions(body), body.automation)) {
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
            nested.partial = owes_definedness(body.program, body.definitions, let.proposition, depth);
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
        return with_ranges(body, goal, [&](const kernel::Proposition& stated) {
            return transport(body, step, *rewritten, stated, engine);
        });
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
    const std::size_t named = proof.parameters.size() > body.depth ? proof.parameters.size() - body.depth : 0;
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
        std::string note = "it establishes " + kernel::describe(instantiated->proposition);
        // A binder a proposition writes for itself has no name a statement can
        // use, so evidence left quantified over one cannot be instantiated here.
        if (std::holds_alternative<kernel::Forall>(instantiated->proposition.node) &&
            !std::holds_alternative<kernel::Forall>(inner->node)) {
            note += ", which stays quantified over a variable no statement here can name";
        }
        note += ", and the goal is " + kernel::describe(goal);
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
