// Recording what a written proof has left to prove before each statement
// (proof_states.hpp). Everything here reads the proof body and writes the
// trace; the evidence being built is never touched.

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/proof_states.hpp"
#include "cppl/obligations/readable.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "generate_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <ranges>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail::generation {

namespace {

// `lemma(x, y)`, or `lemma` where nothing is instantiated.
std::string named_at(const std::string& name, const std::vector<vir::Expr>& arguments) {
    if (arguments.empty()) {
        return name;
    }
    std::string text = name + "(";
    for (std::size_t index = 0; index < arguments.size(); ++index) {
        text += (index != 0 ? ", " : "") + vir::describe(arguments[index]);
    }
    return text + ")";
}

// The statement, without the proposition an `assume` or a `let` writes, which
// the state after it lists, and without the arms and bodies it holds.
std::string written(const vir::ProofStep& step) {
    return std::visit(
        [](const auto& node) -> std::string {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, vir::ReflexivityStep>) {
                return "refl";
            } else if constexpr (std::is_same_v<Node, vir::ExactStep>) {
                return "exact " + named_at(node.evidence.name, node.arguments);
            } else if constexpr (std::is_same_v<Node, vir::ApplyStep>) {
                return "apply " + named_at(node.evidence.name, node.arguments);
            } else if constexpr (std::is_same_v<Node, vir::AssumeStep>) {
                return "assume " + node.name;
            } else if constexpr (std::is_same_v<Node, vir::RewriteStep>) {
                return "rewrite " + named_at(node.evidence.name, node.arguments);
            } else if constexpr (std::is_same_v<Node, vir::ContradictionStep>) {
                return "contradiction " + named_at(node.evidence.name, node.arguments);
            } else if constexpr (std::is_same_v<Node, vir::CasesStep>) {
                return "cases " + vir::describe(node.subject);
            } else if constexpr (std::is_same_v<Node, vir::ProductStep>) {
                return "decompose " + vir::describe(node.subject);
            } else if constexpr (std::is_same_v<Node, vir::InductionStep>) {
                return "induction " + node.subject;
            } else {
                static_assert(std::is_same_v<Node, vir::LetStep>, "every proof statement is described by name");
                return "let " + node.name +
                       (node.evidence.has_value() ? " = " + named_at(node.evidence->name, node.arguments)
                                                  : std::string{});
            }
        },
        step.node);
}

} // namespace

std::optional<std::size_t> enter_state(Body& body, const kernel::Proposition& goal) {
    Watched& watched = body.watched;
    ProofTrace& trace = *watched.trace;
    std::string branch = std::exchange(watched.branch, {});
    if (trace.states.size() >= kMaxProofStates) {
        trace.truncated = true;
        watched.within.reset();
        return std::nullopt;
    }

    ProofState state;
    state.parent = watched.within;
    state.branch = std::move(branch);
    if (body.cursor < body.steps->size()) {
        const vir::ProofStep& step = (*body.steps)[body.cursor];
        state.statement = written(step);
        state.location = step.location;
    } else {
        state.location = body.body_location;
    }

    std::vector<std::string> scope;
    scope.reserve(body.binders.size());
    for (std::size_t position = 0; position < body.binders.size(); ++position) {
        scope.push_back(binder_name(watched.names, position));
    }
    for (const auto& [index, premise] : body.assumptions) {
        const auto named = watched.premises.find(index);
        state.premises.push_back(ProofPremise{named != watched.premises.end() ? named->second : std::string{},
                                              readable_under(body.context, premise, scope, body.program.observations)});
    }

    // The goal closed over the values in scope, so that what it supposes and
    // claims beneath its own quantifiers is taken apart as an obligation's is.
    kernel::Proposition closed = goal;
    for (const kernel::Type& binder : std::views::reverse(body.binders)) {
        closed = kernel::Proposition::for_all(binder, std::move(closed));
    }
    const kernel::Proposition* walk = &closed;
    while (true) {
        if (const auto* quantified = std::get_if<kernel::Forall>(&walk->node)) {
            state.variables.push_back(ProofVariable{binder_name(watched.names, state.variables.size()),
                                                    kernel::describe(quantified->binder)});
            walk = &*quantified->body;
        } else if (const auto* implication = std::get_if<kernel::Implies>(&walk->node)) {
            walk = &*implication->conclusion;
        } else {
            break;
        }
    }
    ReadableGoal stated = readable(body.context, closed, watched.names, body.program.observations);
    state.assumptions = std::move(stated.assumptions);
    state.goal = std::move(stated.claim);

    trace.states.push_back(std::move(state));
    watched.within = trace.states.size() - 1;
    return watched.within;
}

void leave_state(Body& body, std::optional<std::size_t> entered, std::optional<std::size_t> within, bool offered) {
    body.watched.within = within;
    if (!entered.has_value()) {
        return;
    }
    std::vector<ProofState>& states = body.watched.trace->states;
    ProofState& state = states[*entered];
    if (offered) {
        state.outcome = GoalOutcome::Offered;
        return;
    }
    // A statement that left a goal without evidence was not itself refused.
    const bool left_open = std::any_of(states.begin() + static_cast<std::ptrdiff_t>(*entered) + 1, states.end(),
                                       [entered](const ProofState& later) {
                                           return later.parent == entered && later.outcome != GoalOutcome::Offered;
                                       });
    state.outcome = state.statement.empty() || left_open ? GoalOutcome::Open : GoalOutcome::Refused;
}

void subject_becomes(Body& body, std::size_t level, const std::optional<std::string>& predecessor) {
    std::vector<std::string>& names = body.watched.names;
    if (body.watched.trace == nullptr || level >= names.size()) {
        return;
    }
    if (predecessor.has_value()) {
        names[level] = *predecessor;
    } else {
        names.erase(names.begin() + static_cast<std::ptrdiff_t>(level));
    }
}

} // namespace cppl::obligations::detail::generation
