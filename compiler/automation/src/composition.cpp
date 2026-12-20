#include "composition.hpp"

#include "cppl/automation/evidence.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#ifdef CPPL_CAPTURE_REPLAY
#include "cppl/obligations/replay_capture.hpp"
#include "cppl/obligations/replay_observation.hpp"
#include "cppl/source/location.hpp"

#include <string_view>
#endif

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <map>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {
namespace {

#ifdef CPPL_CAPTURE_REPLAY
void observe_composition(obligations::ReplayCapture* capture, const obligations::Program& program,
                         std::string_view origin, const kernel::Proposition& goal, const kernel::ProofTerm& proof,
                         const source::SourceLocation& location, bool accepted) {
    if (capture != nullptr) {
        capture->composed(origin, goal, proof, location, accepted);
    } else {
        obligations::observe_auxiliary_check(origin, program.context, goal, proof, location, accepted);
    }
}
#endif

struct Step {
    kernel::Proposition goal;
    kernel::ProofTerm proof;
};

std::vector<kernel::Term> parameters_of(const obligations::ContractVerification& function) {
    std::vector<kernel::Term> parameters;
    parameters.reserve(function.parameters.size());
    for (std::size_t index = 0; index < function.parameters.size(); ++index) {
        parameters.push_back(kernel::Term::variable(kernel::parameter_reference(function.parameters.size(), index)));
    }
    return parameters;
}

std::expected<Step, std::string> instantiate(Step step, const std::vector<kernel::Term>& arguments) {
    for (const auto& argument : arguments) {
        const auto* quantified = std::get_if<kernel::Forall>(&step.goal.node);
        if (quantified == nullptr) {
            return std::unexpected("contract evidence has too few parameter binders");
        }
        auto goal = kernel::instantiate(*quantified->body, argument);
        step.proof = kernel::ProofTerm::forall_elimination(std::move(step.goal), std::move(step.proof), argument);
        step.goal = std::move(goal);
    }
    return step;
}

std::expected<Step, std::string> discharge(Step step, const Step& premise) {
    const auto* implication = std::get_if<kernel::Implies>(&step.goal.node);
    if (implication == nullptr || !(*implication->premise == premise.goal)) {
        return std::unexpected("contract evidence does not establish the required premise");
    }
    auto goal = *implication->conclusion;
    step.proof = kernel::ProofTerm::implication_elimination(std::move(step.goal), std::move(step.proof), premise.proof);
    step.goal = std::move(goal);
    return step;
}

// Discharges the caller's own preconditions, which are in scope as hypotheses
// introduced before the `conditions` path conditions that follow them.
std::expected<Step, std::string> discharge_preconditions(std::expected<Step, std::string> step,
                                                         const obligations::ContractVerification& caller,
                                                         std::size_t conditions) {
    const std::size_t count = caller.preconditions.size();
    for (std::size_t index = 0; step && index < count; ++index) {
        step = discharge(std::move(*step), Step{caller.preconditions[index],
                                                kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{
                                                    static_cast<std::uint32_t>(conditions + count - 1 - index)})});
    }
    return step;
}

std::expected<Step, std::string> under_caller(Step step, const obligations::ContractVerification& caller,
                                              const obligations::ReturnPath* path = nullptr, std::size_t needed = 0,
                                              std::size_t available = 0) {
    auto opened = discharge_preconditions(instantiate(std::move(step), parameters_of(caller)), caller, available);
    for (std::size_t index = 0; opened && index < needed; ++index) {
        opened = discharge(std::move(*opened), Step{path->conditions[index].actual,
                                                    kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{
                                                        static_cast<std::uint32_t>(available - 1 - index)})});
    }
    return opened;
}

kernel::ProofTerm close(const obligations::ContractVerification& function, kernel::ProofTerm proof,
                        const obligations::ReturnPath* path = nullptr, std::size_t conditions = 0) {
    for (std::size_t index = conditions; index > 0; --index) {
        proof = kernel::ProofTerm::implication_introduction(path->conditions[index - 1].actual, std::move(proof));
    }
    for (const auto& precondition : std::views::reverse(function.preconditions)) {
        proof = kernel::ProofTerm::implication_introduction(precondition, std::move(proof));
    }
    for (const auto& parameter : std::views::reverse(function.parameters)) {
        proof = kernel::ProofTerm::forall_introduction(parameter, std::move(proof));
    }
    return proof;
}

// The arguments of a term, whatever forms it: a call's, a primitive's, a
// projection's or an element's. Null for a variable or a literal.
const std::vector<kernel::Term>* arguments_of(const kernel::Term& term) {
    return std::visit(
        [](const auto& node) -> const std::vector<kernel::Term>* {
            if constexpr (requires { node.arguments; }) {
                return &node.arguments;
            } else {
                return nullptr;
            }
        },
        term.node);
}

// The selection inside `value` whose condition is `condition`, the first met
// walking the term, if any.
std::optional<kernel::Term> selection_on(const kernel::Term& value, const kernel::Proposition& condition) {
    if (const auto* branch = std::get_if<kernel::Prim>(&value.node);
        branch != nullptr && branch->op == kernel::PrimOp::Select && branch->arguments.size() == 3 &&
        kernel::predicate(branch->arguments[0], true) == condition) {
        return value;
    }
    if (const std::vector<kernel::Term>* arguments = arguments_of(value)) {
        for (const kernel::Term& argument : *arguments) {
            if (std::optional<kernel::Term> found = selection_on(argument, condition)) {
                return found;
            }
        }
    }
    return std::nullopt;
}

// `value` with every occurrence of `target` replaced by `by`.
kernel::Term replaced(const kernel::Term& value, const kernel::Term& target, const kernel::Term& by) {
    if (value == target) {
        return by;
    }
    kernel::Term result = value;
    std::visit(
        [&](auto& node) {
            if constexpr (requires { node.arguments; }) {
                for (kernel::Term& argument : node.arguments) {
                    argument = replaced(argument, target, by);
                }
            }
        },
        result.node);
    return result;
}

// Evidence that the postcondition holds of `value`, composed from the evidence
// of the return paths beneath it. A selection the value makes is taken apart by
// the kernel's conditional elimination, as route splitting split on it: at the
// top of the value, or beneath another operation where a local bound to a
// conditional is read there (`!both`, for `both = p && q`), which route
// splitting splits on in the order the next path states. The motive abstracts
// that selection where the value has it and nowhere else, so the
// postcondition's own terms are left as stated, and each arm is the value with
// the arm in its place. Every step is the kernel's to accept.
std::expected<kernel::ProofTerm, std::string> assemble(const obligations::Program& program,
                                                       const obligations::ContractVerification& function,
                                                       const kernel::Term& value, std::size_t depth, std::size_t& leaf,
                                                       const std::map<std::size_t, kernel::ProofTerm>& proven) {
    // A total contract's postcondition is over its parameters and result
    // alone; one stating entry values is partial, and never composed here.
    if (function.entry_values) {
        return std::unexpected("a contract stating entry values has no total definition to compose");
    }
    std::optional<kernel::Term> selection;
    if (const auto* branch = std::get_if<kernel::Prim>(&value.node);
        branch != nullptr && branch->op == kernel::PrimOp::Select && branch->arguments.size() == 3) {
        selection = value;
    } else if (leaf < function.paths.size() && function.paths[leaf].conditions.size() > depth) {
        selection = selection_on(value, function.paths[leaf].conditions[depth].actual);
    }
    if (selection.has_value()) {
        const auto& branch = std::get<kernel::Prim>(selection->node);
        auto when_true =
            assemble(program, function, replaced(value, *selection, branch.arguments[1]), depth + 1, leaf, proven);
        if (!when_true)
            return when_true;
        auto when_false =
            assemble(program, function, replaced(value, *selection, branch.arguments[2]), depth + 1, leaf, proven);
        if (!when_false)
            return when_false;
        kernel::Proposition motive = function.postcondition;
        kernel::Type selected = function.result;
        if (!(*selection == value)) {
            const kernel::Term hole = replaced(kernel::shift(value, 1), kernel::shift(*selection, 1),
                                               kernel::Term::variable(kernel::VarIndex{0}));
            motive = kernel::instantiate(kernel::shift(function.postcondition, 1, 1), hole);
            selected = kernel::Type{branch.type};
        }
        return kernel::ProofTerm::conditional_elimination(
            std::move(selected), branch.arguments[0], branch.arguments[1], branch.arguments[2], std::move(motive),
            kernel::ProofTerm::implication_introduction(kernel::predicate(branch.arguments[0], true),
                                                        std::move(*when_true)),
            kernel::ProofTerm::implication_introduction(kernel::predicate(branch.arguments[0], false),
                                                        std::move(*when_false)));
    }
    if (leaf >= function.paths.size())
        return std::unexpected("missing return path");
    const auto& path = function.paths[leaf++];
    if (path.conditions.size() != depth || !proven.contains(path.obligation)) {
        return std::unexpected("return path is not proven");
    }
    auto body = under_caller(Step{program.obligations[path.obligation].goal, proven.at(path.obligation)}, function,
                             &path, depth, depth);
    if (!body)
        return std::unexpected(body.error());
    return std::move(body->proof);
}

} // namespace

// Composing one obligation's evidence charges a transition per dependency it
// consumes, so a well-formed program's whole search costs at most one
// transition per (obligation, call) pair. The factor above that is slack: a
// valid program never approaches the bound, so it never has to be tuned as
// programs grow. The constant floor covers programs with no calls at all.
std::size_t Composition::budget_for(const obligations::Program& program) {
    std::size_t calls = 0;
    for (const auto& contract : program.contracts) {
        for (const auto& path : contract.paths) {
            calls += path.calls.size() + 1;
        }
    }
    return 64 + 64 * (program.obligations.size() + calls);
}

std::expected<void, std::string> Composition::spend(std::optional<std::size_t> dependency) const {
    if (++transitions_ > budget_) {
        return std::unexpected("the search for evidence exceeded its budget of " + std::to_string(budget_) +
                               " transitions without resolving this obligation");
    }
    // Reaching a dependency that is not proven means the search advanced into a
    // state it had no evidence to enter. Left alone it would revisit that state
    // for as long as it is allowed to, and would read evidence that does not
    // exist. It stops here instead, and says which obligation was missing.
    if (dependency.has_value() && !proven_.contains(*dependency)) {
        return std::unexpected("obligation " + std::to_string(*dependency) +
                               " is not proven, so the search cannot make progress from here");
    }
    return {};
}

Composition::Composition(const obligations::Program& program, SearchCache* cache, obligations::ReplayCapture* capture)
    : program_(program),
      cache_(cache),
      capture_(capture),
      budget_(budget_for(program)) {
    for (std::size_t index = 0; index < program.contracts.size(); ++index) {
        const auto& function = program.contracts[index];
        if (function.partial) {
            for (const auto& condition : function.conditions) {
                conditions_.emplace(condition.obligation, Condition{index, &condition});
            }
            continue;
        }
        for (const auto& path : function.paths) {
            for (std::size_t prefix = 0; prefix < path.calls.size(); ++prefix) {
                const auto& call = path.calls[prefix];
                called_.insert(call.callee.value);
                for (const auto& precondition : call.preconditions) {
                    stages_.emplace(precondition.obligation, Stage{&function, &path, prefix, call.conditions,
                                                                   &precondition.reasoning_goal, false});
                }
            }
            stages_.emplace(path.obligation, Stage{&function, &path, path.calls.size(), path.conditions.size(),
                                                   &path.reasoning_goal, true});
        }
        if (!stages_.contains(function.obligation)) {
            stages_.emplace(function.obligation, Stage{&function, nullptr, 0, 0, nullptr, false});
        }
    }
}

bool Composition::owns(std::size_t obligation) const {
    return stages_.contains(obligation) || conditions_.contains(obligation);
}

// A total contract is established once its theorem about the callee's
// definition has been exported; a partial one once every one of its
// conditions has been accepted.
//
// A contract of another unit is established by a verification interface that
// recorded its proof there and that the obligation layer validated against this
// unit's own statement of it (SPEC.md TUBOUND-003, TUBOUND-004). It is the one contract
// established without an obligation of this unit, and every claim resting on it
// names it (TUBOUND-006). The kernel still checks each condition that supposes it.
bool Composition::established(std::size_t contract) const {
    const auto& function = program_.contracts[contract];
    if (function.imported.has_value()) {
        return true;
    }
    // An abstract function's contract owes nothing of its own: it is
    // established once it is checked against what it overrides, at once when
    // it overrides nothing (SPEC.md CLASS-016).
    if (function.abstract && function.conditions.empty()) {
        return true;
    }
    return function.partial ? partial_established_.contains(contract) : exported_.contains(function.function.value);
}

// A condition supposes the postconditions of the contracts its path calls, so
// it is not offered to the kernel until each of those is established. A
// contract of its own recursion group is the exception: it is supposed as the
// induction hypothesis, which the group's measure descents justify, and the
// group is established only once every member's conditions are proven
// (SPEC.md TERMINATION-007). What a condition states is then decided by the
// kernel like any other goal.
std::expected<Evidence, std::string> Composition::propose_condition(const Condition& condition,
                                                                    std::size_t obligation) const {
    const std::vector<std::size_t>& group = program_.contracts[condition.contract].recursion;
    for (const std::size_t callee : condition.condition->callees) {
        if (std::ranges::find(group, callee) != group.end()) {
            continue;
        }
        if (!established(callee)) {
            return std::unexpected("callee '" + program_.contracts[callee].name + "' is not proven");
        }
    }
    // A path claimed not to occur is established by the contradiction written
    // for it, never by a strategy (SPEC.md VERIFIED-023, CASE-005).
    const obligations::Obligation& stated = program_.obligations[obligation];
    if (stated.evidence.has_value()) {
        return Evidence{*stated.evidence, "written contradiction"};
    }
    if (stated.origin == obligations::Origin::ImpossiblePath) {
        return std::unexpected("a runtime path is shown not to occur only by the contradiction written for it");
    }
    if (stated.origin == obligations::Origin::OmittedCase) {
        return std::unexpected("an omitted case is shown not to occur only by the contradiction written for it");
    }
    auto candidate = automation::propose(program_.context, stated.goal, cache_);
    if (!candidate.has_value()) {
        return std::unexpected("no strategy produced candidate evidence");
    }
    return Evidence{std::move(candidate->proof), "partial-correctness condition by " + candidate->strategy};
}

std::expected<Evidence, std::string> Composition::propose(std::size_t obligation) const {
    if (const auto condition = conditions_.find(obligation); condition != conditions_.end()) {
        return propose_condition(condition->second, obligation);
    }
    const auto& stage = stages_.at(obligation);
    const auto& function = *stage.function;
    if (stage.path == nullptr) {
        std::size_t leaf = 0;
        auto proof = assemble(program_, function, function.returned_value, 0, leaf, proven_);
        if (!proof)
            return std::unexpected(proof.error());
        if (leaf != function.paths.size())
            return std::unexpected("return tree does not cover every path");
        return Evidence{close(function, std::move(*proof)), "verified-path-composition"};
    }
    const auto& path = *stage.path;
    const std::size_t dependencies = stage.prefix + (stage.path_end ? 0 : 1);
    for (std::size_t index = 0; index < dependencies; ++index) {
        const auto& call = path.calls[index];
        if (!callees_.contains(call.callee.value)) {
            return std::unexpected("callee '" + call.callee_name + "' is not proven");
        }
        if (index < stage.prefix && !std::ranges::all_of(
                                        call.preconditions,
                                        [this](const obligations::CallPrecondition& precondition) {
                                            return proven_.contains(precondition.obligation);
                                        })) {
            return std::unexpected("call-site precondition for '" + call.callee_name + "' is not proven");
        }
    }

    auto candidate = automation::propose(program_.context, *stage.reasoning, cache_);
    if (!candidate.has_value()) {
        return std::unexpected("no evidence for reasoning from the callee contracts");
    }
    // The kernel answers once for one candidate, goal and context.
    const bool answered = candidate->acceptance && candidate->acceptance->matches_context(program_.context) &&
                          candidate->acceptance->proposition() == *stage.reasoning;
    const kernel::CheckResult checked = answered
                                            ? kernel::CheckResult{std::move(*candidate->acceptance)}
                                            : kernel::check(program_.context, *stage.reasoning, candidate->proof, {});
#ifdef CPPL_CAPTURE_REPLAY
    observe_composition(capture_, program_, "contract-only reasoning", *stage.reasoning, candidate->proof,
                        source::SourceLocation{"<contract-only reasoning>", 1, 1}, checked.has_value());
#endif
    if (!checked) {
        return std::unexpected("contract-only goal: " + kernel::describe(*stage.reasoning) + "; " +
                               checked.error().detail);
    }

    auto reasoning = instantiate(Step{*stage.reasoning, std::move(candidate->proof)}, parameters_of(function));
    std::vector<kernel::Term> values;
    values.reserve(stage.prefix);
    for (std::size_t index = 0; index < stage.prefix; ++index) {
        values.push_back(path.calls[index].value);
    }
    if (reasoning) {
        reasoning = instantiate(std::move(*reasoning), values);
    }
    reasoning = discharge_preconditions(std::move(reasoning), function, stage.conditions);
    for (std::size_t index = 0; reasoning && index < stage.conditions; ++index) {
        reasoning =
            discharge(std::move(*reasoning), Step{path.conditions[index].actual,
                                                  kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{
                                                      static_cast<std::uint32_t>(stage.conditions - 1 - index)})});
    }
    if (!reasoning) {
        return std::unexpected(reasoning.error());
    }

    for (std::size_t index = 0; index < stage.prefix; ++index) {
        if (auto fuel = spend(); !fuel) {
            return std::unexpected(fuel.error());
        }
        const auto& call = path.calls[index];
        const auto& theorem = callees_.at(call.callee.value);
        auto postcondition = instantiate(Step{theorem.goal, theorem.proof}, call.arguments);
        for (const auto& required : call.preconditions) {
            if (!postcondition) {
                break;
            }
            // Charged against the dependency whose evidence is read on the very
            // next line, so an unproven one stops the search before that read.
            if (auto fuel = spend(required.obligation); !fuel) {
                return std::unexpected(fuel.error());
            }
            auto precondition =
                under_caller(Step{program_.obligations[required.obligation].goal, proven_.at(required.obligation)},
                             function, &path, call.conditions, stage.conditions);
            if (!precondition) {
                return std::unexpected(precondition.error());
            }
            postcondition = discharge(std::move(*postcondition), *precondition);
        }
        if (!postcondition) {
            return std::unexpected(postcondition.error());
        }
        reasoning = discharge(std::move(*reasoning), *postcondition);
        if (!reasoning) {
            return std::unexpected(reasoning.error());
        }
    }
    return Evidence{close(function, std::move(reasoning->proof), &path, stage.conditions), "verified-call-composition"};
}

std::expected<void, std::string> Composition::accept(std::size_t obligation, const kernel::ProofTerm& proof,
                                                     const kernel::Acceptance& acceptance) {
    if (!acceptance.has_proposition()) {
        return std::unexpected("the kernel acceptance has no live proposition");
    }
    if (!acceptance.matches_context(program_.context)) {
        return std::unexpected("the kernel acceptance belongs to another context revision");
    }
    const obligations::Obligation& stated = program_.obligations[obligation];
    if (const auto condition = conditions_.find(obligation); condition != conditions_.end()) {
        // The written evidence of a runtime path claimed not to occur may rest
        // on trusted laws, and is accepted relative to exactly those (SPEC.md
        // TRUSTED-006). A condition's evidence is only ever counted, never
        // composed into another obligation's, so it is never used as more.
        if (!(acceptance.proposition() == obligations::relative_to(stated.assumptions, stated.goal))) {
            return std::unexpected("the kernel accepted a different contract obligation");
        }
        proven_conditions_.insert(obligation);
        const auto proven_whole = [this](std::size_t index) {
            return std::ranges::all_of(program_.contracts[index].conditions,
                                       [this](const obligations::VerificationCondition& each) {
                                           return proven_conditions_.contains(each.obligation);
                                       });
        };
        const std::vector<std::size_t>& group = program_.contracts[condition->second.contract].recursion;
        if (group.empty()) {
            if (proven_whole(condition->second.contract)) {
                partial_established_.insert(condition->second.contract);
            }
        } else if (std::ranges::all_of(group, proven_whole)) {
            partial_established_.insert(group.begin(), group.end());
        }
        return {};
    }
    // A stage's evidence is composed into the evidence of the stages after it,
    // so it establishes its goal outright or not at all.
    if (!(acceptance.proposition() == stated.goal)) {
        return std::unexpected("the kernel accepted a different contract obligation");
    }
    const auto& stage = stages_.at(obligation);
    if (obligation == stage.function->obligation) {
        const auto& function = *stage.function;
        if (function.entry_values) {
            return std::unexpected("a contract stating entry values has no total definition to compose");
        }
        auto body = under_caller(Step{program_.obligations[obligation].goal, proof}, function);
        if (!body) {
            return std::unexpected(body.error());
        }
        auto exported =
            close(function, kernel::ProofTerm::equality_elimination(
                                function.result, function.named_value, function.returned_value, function.postcondition,
                                kernel::ProofTerm::reflexivity(), std::move(body->proof)));
        const auto checked = kernel::check(program_.context, function.theorem, exported, {});
#ifdef CPPL_CAPTURE_REPLAY
        observe_composition(capture_, program_, "callee contract linkage", function.theorem, exported,
                            program_.obligations[obligation].range.begin, checked.has_value());
#endif
        if (!checked) {
            return std::unexpected("callee contract linkage failed: " + checked.error().detail);
        }
        // Only a call in a total contract instantiates this proof tree.
        // Partial contracts still require the successful export above.
        exported_.insert(function.function.value);
        if (called_.contains(function.function.value)) {
            callees_.emplace(function.function.value, Theorem{function.theorem, std::move(exported)});
        }
    } else {
        // A precondition or a path is consumed by a later stage. The
        // completed function is consumed only through its export.
        proven_.emplace(obligation, proof);
    }
    return {};
}

} // namespace cppl::automation
