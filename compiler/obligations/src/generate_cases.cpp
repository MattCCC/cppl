// Proving by contradiction, by cases and by induction, and discharging the
// claims that a path cannot occur.

#include "contradiction.hpp"
#include "cppl/decomposition/decomposition.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/generate.hpp"
#include "cppl/obligations/obligation.hpp"
#ifdef CPPL_CAPTURE_REPLAY
#include "cppl/obligations/replay_observation.hpp"
#endif
#include "cppl/source/location.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "generate_detail.hpp"
#include "lowering.hpp"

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

namespace cppl::obligations {

using detail::generation::Body;
using detail::generation::report;

namespace {

using detail::arithmetic_fact;

using detail::Standing;
using detail::Unestablished;

} // namespace

namespace detail::generation {

std::optional<kernel::ProofTerm> scoped_evidence(const kernel::Context& context, const kernel::Proposition& goal,
                                                 const std::vector<kernel::Type>& binders,
                                                 const std::vector<Standing>& standing,
                                                 const CaseAutomation* automation, const ScopedCheckObserver& observe) {
    // Exact standing hypotheses require no search. They have already been
    // shifted to the current binder depth by the scope owner. The enclosing
    // proof still checks the supplied hypothesis index independently.
    for (const auto& premise : standing) {
        if (premise.proposition == goal)
            return premise.evidence;
    }
    if (automation == nullptr || !*automation || binders.size() > 128 || standing.size() > 128)
        return std::nullopt;

    // `standing` is innermost first. Introduce in reverse order when closing
    // the goal; the stored proof terms continue to name the original scope.
    kernel::Proposition closed = goal;
    for (const auto& premise : standing)
        closed = kernel::Proposition::implication(premise.proposition, std::move(closed));
    for (const auto& binder : std::views::reverse(binders))
        closed = kernel::Proposition::for_all(binder, std::move(closed));

    auto checked = (*automation)(context, closed);
    const bool accepted = checked && kernel::check(context, closed, *checked, kernel::CoreLimits{}).has_value();
    if (checked && observe)
        observe(closed, *checked, accepted);
#ifdef CPPL_CAPTURE_REPLAY
    if (checked && !observe)
        observe_auxiliary_check("scoped premise", context, closed, *checked, {"<scoped premise>", 1, 1}, accepted);
#endif
    if (!accepted)
        return std::nullopt;

    // Eliminate only the freshly closed prefix. Verify the intermediate
    // shapes as well as the final goal; never assume a successful producer
    // described the right proposition or use a moved-from proof term.
    kernel::ProofTerm term = std::move(*checked);
    kernel::Proposition current = std::move(closed);
    for (std::size_t position = 0; position < binders.size(); ++position) {
        const auto* quantified = std::get_if<kernel::Forall>(&current.node);
        if (quantified == nullptr || quantified->binder != binders[position])
            return std::nullopt;
        const auto argument = kernel::Term::variable(kernel::parameter_reference(binders.size(), position));
        auto instance = kernel::instantiate(*quantified->body, argument);
        term = kernel::ProofTerm::forall_elimination(std::move(current), std::move(term), argument);
        current = std::move(instance);
    }
    for (const auto& premise : std::views::reverse(standing)) {
        const auto* implication = std::get_if<kernel::Implies>(&current.node);
        if (implication == nullptr || *implication->premise != premise.proposition)
            return std::nullopt;
        kernel::Proposition conclusion = *implication->conclusion;
        term = kernel::ProofTerm::implication_elimination(std::move(current), std::move(term), premise.evidence);
        current = std::move(conclusion);
    }
    if (current != goal)
        return std::nullopt;
    return term;
}

bool discharge_named_premises(const kernel::Context& context, kernel::Proposition& proposition,
                              kernel::ProofTerm& evidence, const std::vector<kernel::Type>& binders,
                              const std::vector<Standing>& standing, const CaseAutomation* automation,
                              const kernel::Proposition* target, std::optional<kernel::Proposition>* unproven) {
    // A contradiction requires an equality. A let may name a compound
    // proposition, including an implication that must remain intact.
    const auto matches = [&](const kernel::Proposition& stated) {
        return target ? convertible(context, stated, *target) : std::holds_alternative<kernel::Eq>(stated.node);
    };
    constexpr std::size_t max_premises = 32;
    const auto* tail = &proposition;
    std::size_t count = 0;
    while (const auto* implication = std::get_if<kernel::Implies>(&tail->node)) {
        if (target && matches(*tail))
            break;
        if (++count > max_premises)
            return false;
        tail = &*implication->conclusion;
    }
    if (!matches(*tail))
        return false;
    if (count == 0)
        return true;

    // Transactional: on failure retain the original proposition and term so
    // diagnostics and other proof consumers cannot observe partial evidence.
    kernel::Proposition current = proposition;
    kernel::ProofTerm term = evidence;
    for (std::size_t i = 0; i < count; ++i) {
        const auto* implication = std::get_if<kernel::Implies>(&current.node);
        if (implication == nullptr)
            return false;
        auto premise = scoped_evidence(context, *implication->premise, binders, standing, automation);
        if (!premise) {
            if (unproven != nullptr)
                *unproven = *implication->premise;
            return false;
        }
        kernel::Proposition conclusion = *implication->conclusion;
        term = kernel::ProofTerm::implication_elimination(std::move(current), std::move(term), std::move(*premise));
        current = std::move(conclusion);
    }
    if (!matches(current))
        return false;
    proposition = std::move(current);
    evidence = std::move(term);
    return true;
}

// Records an established omission as the obligation CASE-012 and CASE-016
// require, with an origin, provenance and identity of its own and a goal that
// stands apart from the proof it was written in: that the premises standing in
// the omitted case, closed over the binders they stand under, cannot all hold:
// that together they establish `False`. Its evidence is the refutation `absurd`,
// which the kernel checks against that goal on its own.
//
// Every premise in `body` is stated at the body's depth (`Underneath`), so they
// are introduced after all the binders, in the order they were assumed; that
// keeps each hypothesis the refutation names at the same position it had where
// the refutation was built.
void record_omission(const Body& body, const vir::CaseArm& arm, const vir::Reference& named,
                     const kernel::ProofTerm& absurd) {
    kernel::Proposition goal = kernel::Proposition::falsity();
    kernel::ProofTerm evidence = absurd;
    for (std::size_t index = body.assumptions.size(); index > 0; --index) {
        const kernel::Proposition& premise = body.assumptions[index - 1].second;
        goal = kernel::Proposition::implication(premise, std::move(goal));
        evidence = kernel::ProofTerm::implication_introduction(premise, std::move(evidence));
    }
    for (const kernel::Type& binder : std::views::reverse(body.binders)) {
        goal = kernel::Proposition::for_all(binder, std::move(goal));
        evidence = kernel::ProofTerm::forall_introduction(binder, std::move(evidence));
    }

    // The refutation may name a trusted law, whose hypothesis stands outside
    // everything closed over above. The claim is therefore made relative to
    // every trusted law of the proof it is written in: more than the refutation
    // may need, never less.
    Obligation obligation;
    if (body.trusted != nullptr) {
        obligation.assumptions = *body.trusted;
        for (TrustedPremise& premise : std::views::reverse(obligation.assumptions)) {
            premise.direct = false;
            evidence = kernel::ProofTerm::implication_introduction(premise.proposition, std::move(evidence));
        }
    }
    obligation.origin = Origin::OmittedCase;
    obligation.subject = "case '" + arm.label + "' of " + declared_as(body.proof, body.program);
    obligation.written_in = body.proof.id;
    if (const auto* proof = std::get_if<vir::ProofRef>(&named.node)) {
        if (const auto built = body.built_index.find(proof->proof.value); built != body.built_index.end()) {
            const WrittenProof& used = body.built[built->second];
            obligation.uses.push_back(ProofUse{used.name, used.range.begin});
        }
    }
    if (const auto* law = std::get_if<vir::LawRef>(&named.node); law != nullptr && body.laws != nullptr) {
        if (const auto used = body.laws->find(law->law); used != body.laws->end()) {
            obligation.uses.push_back(used->second.use);
        }
    }
    obligation.goal = std::move(goal);
    obligation.evidence = std::move(evidence);
    obligation.range = source::SourceRange{arm.location, {}};

    obligation.id = identify_impossibility(Origin::OmittedCase, body.context, obligation.subject, obligation.goal,
                                           body.omissions->size());
    body.omissions->push_back(std::move(obligation));
}

} // namespace detail::generation

namespace {

// At most this many arms in one statement, so malformed VIR cannot make
// evidence construction grow without bound. Proof-resource limits apply too.
constexpr std::size_t kMaxCaseArms = 64;

} // namespace

namespace detail::generation {

// Case splitting is derived evidence, not a new rule.
//
// A provider describes a partition as a list of discriminator conditions. Each
// is an ordinary modeled comparison, and machine comparison is total, so
// conditional elimination on one splits any goal into two branches the kernel
// checks independently. Splitting on the discriminators in turn leaves one
// remaining branch, in which every discriminator is known false; that is the
// tail case, and it receives their conjunction. No completeness claim about the
// representation reaches the kernel: exhaustiveness is a property of evidence
// the kernel rechecks, and a provider that described the wrong partition can
// only fail to produce a proof, never forge one.
std::optional<kernel::ProofTerm> prove_cases(Body& body, const vir::ProofStep& step, const vir::CasesStep& cases,
                                             const kernel::Proposition& goal, diagnostics::Engine& engine) {
    std::vector<kernel::Type> binders;
    const auto* inner = under_quantifiers(goal, binders);
    Body scoped = body;
    scoped.depth += binders.size();
    scoped.binders.insert(scoped.binders.end(), binders.begin(), binders.end());
    for (auto& assumption : scoped.assumptions)
        assumption.second = kernel::shift(assumption.second, static_cast<std::uint32_t>(binders.size()));

    // The partition is asked of the provider here, not taken from the arms.
    // What the frontend recorded is only which case each arm claims; whether
    // those claims cover the representation is decided against the provider's
    // own description.
    const decomposition::Decomposition decomposed = decomposition::decompose({cases.subject, step.location});
    const auto* sum = std::get_if<decomposition::SumDecomposition>(&decomposed);
    if (sum == nullptr) {
        report(engine, diagnostics::Category::ProofFailure, step.location,
               "the subject of this case split has no sum decomposition");
        return std::nullopt;
    }

    TermLowering lowering(body.definitions, scoped.depth);
    std::vector<kernel::Term> discriminators;
    for (const decomposition::CaseDescriptor& descriptor : sum->cases) {
        auto condition = lowering.lower(descriptor.discriminator);
        if (!condition) {
            report(engine, diagnostics::Category::ProofFailure, step.location,
                   "case '" + descriptor.label.text + "' cannot be stated: " + condition.error().reason);
            return std::nullopt;
        }
        discriminators.push_back(std::move(*condition));
    }

    // Which arm proves which case, checked against the provider's partition.
    const bool residual_required = sum->exhaustiveness == decomposition::ExhaustivenessModel::ResidualRequired;
    std::vector<const vir::CaseArm*> claimed(sum->cases.size(), nullptr);
    const vir::CaseArm* residual = nullptr;
    for (const vir::CaseArm& arm : cases.arms) {
        if (arm.descriptor.has_value()) {
            if (*arm.descriptor >= claimed.size() || claimed[*arm.descriptor] != nullptr) {
                report(engine, diagnostics::Category::ProofFailure, arm.location, "malformed case evidence");
                return std::nullopt;
            }
            claimed[*arm.descriptor] = &arm;
            continue;
        }
        if (residual != nullptr || !residual_required) {
            report(engine, diagnostics::Category::ProofFailure, arm.location, "malformed case evidence");
            return std::nullopt;
        }
        residual = &arm;
    }
    // A partition with no residual case and no cases at all would claim the
    // subject has no states, which is not something evidence can establish.
    if (std::ranges::find(claimed, nullptr) != claimed.end() || (residual_required && residual == nullptr) ||
        (!residual_required && sum->cases.empty()) || cases.arms.size() > kMaxCaseArms) {
        report(engine, diagnostics::Category::ProofFailure, step.location, "incomplete case evidence");
        return std::nullopt;
    }

    // The branch in which every discriminator is false. When the partition
    // needs a residual case that is its arm; otherwise the last named case is
    // exactly the negation of the others, and splitting stops one short of it.
    const std::size_t splits = residual_required ? sum->cases.size() : sum->cases.size() - 1;
    const vir::CaseArm& tail = residual_required ? *residual : *claimed.back();

    const auto arm_proof = [&](Body context, const vir::CaseArm& arm) -> std::optional<kernel::ProofTerm> {
        context.steps = &arm.steps;
        context.cursor = 0;
        context.body_location = arm.location;
        if (context.watched.trace != nullptr) {
            context.watched.branch = (arm.omitted ? "omitted case '" : "case '") + arm.label + "'";
        }
        // An omitted case is discharged by one contradiction and nothing else
        // (CASE-004 clause 2). The case's discriminator already stands in this
        // context, so the evidence is checked under it exactly as an arm's body
        // would be (CASE-013), and the omission is recorded as an obligation of
        // its own (CASE-016).
        if (arm.omitted) {
            const auto* discharge =
                arm.steps.size() == 1 ? std::get_if<vir::ContradictionStep>(&arm.steps[0].node) : nullptr;
            if (discharge == nullptr) {
                report(engine, diagnostics::Category::ProofFailure, arm.location, "malformed omitted case");
                return std::nullopt;
            }
            return watching(context, *inner, [&] {
                return prove_contradiction(context, arm.steps[0], *discharge, *inner, engine, &arm);
            });
        }
        auto evidence = prove(context, *inner, engine);
        if (evidence && context.cursor != arm.steps.size()) {
            report(engine, diagnostics::Category::ProofFailure, arm.steps[context.cursor].location,
                   "case arm has already closed its goal");
            return std::nullopt;
        }
        return evidence;
    };

    const auto split = [&](auto&& self, Body context, std::size_t position) -> std::optional<kernel::ProofTerm> {
        if (position == splits) {
            if (position == 0) {
                return arm_proof(context, tail);
            }
            // Supply the tail case's fact: the left-associated conjunction of
            // every exclusion, in the partition's own order, built from the
            // path facts this branch already carries.
            auto fact = context.assumptions[context.assumptions.size() - position].second;
            auto evidence = kernel::ProofTerm::hypothesis({static_cast<std::uint32_t>(position - 1)});
            for (std::size_t index = 1; index < position; ++index) {
                fact = kernel::Proposition::conjunction(
                    std::move(fact), context.assumptions[context.assumptions.size() - position + index].second);
                evidence = kernel::ProofTerm::conjunction_introduction(
                    std::move(evidence),
                    kernel::ProofTerm::hypothesis({static_cast<std::uint32_t>(position - index - 1)}));
            }
            context.assumptions.emplace_back(kUnnamed, fact);
            auto arm = arm_proof(context, tail);
            if (!arm)
                return std::nullopt;
            return kernel::ProofTerm::implication_elimination(
                kernel::Proposition::implication(fact, *inner),
                kernel::ProofTerm::implication_introduction(fact, std::move(*arm)), std::move(evidence));
        }

        const kernel::Term& condition = discriminators[position];
        const auto positive = kernel::predicate(condition, true);
        const auto negative = kernel::predicate(condition, false);
        Body holds = context;
        holds.assumptions.emplace_back(kUnnamed, positive);
        auto at_case = arm_proof(holds, *claimed[position]);
        if (!at_case)
            return std::nullopt;
        context.assumptions.emplace_back(kUnnamed, negative);
        auto otherwise = self(self, context, position + 1);
        if (!otherwise)
            return std::nullopt;
        return kernel::ProofTerm::conditional_elimination(
            kernel::Type{kernel::kBoolean}, condition, kernel::Term::literal(kernel::kBoolean, 1),
            kernel::Term::literal(kernel::kBoolean, 1), kernel::shift(*inner, 1),
            kernel::ProofTerm::implication_introduction(positive, std::move(*at_case)),
            kernel::ProofTerm::implication_introduction(negative, std::move(*otherwise)));
    };

    auto evidence = split(split, scoped, 0);
    if (!evidence)
        return std::nullopt;
    return quantify(binders, std::move(*evidence));
}

} // namespace detail::generation

namespace {

// One case of `induction x;`, closed by automation (SPEC.md INDUCT-005).
//
// The case is stated as a claim of its own, closed over every binder and every
// premise standing where the statement is written, so automation sees exactly
// what a written arm would and nothing more: no trusted law is among the
// premises, because no strategy ever supposes one. The candidate is checked by
// the kernel against that claim here, and is then used by eliminating it at
// the binders and premises it was closed over, so what the whole proof rests on
// is checked again with it.
std::optional<kernel::ProofTerm> automatic_case(const Body& body, const kernel::Proposition& goal,
                                                const std::string& label, const vir::InductionStep& induction,
                                                const source::SourceLocation& location, diagnostics::Engine& engine) {
    detail::generation::ScopedCheckObserver observe;
#ifdef CPPL_CAPTURE_REPLAY
    observe = [&](const kernel::Proposition& closed, const kernel::ProofTerm& evidence, bool accepted) {
        observe_auxiliary_check("automatic induction " + label, body.context, closed, evidence, location, accepted);
    };
#endif
    auto candidate = detail::generation::scoped_evidence(body.context, goal, body.binders, standing_assumptions(body),
                                                         body.automation, observe);
    if (!candidate) {
        report(engine, diagnostics::Category::ProofFailure, location,
               "automation does not establish the '" + label + "' case of induction over '" + induction.subject + "'",
               "the case to prove is " + kernel::describe(goal) + "; write the arms to prove it explicitly");
    }
    return candidate;
}

} // namespace

namespace detail::generation {

namespace {

// `premise` stated outside the innermost `binders` it stands under, where it
// mentions none of them.
std::optional<kernel::Proposition> stated_outside(const kernel::Proposition& premise, std::uint32_t binders) {
    const kernel::Term innermost = kernel::Term::variable(kernel::VarIndex{0});
    kernel::Proposition outside = premise;
    for (std::uint32_t index = 0; index < binders; ++index) {
        outside = kernel::instantiate(outside, innermost);
    }
    return kernel::shift(outside, binders) == premise ? std::optional{std::move(outside)} : std::nullopt;
}

// Induction over a variable that a statement, or an enclosing arm, has already
// introduced. The principle establishes a claim about every value, so the goal
// is restated of every value of the subject: the quantifiers from the subject
// inwards are put back, and every premise standing here that mentions one of
// them is supposed again in front of the goal. A premise that mentions none
// keeps standing in both arms. The restatement is proved by induction, closed
// over what stands outside it, and eliminated at the variables and premises it
// was restated over, so nothing proved of one value is used at another.
std::optional<kernel::ProofTerm> restated_induction(const Body& body, const vir::ProofStep& step,
                                                    const vir::InductionStep& induction,
                                                    const kernel::Proposition& goal, diagnostics::Engine& engine) {
    const std::size_t level = induction.level;
    const auto reopened = static_cast<std::uint32_t>(body.depth - level);
    const Opened opened = open_ranges(body, goal);

    Body outer = body;
    outer.assumptions.clear();
    std::vector<std::size_t> kept;
    std::vector<std::size_t> supposed;
    for (std::size_t index = 0; index < body.assumptions.size(); ++index) {
        const auto& [name, premise] = body.assumptions[index];
        if (std::optional<kernel::Proposition> outside = stated_outside(premise, reopened)) {
            kept.push_back(index);
            outer.assumptions.emplace_back(name, std::move(*outside));
            continue;
        }
        // A membership made to stand for a statement is still in front of the
        // goal that statement was given.
        if (name == kRange && opened.binders.empty() && std::ranges::contains(opened.memberships, premise)) {
            continue;
        }
        supposed.push_back(index);
        outer.restated.emplace_back(name, induction.subject);
    }

    kernel::Proposition current = goal;
    for (const std::size_t index : std::views::reverse(supposed)) {
        current = kernel::Proposition::implication(body.assumptions[index].second, std::move(current));
    }
    for (std::size_t position = body.depth; position > level; --position) {
        current = kernel::Proposition::for_all(body.binders[position - 1], std::move(current));
    }
    outer.depth = level;
    outer.binders.erase(outer.binders.begin() + static_cast<std::ptrdiff_t>(level), outer.binders.end());

    std::optional<kernel::ProofTerm> proven = prove_induction(outer, step, induction, current, engine);
    if (!proven.has_value()) {
        return std::nullopt;
    }

    kernel::ProofTerm term = std::move(*proven);
    for (const auto& [name, premise] : std::views::reverse(outer.assumptions)) {
        current = kernel::Proposition::implication(premise, std::move(current));
        term = kernel::ProofTerm::implication_introduction(premise, std::move(term));
    }
    for (const kernel::Type& binder : std::views::reverse(outer.binders)) {
        current = kernel::Proposition::for_all(binder, std::move(current));
        term = kernel::ProofTerm::forall_introduction(binder, std::move(term));
    }
    const std::size_t trusted = body.trusted != nullptr ? body.trusted->size() : 0;
    for (std::size_t position = trusted; position > 0; --position) {
        const kernel::Proposition& premise = (*body.trusted)[position - 1].proposition;
        current = kernel::Proposition::implication(premise, std::move(current));
        term = kernel::ProofTerm::implication_introduction(premise, std::move(term));
    }

    const auto at_variable = [&](std::size_t position) {
        const kernel::Term variable = kernel::Term::variable(kernel::parameter_reference(body.depth, position));
        kernel::Proposition instance = kernel::instantiate(*std::get<kernel::Forall>(current.node).body, variable);
        term = kernel::ProofTerm::forall_elimination(std::move(current), std::move(term), variable);
        current = std::move(instance);
    };
    // A hypothesis counts back from the innermost, and a trusted premise stands
    // outside every other.
    const std::size_t standing = trusted + body.assumptions.size();
    const auto from_hypothesis = [&](std::size_t position) {
        kernel::Proposition conclusion = *std::get<kernel::Implies>(current.node).conclusion;
        term = kernel::ProofTerm::implication_elimination(std::move(current), std::move(term),
                                                          kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{
                                                              static_cast<std::uint32_t>(standing - 1 - position)}));
        current = std::move(conclusion);
    };
    for (std::size_t position = 0; position < trusted; ++position) {
        from_hypothesis(position);
    }
    for (std::size_t position = 0; position < level; ++position) {
        at_variable(position);
    }
    for (const std::size_t index : kept) {
        from_hypothesis(trusted + index);
    }
    for (std::size_t position = level; position < body.depth; ++position) {
        at_variable(position);
    }
    for (const std::size_t index : supposed) {
        from_hypothesis(trusted + index);
    }
    return term;
}

} // namespace

// `induction x { zero => ... successor(pred) => ... }` and `induction x;`
// (SPEC.md 21, GRAMMAR.md 5.8).
//
// The subject names the quantifier `induction.level` binders into the goal. The
// binders in front of it are introduced as a universal introduction would, and
// the quantifier itself is established by the kernel's unsigned induction rule
// (FOUNDATIONS.md 74). Its two premises are stated here by the kernel's own
// functions, which the kernel calls again when it checks the evidence: the
// zero arm proves the goal at 0, and the successor arm proves it at the
// predecessor plus one with the range premise and the induction hypothesis
// standing as premises `assume` can name (INDUCT-001, INDUCT-003). Those two
// premises are the step's own implication introductions, so neither exists
// outside the successor arm (FOUNDATIONS.md 10).
//
// Where a statement or an enclosing arm has already introduced the quantifier,
// the goal is first restated with it (`restated_induction`).
std::optional<kernel::ProofTerm> prove_induction(Body& body, const vir::ProofStep& step,
                                                 const vir::InductionStep& induction, const kernel::Proposition& goal,
                                                 diagnostics::Engine& engine) {
    if (body.depth > induction.level) {
        return restated_induction(body, step, induction, goal, engine);
    }

    std::vector<kernel::Type> binders;
    const kernel::Proposition* at = &goal;
    while (body.depth + binders.size() < induction.level) {
        const auto* leading = std::get_if<kernel::Forall>(&at->node);
        if (leading == nullptr) {
            break;
        }
        binders.push_back(leading->binder);
        at = &*leading->body;
    }
    const auto* quantified = std::get_if<kernel::Forall>(&at->node);
    const std::optional<kernel::Type> subject = lower_type(induction.type);
    if (body.depth + binders.size() != induction.level || quantified == nullptr || !subject.has_value() ||
        !(*subject == quantified->binder)) {
        report(engine, diagnostics::Category::ProofFailure, step.location,
               "the goal here does not quantify over '" + induction.subject + "'",
               "the goal is " + kernel::describe(goal));
        return std::nullopt;
    }
    const bool natural = induction.type.is_domain() && !induction.type.integer_type().is_signed;
    const auto motive =
        subject->is_integer() && (natural || subject->integer_type().signedness == kernel::Signedness::Unsigned)
            ? kernel::induction_motive(subject->integer_type(), *quantified->body)
            : std::nullopt;
    if (!motive) {
        report(engine, diagnostics::Category::ProofFailure, step.location,
               "induction over '" + induction.subject + "' has no supported principle for this goal",
               natural ? "the natural quantifier must be guarded by its own nonnegative membership; "
                         "other universal binders and implication premises may enclose that guard"
                       : kernel::describe(*subject));
        return std::nullopt;
    }
    const kernel::IntType& type = subject->integer_type();
    const kernel::Proposition base = kernel::induction_base(type, *motive);
    const kernel::Proposition successor = kernel::induction_step(type, *motive);

    Body scoped = body;
    scoped.depth += binders.size();
    scoped.binders.insert(scoped.binders.end(), binders.begin(), binders.end());
    for (auto& assumption : scoped.assumptions)
        assumption.second = kernel::shift(assumption.second, static_cast<std::uint32_t>(binders.size()));

    std::optional<kernel::ProofTerm> zero;
    std::optional<kernel::ProofTerm> next;
    if (induction.automatic) {
        zero = automatic_case(scoped, base, "zero", induction, step.location, engine);
        if (!zero)
            return std::nullopt;
        next = automatic_case(scoped, successor, "successor", induction, step.location, engine);
        if (!next)
            return std::nullopt;
    } else {
        const auto arm = [&](Body context, const std::vector<vir::ProofStep>& steps,
                             const source::SourceLocation& location,
                             const kernel::Proposition& case_goal) -> std::optional<kernel::ProofTerm> {
            context.steps = &steps;
            context.cursor = 0;
            context.body_location = location;
            auto evidence = prove(context, case_goal, engine);
            if (evidence && context.cursor != steps.size()) {
                report(engine, diagnostics::Category::ProofFailure, steps[context.cursor].location,
                       "induction arm has already closed its goal");
                return std::nullopt;
            }
            return evidence;
        };
        Body at_zero = scoped;
        if (at_zero.source_parameters == 0)
            return std::nullopt;
        --at_zero.source_parameters;
        if (scoped.watched.trace != nullptr) {
            at_zero.watched.branch = "case 'zero'";
            subject_becomes(at_zero, induction.level, std::nullopt);
        }
        zero = arm(std::move(at_zero), induction.zero, induction.zero_location, base);
        if (!zero)
            return std::nullopt;

        // forall n. n < max -> P(n) -> P(n + 1): the arm stands under `n`, with
        // the range premise and the hypothesis supposed in that order.
        const auto& stepped = std::get<kernel::Forall>(successor.node);
        const auto& range = std::get<kernel::Implies>(stepped.body->node);
        const auto& hypothesis = std::get<kernel::Implies>(range.conclusion->node);
        Body under = scoped;
        under.depth += 1;
        under.binders.push_back(stepped.binder);
        for (auto& assumption : under.assumptions)
            assumption.second = kernel::shift(assumption.second, 1);
        under.assumptions.emplace_back(kUnnamed, *range.premise);
        under.assumptions.emplace_back(kUnnamed, *hypothesis.premise);
        if (scoped.watched.trace != nullptr) {
            under.watched.branch = "case 'successor(" + induction.predecessor + ")'";
            subject_becomes(under, induction.level, induction.predecessor);
        }
        auto closed = arm(under, induction.successor, induction.successor_location, *hypothesis.conclusion);
        if (!closed)
            return std::nullopt;
        next = kernel::ProofTerm::forall_introduction(
            stepped.binder,
            kernel::ProofTerm::implication_introduction(
                *range.premise, kernel::ProofTerm::implication_introduction(*hypothesis.premise, std::move(*closed))));
    }

    return quantify(binders,
                    kernel::ProofTerm::unsigned_induction(quantified->binder, std::move(*zero), std::move(*next)));
}

// Builds the evidence each claim that a runtime path cannot occur names
// (SPEC.md VERIFIED-023, CASE-013).
//
// A claim's goal is its path's fresh values and supposed facts closed over
// `False`. Its evidence introduces them in turn and, beneath all of them,
// refutes the named proof's conclusion together with every fact into `False`:
// the mechanism an omitted case and a `contradiction` statement use, applied to
// the facts of a path rather than to the premises of a proof. A claim that
// cannot be given evidence is reported once, here, and stands unproven; nothing
// looks for other evidence for it (CASE-005, CASE-015).
void discharge_path_claims(const vir::Module& module, const DefinitionMap& definitions, Program& program,
                           diagnostics::Engine& engine, const CaseAutomation& automation) {
    for (PathClaim& claim : program.path_claims) {
        Obligation& obligation = program.obligations[claim.obligation];
        const auto refuse = [&](std::string message, std::vector<std::string> notes) {
            obligation.refusal = message;
            report(engine, diagnostics::Category::ProofFailure, claim.location, std::move(message), std::move(notes));
        };

        // A name no proof declares was reported where it was resolved.
        if (!claim.proof.has_value()) {
            obligation.refusal = "'" + claim.evidence + "' names no proof declaration";
            continue;
        }
        // An omission in a split's arm uses this mechanism for a claim of its
        // own, and is refused in its own words (SPEC.md CASE-012, CASE-016).
        const bool omission = obligation.origin == Origin::OmittedCase;
        const auto proof = std::ranges::find(program.proofs, *claim.proof, &WrittenProof::id);
        if (proof == program.proofs.end()) {
            // One refused here is named as it was declared. One with no goal
            // was refused where it is stated, or where its law is.
            const auto written = std::ranges::find(module.proofs, *claim.proof, &vir::Proof::id);
            const bool has_goal =
                written != module.proofs.end() &&
                (!written->law || std::ranges::contains(program.obligations, written->law, &Obligation::law));
            refuse((has_goal ? declared_as(*written, program) : "'" + claim.evidence + "'") +
                       " was not admitted, so the claim that " +
                       (omission ? obligation.subject : "runtime path '" + obligation.subject + "'") +
                       " cannot occur has no evidence",
                   {"the reason it was not admitted is reported above"});
            continue;
        }
        const std::string evidence_name =
            declared_as(vir::Reference{vir::ProofRef{*claim.proof}, claim.evidence}, program);
        obligation.uses.push_back(ProofUse{proof->name, proof->range.begin});

        // A proof established relative to trusted laws is used relative to the
        // same ones (SPEC.md TRUSTED-006). They are supposed outside everything
        // the claim's goal introduces, so each stands past every fact of the
        // path, and each premise of the proof is discharged by its supposition.
        std::uint32_t facts = 0;
        for (const kernel::Proposition* walk = &obligation.goal;;) {
            if (const auto* quantified = std::get_if<kernel::Forall>(&walk->node)) {
                walk = &*quantified->body;
            } else if (const auto* implication = std::get_if<kernel::Implies>(&walk->node)) {
                ++facts;
                walk = &*implication->conclusion;
            } else {
                break;
            }
        }
        const std::vector<TrustedPremise>& trusted = proof->assumptions;
        kernel::ProofTerm term = proof->term;
        kernel::Proposition named = relative_to(trusted, proof->goal);
        for (std::size_t position = 0; position < trusted.size(); ++position) {
            kernel::Proposition conclusion = *std::get<kernel::Implies>(named.node).conclusion;
            term = kernel::ProofTerm::implication_elimination(
                std::move(named), std::move(term),
                kernel::ProofTerm::hypothesis(
                    kernel::HypothesisIndex{facts + static_cast<std::uint32_t>(trusted.size() - 1 - position)}));
            named = std::move(conclusion);
        }
        bool instantiated = true;
        for (std::size_t index = 0; index < claim.arguments.size() && instantiated; ++index) {
            const auto* quantified = next_quantifier(named);
            if (quantified == nullptr) {
                refuse(
                    evidence_name + " is instantiated at more arguments than it quantifies over",
                    {"at this argument it establishes " + kernel::describe(named) + ", which quantifies over nothing"});
                instantiated = false;
            } else if (!(quantified->binder == claim.argument_types[index])) {
                refuse(evidence_name + " quantifies over '" + kernel::describe(quantified->binder) +
                           "' and cannot be instantiated at a term of type '" +
                           kernel::describe(claim.argument_types[index]) + "'",
                       {"argument " + std::to_string(index + 1) + " of '" + claim.evidence + "'"});
                instantiated = false;
            } else {
                specialize_evidence(named, term, *quantified, claim.arguments[index]);
            }
        }
        if (!instantiated) {
            continue;
        }
        // The goal's introductions, outermost first, and the premises they put
        // in scope, each with the number of binders standing where it is.
        struct Introduction {
            const kernel::Proposition* premise = nullptr; // null for a binder
            const kernel::Type* binder = nullptr;
            std::size_t binders = 0;
        };
        std::vector<Introduction> introductions;
        std::vector<kernel::Type> local_types;
        std::size_t binders = 0;
        const kernel::Proposition* current = &obligation.goal;
        while (true) {
            if (const auto* quantified = std::get_if<kernel::Forall>(&current->node)) {
                local_types.push_back(quantified->binder);
                introductions.push_back(Introduction{nullptr, &quantified->binder, binders++});
                current = &*quantified->body;
            } else if (const auto* implication = std::get_if<kernel::Implies>(&current->node)) {
                introductions.push_back(Introduction{&*implication->premise, nullptr, binders});
                current = &*implication->conclusion;
            } else {
                break;
            }
        }
        // Every fact of the path, innermost first, restated beneath all the
        // binders, where the refutation stands.
        std::vector<Standing> standing;
        std::uint32_t hypothesis = 0;
        for (const Introduction& introduced : std::views::reverse(introductions)) {
            if (introduced.premise == nullptr) {
                continue;
            }
            standing.push_back(
                Standing{kernel::shift(*introduced.premise, static_cast<std::uint32_t>(binders - introduced.binders)),
                         kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{hypothesis++})});
        }

        // Do not discharge the named proof's application premises with its
        // own conclusion or with arbitrary trusted laws. Only path facts are
        // available. The final refutation still has its original independent
        // obligation and passes through normal evidence replay.
        std::optional<kernel::Proposition> unproven;
        if (!discharge_named_premises(program.context, named, term, local_types, standing, &automation, nullptr,
                                      &unproven)) {
            refuse("'" + claim.evidence + "' does not establish an equality, so it cannot state a contradiction",
                   with_owed(module, program, definitions, claim, local_types, standing, automation, unproven,
                             "it establishes " + kernel::describe(named) +
                                 "; every application premise, including refinement membership, must be proven on "
                                 "this path"));
            continue;
        }
        if (!arithmetic_fact(program.context, named, local_types)) {
            refuse("'" + claim.evidence +
                       "' establishes an equality linear arithmetic cannot state, so it cannot state a contradiction",
                   {"it establishes " + kernel::describe(named)});
            continue;
        }
        std::expected<kernel::ProofTerm, Unestablished> absurd = detail::refute(
            program.context, kernel::ArithmeticFact{named, kernel::Box<kernel::ProofTerm>{std::move(term)}}, standing,
            local_types, &automation);
        if (!absurd.has_value()) {
            refuse(omission ? "omitted " + obligation.subject + " is not shown to be impossible"
                            : "runtime path '" + obligation.subject + "' is not shown to be unreachable",
                   {absurd.error().kind == Unestablished::Kind::Unreadable
                        ? "the facts established on that path cannot be stated as linear arithmetic: " +
                              absurd.error().detail
                        : "'" + claim.evidence + "' establishes " + kernel::describe(named) +
                              (omission ? ", and no contradiction with the facts established on that path, including "
                                          "the case's own discriminator, was found"
                                        : ", and no contradiction with the facts established on that path was found")});
            continue;
        }

        kernel::ProofTerm evidence = std::move(*absurd);
        for (const Introduction& introduced : std::views::reverse(introductions)) {
            evidence = introduced.premise != nullptr
                           ? kernel::ProofTerm::implication_introduction(*introduced.premise, std::move(evidence))
                           : kernel::ProofTerm::forall_introduction(*introduced.binder, std::move(evidence));
        }
        obligation.assumptions = trusted;
        for (TrustedPremise& premise : std::views::reverse(obligation.assumptions)) {
            premise.direct = false;
            evidence = kernel::ProofTerm::implication_introduction(premise.proposition, std::move(evidence));
        }
        obligation.evidence = std::move(evidence);
    }
    program.path_claims.clear();
}

} // namespace detail::generation

} // namespace cppl::obligations
