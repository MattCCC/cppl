#include "cppl/obligations/status.hpp"

#include "available.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/readable.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/ids.hpp"

#include <algorithm>
#include <cstddef>
#include <deque>
#include <optional>
#include <ranges>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations {

namespace {

// More reasons than these are left out of a diagnostic.
constexpr std::size_t kMaxLostFacts = 4;

// Adds the quantifiers `term` names, by position among the `depth` it stands
// under.
void named_in(const kernel::Term& term, std::size_t depth, std::set<std::size_t>& found) {
    if (const auto* variable = std::get_if<kernel::Var>(&term.node)) {
        if (variable->index.value < depth) {
            found.insert(depth - 1 - variable->index.value);
        }
        return;
    }
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.arguments; }) {
                for (const kernel::Term& argument : node.arguments) {
                    named_in(argument, depth, found);
                }
            }
        },
        term.node);
}

void named_in(const kernel::Proposition& proposition, std::size_t depth, std::set<std::size_t>& found) {
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.lhs; }) {
                named_in(node.lhs, depth, found);
                named_in(node.rhs, depth, found);
            } else if constexpr (requires { node.body; }) {
                named_in(*node.body, depth + 1, found);
            } else if constexpr (requires { node.premise; }) {
                named_in(*node.premise, depth, found);
                named_in(*node.conclusion, depth, found);
            } else if constexpr (requires { node.left; }) {
                named_in(*node.left, depth, found);
                named_in(*node.right, depth, found);
            }
        },
        proposition.node);
}

} // namespace

std::vector<std::string> lost_facts(const Obligation& obligation) {
    if (obligation.binder_causes.empty()) {
        return {};
    }
    // What the claim supposes, and the claim beneath it.
    std::vector<std::set<std::size_t>> facts;
    const kernel::Proposition* claim = &obligation.goal;
    std::size_t depth = 0;
    while (true) {
        if (const auto* bound = std::get_if<kernel::Forall>(&claim->node)) {
            claim = &*bound->body;
            ++depth;
        } else if (const auto* supposed = std::get_if<kernel::Implies>(&claim->node)) {
            named_in(*supposed->premise, depth, facts.emplace_back());
            claim = &*supposed->conclusion;
        } else {
            break;
        }
    }
    std::set<std::size_t> named;
    named_in(*claim, depth, named);
    std::vector<std::string> reasons;
    const auto collect = [&] {
        for (const auto& [position, reason] : obligation.binder_causes) {
            if (named.contains(position) && !std::ranges::contains(reasons, reason) && reasons.size() < kMaxLostFacts) {
                reasons.push_back(reason);
            }
        }
    };
    collect();
    for (bool grew = reasons.empty(); grew;) {
        grew = false;
        for (const std::set<std::size_t>& fact : facts) {
            if (std::ranges::any_of(fact, [&](std::size_t position) { return named.contains(position); })) {
                const std::size_t before = named.size();
                named.insert(fact.begin(), fact.end());
                grew = grew || named.size() != before;
            }
        }
    }
    if (reasons.empty()) {
        collect();
    }
    return reasons;
}

diagnostics::ProofFailure rejected_goal(const Program& program, const ObligationId& id, std::string origin,
                                        const std::string& subject, const kernel::Proposition& goal,
                                        const std::vector<std::string>& names,
                                        const std::vector<TrustedPremise>& premises, const std::string& reason) {
    diagnostics::ProofFailure failure;
    failure.obligation = id.text();
    failure.obligation_digest = id.digest.to_hex();
    failure.origin = std::move(origin);
    failure.subject = subject;
    failure.status = describe(Status::Unresolved);
    failure.goal = display_collections(kernel::describe(goal));
    failure.reason = display_collections(reason);
    for (const auto& premise : premises)
        failure.offered_trusted_laws.push_back(premise.name);
    auto stated = readable(program.context, goal, names, program.observations);
    failure.binders = std::move(stated.binders);
    failure.assumptions = std::move(stated.assumptions);
    failure.to_prove = std::move(stated.claim);
    return failure;
}

std::string describe(Status status) {
    switch (status) {
        case Status::Proven:
            return "PROVEN";
        case Status::Trusted:
            return "TRUSTED";
        case Status::RuntimeChecked:
            return "RUNTIME-CHECKED";
        case Status::Unsafe:
            return "UNSAFE";
        case Status::Unverified:
            return "UNVERIFIED";
        case Status::Unresolved:
            return "UNRESOLVED";
    }
    return "UNRESOLVED";
}

std::string describe(Origin origin) {
    switch (origin) {
        case Origin::CallPrecondition:
            return "call-site precondition";
        case Origin::ReturnPath:
            return "return path";
        case Origin::FunctionContract:
            return "function contract";
        case Origin::LawProposition:
            return "law proposition";
        case Origin::ProofProposition:
            return "proof proposition";
        case Origin::LoopEntry:
            return "loop invariant on entry";
        case Origin::LoopPreservation:
            return "loop invariant preservation";
        case Origin::LoopDescent:
            return "loop measure descent";
        case Origin::CallDescent:
            return "recursive call measure descent";
        case Origin::RefinementIntroduction:
            return "refinement membership";
        case Origin::ElementBounds:
            return "element index within extent";
        case Origin::OmittedCase:
            return "omitted case is impossible";
        case Origin::ImpossiblePath:
            return "runtime path is unreachable";
        case Origin::DefinedBehavior:
            return "operation has defined behavior";
        case Origin::OverridePrecondition:
            return "override precondition is no stronger";
        case Origin::OverridePostcondition:
            return "override postcondition is no weaker";
    }
    return "obligation";
}

kernel::Proposition relative_to(const std::vector<TrustedPremise>& premises, kernel::Proposition goal) {
    for (const TrustedPremise& premise : std::views::reverse(premises)) {
        goal = kernel::Proposition::implication(premise.proposition, std::move(goal));
    }
    return goal;
}

const RefinementPredicate* Program::refinement(std::string_view name) const {
    for (const RefinementPredicate& candidate : refinements) {
        if ((candidate.identity.empty() ? candidate.name : candidate.identity) == name) {
            return &candidate;
        }
    }
    return nullptr;
}

const GuardedDefinition* Program::guarded_definition(std::string_view function) const {
    const auto found = std::ranges::find(guarded, function, &GuardedDefinition::function);
    return found == guarded.end() ? nullptr : &*found;
}

const LawStatement* Program::law_statement(std::string_view symbol) const {
    const auto found = std::ranges::find(law_statements, symbol, &LawStatement::symbol);
    return found == law_statements.end() ? nullptr : &*found;
}

const Characterization* Program::characterization(std::string_view function) const {
    const auto found = std::ranges::find(characterized, function, &Characterization::function);
    return found == characterized.end() ? nullptr : &*found;
}

const LibrarySummary* Program::library_summary(std::string_view symbol) const {
    for (const LibrarySummary& candidate : library) {
        if (candidate.symbol == symbol) {
            return &candidate;
        }
    }
    return nullptr;
}

const WrittenProof* Program::proof_for(vir::LawId law) const {
    for (const WrittenProof& proof : proofs) {
        if (proof.law == law && proof.closes_law) {
            return &proof;
        }
    }
    return nullptr;
}

const RecordedLaw* Program::recorded_law(const Obligation& obligation) const {
    if (obligation.origin != Origin::LawProposition || obligation.trusted || !obligation.law.has_value()) {
        return nullptr;
    }
    const auto found = std::ranges::find(recorded_laws, *obligation.law, &RecordedLaw::law);
    return found == recorded_laws.end() ? nullptr : &*found;
}

bool Program::proof_refused(vir::LawId law) const {
    return std::ranges::find(refused_proofs, law) != refused_proofs.end();
}

const WrittenProof* Program::proof_for(const Obligation& obligation) const {
    if (obligation.proof) {
        for (const auto& proof : proofs) {
            if (proof.id == *obligation.proof)
                return &proof;
        }
        return nullptr;
    }
    return obligation.law.has_value() ? proof_for(*obligation.law) : nullptr;
}

bool Program::proof_refused(const Obligation& obligation) const {
    // A direct proposition is always accompanied by a written proof. There is
    // no fallback strategy when its evidence failed to elaborate.
    if (obligation.proof)
        return proof_for(obligation) == nullptr;
    return obligation.law.has_value() && proof_refused(*obligation.law);
}

bool Program::law_body(const std::optional<vir::LawId>& law, const source::SourceLocation& written) const {
    if (!law.has_value() || !written.is_valid()) {
        return false;
    }
    const auto stated = std::ranges::find_if(obligations, [&law](const Obligation& obligation) {
        return obligation.origin == Origin::LawProposition && obligation.law == law;
    });
    return stated != obligations.end() && stated->range.begin == written;
}

namespace {

using detail::Available;
using detail::Supposed;

// How a candidate is shaped where the goal or the premises leave a choice. It
// selects a shape; it never decides that a proposition holds, and every shape it
// produces is put to the kernel.
struct Shaping {
    const kernel::Context& context;
    // Which side of a disjunctive goal to introduce.
    bool prefer_right = false;
    // A deque, since what is available refers into it while more is supposed.
    std::deque<Supposed> supposed = {};
    // Disjunctive premises already split on the way here, so each is split once
    // and the case analysis terminates.
    std::vector<kernel::Proposition> split = {};
    // A goal was met that nothing here closes. The kernel checks a candidate in
    // the order it is built and refuses this one there, so what would stand
    // after that goal is not built: n disjunctive premises have 2^n branches.
    bool stuck = false;
};

// Reflexivity, the evidence left for a goal nothing above closes, and whether
// the kernel will refuse it there.
kernel::ProofTerm by_reflexivity(const kernel::Proposition& goal, Shaping& shaping) {
    const auto* equality = std::get_if<kernel::Eq>(&goal.node);
    if (equality == nullptr) {
        shaping.stuck = true;
    } else {
        const auto lhs = kernel::normalize(shaping.context, equality->lhs, kernel::CoreLimits{});
        const auto rhs = kernel::normalize(shaping.context, equality->rhs, kernel::CoreLimits{});
        shaping.stuck = !lhs || !rhs || !(*lhs == *rhs);
    }
    return kernel::ProofTerm::reflexivity();
}

kernel::ProofTerm shaped_evidence(const kernel::Proposition& goal, Shaping& shaping, std::size_t binders,
                                  std::size_t skip = 0);

// Evidence for a goal that neither quantifies nor implies at its root.
kernel::ProofTerm shaped_body(const kernel::Proposition& goal, Shaping& shaping, std::size_t binders,
                              std::size_t skip) {
    const Available available(shaping.supposed, binders);

    // A goal that is exactly a premise supposed on the way in, or a side of one,
    // is closed by that premise, innermost first. This is a structural match
    // against what the goal itself introduced, not a search: no equality is used
    // to transform anything, and nothing outside the goal is consulted.
    if (const auto standing = available.find(goal)) {
        return available.evidence(*standing);
    }

    // Each side of a conjunction is a goal in its own right, and the premises
    // standing here are available to both.
    if (const auto* conjunction = std::get_if<kernel::And>(&goal.node)) {
        kernel::ProofTerm left = shaped_evidence(*conjunction->left, shaping, binders);
        kernel::ProofTerm right = shaped_evidence(*conjunction->right, shaping, binders);
        return kernel::ProofTerm::conjunction_introduction(std::move(left), std::move(right));
    }

    // A disjunctive goal is established by one of its sides. Which one is not
    // something this candidate can know, so it introduces the side it was shaped
    // for and leaves the decision to the kernel.
    if (const auto* disjunction = std::get_if<kernel::Or>(&goal.node)) {
        const kernel::Proposition& side = shaping.prefer_right ? *disjunction->right : *disjunction->left;
        return kernel::ProofTerm::disjunction_introduction(shaped_evidence(side, shaping, binders),
                                                           shaping.prefer_right);
    }

    // A disjunctive premise is used by proving the goal again under each of its
    // sides. Nothing here resolves the disjunction: both branches are built, and
    // each side is supposed only inside its own branch.
    for (std::size_t index = 0; index < available.size(); ++index) {
        const kernel::Proposition& proposition = available[index];
        const auto* disjunction = std::get_if<kernel::Or>(&proposition.node);
        if (disjunction == nullptr || std::ranges::contains(shaping.split, proposition)) {
            continue;
        }
        shaping.split.push_back(proposition);
        const auto under = [&](const kernel::Proposition& side) {
            shaping.supposed.push_back(Supposed{side, binders});
            kernel::ProofTerm body = shaped_evidence(goal, shaping, binders);
            shaping.supposed.pop_back();
            return kernel::ProofTerm::implication_introduction(side, std::move(body));
        };
        kernel::ProofTerm left = under(*disjunction->left);
        kernel::ProofTerm right = under(*disjunction->right);
        shaping.split.pop_back();
        return kernel::ProofTerm::disjunction_elimination(proposition, available.evidence(index), std::move(left),
                                                          std::move(right));
    }

    for (std::size_t index = skip; index < available.size(); ++index) {
        const auto* equality = std::get_if<kernel::Eq>(&available[index].node);
        if (equality == nullptr) {
            continue;
        }
        std::optional<kernel::Proposition> motive = rewrite_context(goal, equality->lhs);
        if (motive.has_value()) {
            const auto rewritten = kernel::instantiate(*motive, equality->rhs);
            return kernel::ProofTerm::equality_elimination(equality->type, equality->lhs, equality->rhs,
                                                           std::move(*motive), available.evidence(index),
                                                           shaped_evidence(rewritten, shaping, binders, index + 1));
        }
        if (!(equality->type == kernel::Type{kernel::kBoolean})) {
            motive = rewrite_context(goal, equality->rhs);
            if (motive.has_value()) {
                auto symmetry = kernel::ProofTerm::equality_elimination(
                    equality->type, equality->lhs, equality->rhs,
                    kernel::Proposition::equality(equality->type, kernel::shift(equality->rhs, 1),
                                                  kernel::Term::variable(kernel::VarIndex{0})),
                    available.evidence(index), kernel::ProofTerm::reflexivity());
                const auto rewritten = kernel::instantiate(*motive, equality->lhs);
                return kernel::ProofTerm::equality_elimination(equality->type, equality->rhs, equality->lhs,
                                                               std::move(*motive), std::move(symmetry),
                                                               shaped_evidence(rewritten, shaping, binders, index + 1));
            }
        }
    }

    return by_reflexivity(goal, shaping);
}

// `skip` is how many of the available propositions have already been rewritten
// with on the way here. Each rewrite may only use one standing further out than
// the last, so the sequence of rewrites is finite.
//
// The quantifiers and implications a goal opens with are introduced in a loop
// rather than in a frame each: an obligation over an object tracked member by
// member opens with hundreds of them, and the kernel's depth limit, not the
// stack, is what decides how many are too many.
kernel::ProofTerm shaped_evidence(const kernel::Proposition& goal, Shaping& shaping, std::size_t binders,
                                  std::size_t skip) {
    if (shaping.stuck) {
        return kernel::ProofTerm::reflexivity();
    }
    std::vector<const kernel::Proposition*> opened;
    const std::size_t supposed_before = shaping.supposed.size();
    const kernel::Proposition* inner = &goal;
    while (true) {
        if (const auto* quantified = std::get_if<kernel::Forall>(&inner->node)) {
            opened.push_back(inner);
            inner = &*quantified->body;
            ++binders;
        } else if (const auto* implication = std::get_if<kernel::Implies>(&inner->node)) {
            opened.push_back(inner);
            shaping.supposed.push_back(Supposed{*implication->premise, binders});
            inner = &*implication->conclusion;
        } else {
            break;
        }
    }
    kernel::ProofTerm evidence = shaped_body(*inner, shaping, binders, opened.empty() ? skip : 0);
    shaping.supposed.erase(shaping.supposed.begin() + static_cast<std::ptrdiff_t>(supposed_before),
                           shaping.supposed.end());
    for (const kernel::Proposition* level : std::views::reverse(opened)) {
        if (const auto* quantified = std::get_if<kernel::Forall>(&level->node)) {
            evidence = kernel::ProofTerm::forall_introduction(quantified->binder, std::move(evidence));
        } else {
            evidence = kernel::ProofTerm::implication_introduction(*std::get<kernel::Implies>(level->node).premise,
                                                                   std::move(evidence));
        }
    }
    return evidence;
}

} // namespace

kernel::ProofTerm definitional_evidence(const kernel::Proposition& goal, bool prefer_right) {
    if (const auto* quantified = std::get_if<kernel::Forall>(&goal.node)) {
        return kernel::ProofTerm::forall_introduction(quantified->binder,
                                                      definitional_evidence(*quantified->body, prefer_right));
    }
    if (const auto* implication = std::get_if<kernel::Implies>(&goal.node)) {
        return kernel::ProofTerm::implication_introduction(
            *implication->premise, definitional_evidence(*implication->conclusion, prefer_right));
    }
    if (const auto* conjunction = std::get_if<kernel::And>(&goal.node)) {
        return kernel::ProofTerm::conjunction_introduction(definitional_evidence(*conjunction->left, prefer_right),
                                                           definitional_evidence(*conjunction->right, prefer_right));
    }
    if (const auto* disjunction = std::get_if<kernel::Or>(&goal.node)) {
        const kernel::Proposition& side = prefer_right ? *disjunction->right : *disjunction->left;
        return kernel::ProofTerm::disjunction_introduction(definitional_evidence(side, prefer_right), prefer_right);
    }
    return kernel::ProofTerm::reflexivity();
}

kernel::ProofTerm automatic_evidence(const kernel::Context& context, const kernel::Proposition& goal,
                                     bool prefer_right) {
    Shaping shaping{.context = context, .prefer_right = prefer_right};
    return shaped_evidence(goal, shaping, 0);
}

Verdict Verdict::proven(const kernel::Context& context, const kernel::Acceptance& acceptance,
                        const Obligation& obligation, std::vector<TrustedPremise> premises) {
    // Even a tautology declared trusted remains an assumption. Its
    // independent proof can discharge a different, ordinary obligation.
    if (obligation.trusted)
        return unresolved("an explicit assumption cannot receive a proof verdict");
    if (obligation.refusal)
        return unresolved("the evidence written for this obligation was refused");
    if (!acceptance.has_proposition()) {
        return {Status::Unresolved, "the kernel acceptance has no live proposition"};
    }
    if (!acceptance.matches_context(context)) {
        return {Status::Unresolved, "the kernel acceptance belongs to another context revision"};
    }
    // The acceptance must be for this obligation's goal, under exactly the
    // premises the verdict will name. Holding an acceptance for some other
    // proposition establishes nothing about this one, and one under premises
    // the verdict does not name would report fewer assumptions than it rests on.
    if (!(acceptance.proposition() == relative_to(premises, obligation.goal))) {
        return {Status::Unresolved, "the kernel accepted a different proposition than this obligation states"};
    }
    return {Status::Proven, {}, std::move(premises)};
}

std::optional<vir::LawId> explicit_assumption(const Obligation& declaration) noexcept {
    if (!declaration.trusted || declaration.origin != Origin::LawProposition || declaration.subject.empty() ||
        declaration.proof || declaration.written_in || declaration.evidence || declaration.refusal ||
        !declaration.assumptions.empty() || !declaration.uses.empty())
        return std::nullopt;
    return declaration.law;
}

Verdict Verdict::trusted(const Obligation& declaration) {
    if (!explicit_assumption(declaration))
        return unresolved("only an explicit trusted law with no proof or proof dependencies can be assumed");
    const auto& location = declaration.range.begin;
    return {Status::Trusted, location.file + ":" + std::to_string(location.line)};
}

Verdict Verdict::unresolved(std::string reason) {
    return {Status::Unresolved, std::move(reason)};
}

} // namespace cppl::obligations
