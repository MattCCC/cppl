#include "cppl/automation/evidence.hpp"

#include "arithmetic.hpp"
#include "arithmetic_prover.hpp"
#include "composition.hpp"
#include "counterexample.hpp"
#include "cppl/automation/search_cache.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/readable.hpp"
#include "cppl/obligations/status.hpp"
#include "refuter.hpp"
#include "selections.hpp"
#include "witnesses.hpp"

#ifdef CPPL_CAPTURE_REPLAY
#include "cppl/obligations/replay_capture.hpp"
#endif

#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

constexpr std::string_view kRewriting = "premise-and-definitional-equality";
constexpr std::string_view kArithmetic = "linear-arithmetic";
constexpr std::string_view kRewritingArithmetic = "rewriting-and-linear-arithmetic";
constexpr std::string_view kBitvectors = "bitvector-decision";
constexpr std::string_view kSmt = "smt-integer";

// Premises a diagnostic writes out, at most.
constexpr std::size_t kMaxAssumptions = 12;

// What the kernel says of a candidate.
kernel::CheckResult tried(const kernel::Context& context, const kernel::Proposition& goal,
                          const kernel::ProofTerm& proof) {
    return kernel::check(context, goal, proof, kernel::CoreLimits{});
}

// The cache supplies no authority. Only this fresh check can accompany
// the candidate into composition, just as on a successful search.
bool check_recalled(const kernel::Context& context, const kernel::Proposition& goal, Evidence& candidate) {
    auto checked = tried(context, goal, candidate.proof);
    if (!checked) {
        return false;
    }
    candidate.acceptance.emplace(std::move(*checked));
    return true;
}

// `proof` as evidence for `goal` where the kernel accepts it.
std::optional<Evidence> accepted(const kernel::Context& context, const kernel::Proposition& goal,
                                 kernel::ProofTerm proof, std::string_view strategy) {
    kernel::CheckResult checked = tried(context, goal, proof);
    if (!checked) {
        return std::nullopt;
    }
    return Evidence{std::move(proof), std::string(strategy), std::move(*checked)};
}

// Whether `goal` concludes, under its quantifiers, premises and conjunctions,
// with a disjunction, the one shape whose candidates differ by the side they
// introduce.
bool concludes_with_disjunction(const kernel::Proposition& goal) {
    if (const auto* quantified = std::get_if<kernel::Forall>(&goal.node)) {
        return concludes_with_disjunction(*quantified->body);
    }
    if (const auto* implication = std::get_if<kernel::Implies>(&goal.node)) {
        return concludes_with_disjunction(*implication->conclusion);
    }
    if (const auto* conjunction = std::get_if<kernel::And>(&goal.node)) {
        return concludes_with_disjunction(*conjunction->left) || concludes_with_disjunction(*conjunction->right);
    }
    return std::holds_alternative<kernel::Or>(goal.node);
}

// SPEC: EXISTS-003. What a failed witness search tried, for the diagnostic of
// the refused goal: the binder's type, the literal values among the
// candidates, how many other terms the goal and its premises named, and the
// bounds of the search. It proves nothing either way.
std::string witness_note(const Refuter::WitnessesTried& tried) {
    const std::string type = obligations::display_collections(kernel::describe(tried.binder));
    const std::string bounds = " (a search tries at most " + std::to_string(kMaxWitnessCandidates) +
                               " candidates for one existential and " + std::to_string(detail::kMaxWitnessAttempts) +
                               " in all)";
    // A nested search may have spent the entire budget before this
    // existential was visited, even when its domain has closed terms.
    const auto limit = [&] {
        return "the search limit left " + std::to_string(tried.untried) +
               (tried.untried == 1 ? " candidate untried" : " candidates untried");
    };
    if (tried.candidates.empty()) {
        if (tried.untried != 0)
            return limit() + " for a witness of type " + type + bounds;
        return "no witness of type " + type +
               " was tried: the kernel calculus has no closed term of it and no term of it is in scope" + bounds;
    }
    std::string values;
    std::size_t named = 0;
    for (const kernel::Term& candidate : tried.candidates) {
        const auto* literal = std::get_if<kernel::Literal>(&candidate.node);
        if (literal == nullptr) {
            ++named;
            continue;
        }
        values += (values.empty() ? "" : ", ") + kernel::describe(literal->value);
    }
    std::string text =
        "no witness of type " + type + " was found among " + std::to_string(tried.candidates.size()) + " candidates: ";
    if (!values.empty()) {
        text += "the values " + values + (named == 0 ? "" : " and ");
    }
    if (named != 0) {
        text += std::to_string(named) + (named == 1 ? " term" : " terms") + " the goal and its premises name";
    }
    if (tried.untried != 0)
        text += ", and " + limit();
    return text + bounds;
}

// The strategies after the first, in their fixed order: the first candidate the
// kernel accepts, or nothing.
std::optional<Evidence> search(const kernel::Context& context, const kernel::Proposition& goal,
                               const kernel::ProofTerm& rewritten, Refuter& refuter) {
    // A disjunctive goal holds by one of its sides, and which one is not decided
    // here: the candidate for each side is offered in turn and the kernel accepts
    // at most the ones that hold. A goal without a disjunction has one candidate.
    if (auto found = accepted(context, goal, rewritten, kRewriting)) {
        return found;
    }
    if (concludes_with_disjunction(goal)) {
        if (auto found = accepted(context, goal, obligations::definitional_evidence(goal, true), kRewriting)) {
            return found;
        }
        if (auto found = accepted(context, goal, obligations::automatic_evidence(context, goal, true), kRewriting)) {
            return found;
        }
    }
    // Then, where neither closed the goal, again directed as `decided_first`
    // says (arithmetic.hpp), the selections the premises decide taken cases
    // on first, so that a proof found as before is found exactly as before.
    if (auto proof = observation_evidence(refuter, goal)) {
        if (auto found = accepted(context, goal, std::move(*proof), kRewritingArithmetic))
            return found;
    }
    for (const bool decided_first : {false, true}) {
        if (decided_first && !concludes_with_selection(goal)) {
            break;
        }
        for (const bool rewriting : {false, true}) {
            if (refuter.given_up()) {
                return std::nullopt;
            }
            if (auto arithmetic = arithmetic_evidence(refuter, goal, rewriting, decided_first)) {
                if (auto found = accepted(context, goal, std::move(*arithmetic),
                                          rewriting ? kRewritingArithmetic : kArithmetic)) {
                    return found;
                }
            }
        }
    }
    if (!refuter.given_up()) {
        if (auto words = bitvector_evidence(refuter, goal)) {
            if (auto found = accepted(context, goal, std::move(*words), kBitvectors))
                return found;
        }
    }
    if (auto induction = inductive_evidence(refuter, goal)) {
        return accepted(context, goal, std::move(*induction), "automatic-induction");
    }
    if (auto candidate = smt_evidence(refuter, goal))
        return accepted(context, goal, std::move(*candidate), kSmt);
    return std::nullopt;
}

} // namespace

bool recallable(std::string_view strategy) {
    return strategy == kRewriting || strategy == kArithmetic || strategy == kRewritingArithmetic ||
           strategy == kBitvectors || strategy == kSmt || strategy == "automatic-induction" ||
           strategy == "automatic-unsigned-induction";
}

// Strategies are tried in a fixed order and each candidate is put to the
// kernel. Trying one proves nothing: only the kernel's acceptance, obtained
// again when the obligation is verified, does.
std::optional<Evidence> propose(const kernel::Context& context, const kernel::Proposition& goal, SearchCache* cache,
                                Effort effort) {
    if (auto definitional =
            accepted(context, goal, obligations::definitional_evidence(goal), "definitional-equality")) {
        return definitional;
    }
    // The first strategy costs one check, so a cache is asked only for a goal
    // it does not close. What the cache recalls is checked like any candidate,
    // for this goal under this context; refused, it is searched for anew.
    if (cache != nullptr) {
        if (std::optional<Evidence> recalled = cache->recall(context, goal)) {
            const bool holds = recallable(recalled->strategy) && check_recalled(context, goal, *recalled);
            cache->recalled(context, goal, holds);
            if (holds) {
                return recalled;
            }
        }
    }
    kernel::ProofTerm rewritten = obligations::automatic_evidence(context, goal);
    Refuter refuter(context, effort.refutations);
    if (std::optional<Evidence> found = search(context, goal, rewritten, refuter)) {
        if (cache != nullptr) {
            cache->remember(context, goal, *found);
        }
        return found;
    }
    // No candidate holds. The premise-rewriting one is returned so that the
    // kernel's reason for refusing it is what the diagnostic reports, with
    // the witnesses an existential was tried at.
    Evidence refused{std::move(rewritten), std::string(kRewriting)};
    if (const auto& tried = refuter.witnesses()) {
        refused.notes.push_back(witness_note(*tried));
    }
    return refused;
}

std::vector<obligations::ObligationResult> verify(const obligations::Program& program, diagnostics::Engine& engine,
                                                  std::size_t* transitions,
                                                  std::vector<std::optional<kernel::ProofTerm>>* accepted,
                                                  SearchCache* cache) {
    std::vector<obligations::ObligationResult> results;
    results.reserve(program.obligations.size());
    if (accepted != nullptr) {
        accepted->assign(program.obligations.size(), std::nullopt);
    }
#ifdef CPPL_CAPTURE_REPLAY
    obligations::ReplayCapture replay_capture(program.context, program.obligations);
    Composition composition(program, cache, &replay_capture);
#else
    Composition composition(program, cache);
#endif

    for (std::size_t index = 0; index < program.obligations.size(); ++index) {
        const obligations::Obligation& obligation = program.obligations[index];
        // Evidence the author wrote is the evidence submitted. A written proof
        // that the kernel refuses is a failure of that proof; it never falls
        // back to a strategy that might close the goal another way.
        const obligations::WrittenProof* written = program.proof_for(obligation);
        // Nor does evidence another unit recorded for a law, which was taken
        // only because nothing this unit has proves it.
        const obligations::RecordedLaw* recorded_law = written == nullptr ? program.recorded_law(obligation) : nullptr;

        // An explicit assumption is not proved and never looks for evidence
        // (SPEC.md 27). It is recorded as TRUSTED so the trust report can name
        // it. Writing a proof for one is a contradiction in the declaration:
        // the author asked both to assume it and to prove it.
        if (obligation.trusted) {
            if (written != nullptr) {
                diagnostics::Diagnostic diagnostic;
                diagnostic.severity = diagnostics::Severity::Error;
                diagnostic.category = diagnostics::Category::UnsupportedSemantics;
                diagnostic.location = written->range.begin;
                diagnostic.message = "law '" + obligation.subject +
                                     "' is declared trusted, so it is assumed and a "
                                     "written proof for it has nothing to discharge";
                diagnostic.notes.push_back(
                    {"remove 'trusted' to prove it, or remove the proof to assume it", obligation.range.begin});
                engine.report(std::move(diagnostic));
                results.push_back(obligations::ObligationResult{
                    obligation, obligations::Verdict::unresolved("a trusted law has no obligation to discharge"), {}});
#ifdef CPPL_CAPTURE_REPLAY
                replay_capture.no_candidate(obligation);
#endif
                continue;
            }
            auto verdict = obligations::Verdict::trusted(obligation);
            if (!verdict.is_trusted()) {
                diagnostics::Diagnostic diagnostic;
                diagnostic.location = obligation.range.begin;
                diagnostic.message = "invalid trusted declaration '" + obligation.subject + "': " + verdict.reason();
                engine.report(std::move(diagnostic));
                results.push_back({obligation, std::move(verdict), {}});
#ifdef CPPL_CAPTURE_REPLAY
                replay_capture.no_candidate(obligation);
#endif
                continue;
            }
            results.push_back({obligation, std::move(verdict), "explicit trusted assumption"});
#ifdef CPPL_CAPTURE_REPLAY
            replay_capture.trusted(obligation);
#endif
            continue;
        }

        // A law whose written proof was refused stays open. The reason was
        // reported where the proof was refused, and the compiler does not go
        // looking for evidence the author did not ask for.
        if (written == nullptr && program.proof_refused(obligation)) {
            results.push_back(obligations::ObligationResult{
                obligation, obligations::Verdict::unresolved("the proof written for this law was refused"), {}});
#ifdef CPPL_CAPTURE_REPLAY
            replay_capture.no_candidate(obligation);
#endif
            continue;
        }

        // Likewise a claim whose written contradiction could not be given
        // evidence: it was reported where that was found, and it is not proven
        // some other way (SPEC.md CASE-005, CASE-015).
        if (obligation.refusal.has_value()) {
            results.push_back(
                obligations::ObligationResult{obligation, obligations::Verdict::unresolved(*obligation.refusal), {}});
#ifdef CPPL_CAPTURE_REPLAY
            replay_capture.no_candidate(obligation);
#endif
            continue;
        }

        std::optional<Evidence> evidence;
        std::string failure = "no strategy in this implementation produced candidate evidence";
        if (composition.owns(index)) {
            // A condition of a verified body, which is proposed evidence only once
            // the contracts it supposes are established. One that carries
            // written evidence - a runtime path claimed not to occur - is offered
            // exactly that evidence and nothing else.
            auto proposed = composition.propose(index);
            if (proposed) {
                evidence = std::move(*proposed);
            } else {
                failure = proposed.error();
            }
        } else if (obligation.evidence.has_value()) {
            // A claim made inside a written proof - an omitted case - carries the
            // evidence its author wrote. Like a written proof, it is submitted as
            // it is and never replaced by a strategy: an impossibility is only
            // ever what the author's contradiction establishes (SPEC.md CASE-005,
            // CASE-015).
            std::string source = obligation.schema.empty() ? "written contradiction" : "typed Law reduction";
            if (!obligation.schema_origin.empty())
                source = "typed Law imported from " + obligation.schema_origin;
            evidence = Evidence{*obligation.evidence, std::move(source)};
        } else if (written != nullptr) {
            evidence = Evidence{written->term, "written proof '" + written->name + "'"};
        } else if (recorded_law != nullptr) {
            evidence = Evidence{recorded_law->term, recorded_law->source};
        } else if (obligation.origin == obligations::Origin::OmittedCase ||
                   obligation.origin == obligations::Origin::ImpossiblePath) {
            // A claim that a context cannot occur with no written evidence. The
            // facts it rests on may well be contradictory, but that is for the
            // author's contradiction to show, never for a strategy to find.
            failure = "an impossibility is established only by the contradiction written for it";
        } else {
            evidence = propose(program.context, obligation.goal, cache);
        }

        // Written and recorded evidence may rest on trusted laws. It is checked
        // relative to exactly those, and the verdict names them (SPEC.md
        // TRUSTED-002); no strategy ever supposes one.
        static const std::vector<obligations::TrustedPremise> outright;
        const std::vector<obligations::TrustedPremise>& premises = obligation.evidence.has_value()
                                                                       ? obligation.assumptions
                                                                   : written != nullptr      ? written->assumptions
                                                                   : recorded_law != nullptr ? recorded_law->assumptions
                                                                                             : outright;

        obligations::Verdict verdict = obligations::Verdict::unresolved(failure);
        std::string strategy;
        std::string counterexample;
        std::optional<diagnostics::CounterexampleSearch> search;

#ifdef CPPL_CAPTURE_REPLAY
        if (!evidence.has_value())
            replay_capture.no_candidate(obligation);
#endif
        if (evidence.has_value()) {
            strategy = evidence->strategy;
            const kernel::CheckResult checked =
                kernel::check(program.context, obligations::relative_to(premises, obligation.goal), evidence->proof,
                              kernel::CoreLimits{});
#ifdef CPPL_CAPTURE_REPLAY
            replay_capture.candidate(obligation, premises, evidence->proof, checked.has_value());
#endif
            if (checked.has_value()) {
                verdict = obligations::Verdict::proven(program.context, *checked, obligation, premises);
                if (composition.owns(index)) {
                    auto recorded = composition.accept(index, evidence->proof, *checked);
                    if (!recorded) {
                        verdict = obligations::Verdict::unresolved(recorded.error());
                    }
                }
            } else {
                verdict = obligations::Verdict::unresolved(checked.error().detail);
            }
            if (accepted != nullptr && verdict.is_proven()) {
                (*accepted)[index] = std::move(evidence->proof);
            }
        }

        if (!verdict.is_proven()) {
            const source::SourceLocation& location = written != nullptr ? written->range.begin : obligation.range.begin;

            diagnostics::Diagnostic diagnostic;
            diagnostic.severity = diagnostics::Severity::Error;
            diagnostic.category =
                evidence.has_value() ? diagnostics::Category::KernelRejection : diagnostics::Category::ProofFailure;
            // A contract is not a law an author can write a proof for: it is
            // discharged from the function's own body or not at all. The two
            // impossibility claims share one mechanism but are reported under
            // their own names, never as each other (SPEC.md CASE-012, CASE-016).
            if (obligation.origin == obligations::Origin::OmittedCase) {
                diagnostic.message = "omitted " + obligation.subject + " is not shown to be impossible";
            } else if (obligation.origin == obligations::Origin::ImpossiblePath) {
                diagnostic.message = "runtime path '" + obligation.subject + "' is not shown to be unreachable";
            } else if (written != nullptr && program.law_body(written->law, written->range.begin)) {
                diagnostic.message = "the body of law '" + obligation.subject + "' does not establish it";
            } else if (written != nullptr) {
                diagnostic.message =
                    obligation.proof
                        ? "proof '" + written->name + "' does not establish its proposition"
                        : "proof '" + written->name + "' does not establish law '" + obligation.subject + "'";
            } else if (obligation.origin == obligations::Origin::FunctionContract) {
                diagnostic.message = "verified function '" + obligation.subject + "' does not satisfy its contract";
            } else if (obligation.origin == obligations::Origin::CallPrecondition) {
                diagnostic.message = "call-site precondition for '" + obligation.subject + "' is not proven";
            } else if (obligation.origin == obligations::Origin::ReturnPath) {
                diagnostic.message = "return path '" + obligation.subject + "' does not satisfy its contract";
            } else if (obligation.origin == obligations::Origin::LoopEntry) {
                diagnostic.message = "loop invariant '" + obligation.subject + "' does not hold on entry";
            } else if (obligation.origin == obligations::Origin::LoopPreservation) {
                diagnostic.message = "loop invariant '" + obligation.subject + "' is not preserved by an iteration";
            } else if (obligation.origin == obligations::Origin::LoopDescent) {
                diagnostic.message =
                    "loop measure '" + obligation.subject + "' is not shown to decrease on every iteration";
            } else if (obligation.origin == obligations::Origin::CallDescent) {
                diagnostic.message = "recursive call '" + obligation.subject +
                                     "' is not shown to be made at a smaller measure than its caller was entered with";
            } else if (obligation.origin == obligations::Origin::RefinementIntroduction) {
                // The value is what must satisfy the predicate; the refinement is
                // not something a proof can be written for.
                diagnostic.message = "this value is not shown to satisfy refinement type '" +
                                     obligation.subject.substr(obligation.subject.rfind(' ') + 1) + "'";
            } else if (obligation.origin == obligations::Origin::DefinedBehavior) {
                // The operation, what it owes and the types it owes it at are
                // the first line of the explanation (SPEC.md ARITH-012).
                diagnostic.message = "an operation in verified function '" + obligation.subject +
                                     "' is not shown to have defined behavior" +
                                     (obligation.explanation.empty() ? "" : ": " + obligation.explanation.front());
            } else if (obligation.origin == obligations::Origin::OverridePrecondition ||
                       obligation.origin == obligations::Origin::OverridePostcondition) {
                // What the override does not meet -- the precondition, the
                // measure or the postcondition of the function it overrides --
                // is the first line of the explanation (SPEC.md CONTRACT-014,
                // CLASS-021).
                diagnostic.message = "override '" + obligation.subject + "' " +
                                     (obligation.explanation.empty()
                                          ? std::string("does not meet the contract of the function it overrides")
                                          : obligation.explanation.front());
            } else {
                diagnostic.message = "law '" + obligation.subject + "' is not proven";
            }
            diagnostic.location = location;
            const bool headline = (obligation.origin == obligations::Origin::DefinedBehavior ||
                                   obligation.origin == obligations::Origin::OverridePrecondition ||
                                   obligation.origin == obligations::Origin::OverridePostcondition) &&
                                  !obligation.explanation.empty();
            for (std::size_t line = headline ? 1 : 0; line < obligation.explanation.size(); ++line) {
                diagnostic.notes.push_back(diagnostics::Note{obligation.explanation[line], location});
            }
            for (std::string& reason : obligations::lost_facts(obligation)) {
                diagnostic.notes.push_back(diagnostics::Note{std::move(reason), location});
            }
            auto& detail = diagnostic.proof.emplace(obligations::rejected_goal(
                program, obligation.id, obligations::describe(obligation.origin), obligation.subject, obligation.goal,
                obligation.binder_names, premises, verdict.reason()));
            diagnostic.notes.push_back(diagnostics::Note{"goal: " + detail.goal, location});
            // What was supposed last is what bears on the claim; `cppl explain`
            // writes out every premise.
            const std::size_t omitted =
                detail.assumptions.size() > kMaxAssumptions ? detail.assumptions.size() - kMaxAssumptions : 0;
            if (omitted != 0) {
                diagnostic.notes.push_back(diagnostics::Note{
                    "assuming: " + std::to_string(omitted) + " earlier facts, which 'cppl explain' lists", location});
            }
            for (std::size_t assumption = omitted; assumption < detail.assumptions.size(); ++assumption) {
                diagnostic.notes.push_back(diagnostics::Note{"assuming: " + detail.assumptions[assumption], location});
            }
            diagnostic.notes.push_back(diagnostics::Note{"to prove: " + detail.to_prove, location});
            // Values that make the goal false, when a bounded search finds
            // them. A diagnostic only: the verdict above is already decided,
            // and finding none establishes nothing (SPEC.md CEX-001, CEX-002).
            search.emplace();
            if (const std::optional<Counterexample> refuted = find_counterexample(
                    program.context, obligation.goal, obligation.binder_names, {}, program.observations)) {
                counterexample = describe(*refuted);
                search->closed_collections = refuted->closed;
                auto& values = search->assignments.emplace();
                for (const auto& assignment : refuted->assignments) {
                    values.push_back(
                        {assignment.name, kernel::describe(assignment.type), assignment.displayed_value()});
                }
                diagnostic.notes.push_back(diagnostics::Note{"counterexample: " + counterexample, location});
            }
            if (evidence.has_value()) {
                for (const std::string& note : evidence->notes) {
                    diagnostic.notes.push_back(diagnostics::Note{note, location});
                }
            }
            diagnostic.notes.push_back(
                diagnostics::Note{"the kernel did not accept the evidence: " + detail.reason, location});
            diagnostic.notes.push_back(diagnostics::Note{"obligation " + obligation.id.text() + ", status " +
                                                             obligations::describe(verdict.status()),
                                                         location});
            detail.search = search;
            engine.report(std::move(diagnostic));
        }

        results.push_back(obligations::ObligationResult{obligation, std::move(verdict), std::move(strategy),
                                                        std::move(counterexample), std::move(search)});
    }

    if (transitions != nullptr) {
        *transitions = composition.transitions();
    }
#ifdef CPPL_CAPTURE_REPLAY
    replay_capture.finish();
#endif
    return results;
}

} // namespace cppl::automation
