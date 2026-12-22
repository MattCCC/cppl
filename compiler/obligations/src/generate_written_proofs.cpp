#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/generate.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/proof_states.hpp"
#ifdef CPPL_CAPTURE_REPLAY
#include "cppl/obligations/replay_observation.hpp"
#endif
#include "cppl/obligations/status.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "generate_detail.hpp"
#include "law_evidence.hpp"
#include "lowering.hpp"
#include "walks.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <map>
#include <optional>
#include <ranges>
#include <set>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations {

using detail::generation::awaited_proof;
using detail::generation::Body;
using detail::generation::claimed_proposition;
using detail::generation::declared_as;
using detail::generation::discharge_path_claims;
using detail::generation::establish_law;
using detail::generation::EstablishedLaw;
using detail::generation::EstablishedLaws;
using detail::generation::evidence_named_in;
using detail::generation::identify;
using detail::generation::LawStanding;
using detail::generation::lower_proposition;
using detail::generation::lower_type;
using detail::generation::make_rewrite_context;
using detail::generation::NamedEvidence;
using detail::generation::owes_definedness;
using detail::generation::prove;
using detail::generation::quantify_over;
using detail::generation::ranged_types;
using detail::generation::report;
using detail::generation::take_recorded_laws;
using detail::generation::TermLowering;

using detail::collect_callees;
using detail::Failure;

// Lowers each written proof into a kernel proof term.
//
// A step is lowered only once the proof it names has been lowered, so the
// dependency graph is traversed in order and anything left over is circular.
// No step is admitted on the strength of what it is called: `exact` must offer
// the claimed proposition itself, and `apply` must offer a conclusion that
// proposition can accept. Both then go to the kernel like any other evidence.
void detail::generation::lower_proofs(const vir::Module& module, const GenerationInputs& inputs,
                                      const DefinitionMap& definitions, const Imports& imports, Program& program,
                                      diagnostics::Engine& engine, const CaseAutomation& automation,
                                      std::vector<ProofTrace>* traces) {
    program.refused_proofs.assign(inputs.laws_with_refused_proofs.begin(), inputs.laws_with_refused_proofs.end());
    take_recorded_laws(module, imports, automation, program);

    std::map<std::uint32_t, const Obligation*> goals;
    std::map<std::uint32_t, const Obligation*> direct_goals;
    for (const Obligation& obligation : program.obligations) {
        if (obligation.law.has_value()) {
            goals.emplace(obligation.law->value, &obligation);
        }
        if (obligation.proof)
            direct_goals.emplace(obligation.proof->value, &obligation);
    }

    // The proofs that have a goal to prove. One without was refused where it
    // is stated, so a proof naming it has no evidence and does not wait for it.
    std::set<std::uint32_t> stated;
    std::vector<const vir::Proof*> pending;
    for (const vir::Proof& proof : module.proofs) {
        if (proof.law ? goals.contains(proof.law->value) : direct_goals.contains(proof.id.value)) {
            stated.insert(proof.id.value);
            pending.push_back(&proof);
        }
    }

    EstablishedLaws laws;                         // the ordinary laws proofs name
    std::map<std::uint32_t, std::size_t> lowered; // proof id -> index in program.proofs
    std::set<std::uint32_t> refused;
    // The omitted cases admitted proofs established. They join the program's
    // obligations only after the loop, which holds pointers into that list.
    std::vector<Obligation> established_omissions;
    const std::vector<vir::Type> ranged = ranged_types(module);
    const auto partial = [&](const vir::Proof& proof) {
        if (!proof.law)
            return owes_definedness(program, definitions, proof.proposition, proof.parameters.size());
        const auto law = std::ranges::find(module.laws, *proof.law, &vir::Law::id);
        return law != module.laws.end() &&
               owes_definedness(program, definitions, law->proposition, law->parameters.size());
    };

    bool progress = true;
    while (progress) {
        progress = false;
        for (auto candidate = pending.begin(); candidate != pending.end();) {
            const vir::Proof& proof = **candidate;
            const Obligation& obligation = proof.law ? *goals.at(proof.law->value) : *direct_goals.at(proof.id.value);

            const auto refuse = [&] {
                refused.insert(proof.id.value);
                if (proof.law)
                    program.refused_proofs.push_back(*proof.law);
                candidate = pending.erase(candidate);
                progress = true;
            };

            // TRUSTED-005. Reject the conflicting proof before it can enter
            // the evidence graph. The declaration itself is still an explicit
            // assumption and must retain that status in the trust closure.
            if (obligation.trusted) {
                diagnostics::Diagnostic diagnostic;
                diagnostic.severity = diagnostics::Severity::Error;
                diagnostic.category = diagnostics::Category::UnsupportedSemantics;
                diagnostic.location = proof.range.begin;
                diagnostic.message = "proof '" + proof.name + "' targets trusted law '" + obligation.subject +
                                     "' and has nothing to discharge";
                diagnostic.notes.push_back(
                    {"remove 'trusted' to prove it, or remove the proof to assume it", obligation.range.begin});
                engine.report(std::move(diagnostic));
                refuse();
                continue;
            }

            // Evidence is built in dependency order: a statement's proof must
            // already have a term before this body can be lowered at all, which
            // is what keeps circular evidence from ever producing one.
            bool admitted = true;
            bool ready = true;
            // The trusted laws this proof rests on: those it names, and those
            // every proof it uses rests on. Keyed by law, so they are supposed
            // in declaration order whatever order they are met in.
            std::map<vir::LawId, TrustedPremise> premises;
            std::vector<ProofUse> uses;
            const auto rests_on = [&premises](const TrustedPremise& premise, bool direct) {
                auto [entry, added] = premises.emplace(premise.law, premise);
                entry->second.direct = added ? direct : entry->second.direct || direct;
            };
            const auto uses_evidence = [&uses](const ProofUse& use) {
                if (std::ranges::none_of(uses, [&use](const ProofUse& known) {
                        return known.name == use.name && known.law == use.law;
                    })) {
                    uses.push_back(use);
                }
            };
            for (const NamedEvidence& evidence : evidence_named_in(proof.steps)) {
                const vir::ProofStep& step = *evidence.step;
                const vir::Reference* reference = evidence.reference;
                if (const auto* trusted = std::get_if<vir::TrustedLawRef>(&reference->node)) {
                    // Only a law that is itself an explicit assumption may be
                    // one, and it is supposed as exactly the proposition it
                    // states (TRUST.md TCB-TRUST-009). Anything else named here
                    // would be reported as trust it is not, so it is refused.
                    const auto law = goals.find(trusted->law.value);
                    if (law == goals.end() || !law->second->trusted) {
                        report(engine, diagnostics::Category::ProofFailure, step.location,
                               "trusted law '" + reference->name + "' has no stated proposition, so " +
                                   declared_as(proof, program) + " has no evidence",
                               "the reason the law was not stated is reported above");
                        admitted = false;
                        break;
                    }
                    rests_on(TrustedPremise{trusted->law, law->second->subject, law->second->id,
                                            law->second->range.begin, law->second->goal},
                             true);
                    continue;
                }
                // An ordinary law is used for the evidence it has, resting on
                // what that rests on, and one without any is never used as if
                // it were established (SPEC.md LAW-002, PROOFSRC-005).
                if (const auto* ordinary = std::get_if<vir::LawRef>(&reference->node)) {
                    const auto law = goals.find(ordinary->law.value);
                    if (law == goals.end() || law->second->trusted) {
                        report(engine, diagnostics::Category::ProofFailure, step.location,
                               "law '" + reference->name + "' has no stated proposition, so " +
                                   declared_as(proof, program) + " has no evidence",
                               "the reason the law was not stated is reported above");
                        admitted = false;
                        break;
                    }
                    const LawStanding standing =
                        establish_law(*law->second, proof, module, pending, program, automation, laws);
                    if (standing == LawStanding::Awaited) {
                        ready = false;
                        break;
                    }
                    if (standing == LawStanding::Unproven) {
                        report(engine, diagnostics::Category::ProofFailure, step.location,
                               "law '" + reference->name + "' is not proven, so " + declared_as(proof, program) +
                                   " has no evidence",
                               proof.law == ordinary->law
                                   ? "nothing but this proof is for the law, and a proof never obtains an induction "
                                     "hypothesis by naming what it proves; 'induction' supplies one from its "
                                     "principle (SPEC.md 21.4)"
                                   : "stating a law establishes nothing; it is used only where a proof of it is "
                                     "admitted (SPEC.md LAW-002)");
                        admitted = false;
                        break;
                    }
                    const EstablishedLaw& used = laws.at(ordinary->law);
                    for (const TrustedPremise& premise : used.assumptions) {
                        rests_on(premise, false);
                    }
                    uses_evidence(used.use);
                    continue;
                }
                const auto* named = std::get_if<vir::ProofRef>(&reference->node);
                if (named == nullptr) {
                    continue; // a premise, which needs nothing built
                }
                // One refused here is named as it was declared. One with no goal
                // was refused where it is stated, or where its law is.
                if (const bool has_goal = stated.contains(named->proof.value);
                    !has_goal || refused.contains(named->proof.value)) {
                    report(engine, diagnostics::Category::ProofFailure, step.location,
                           (has_goal ? declared_as(*std::ranges::find(module.proofs, named->proof, &vir::Proof::id),
                                                   program)
                                     : "'" + reference->name + "'") +
                               " was not admitted, so " + declared_as(proof, program) + " has no evidence",
                           "the reason it was not admitted is reported above");
                    admitted = false;
                    break;
                }
                if (!lowered.contains(named->proof.value)) {
                    ready = false;
                    break;
                }
                const WrittenProof& used = program.proofs[lowered.at(named->proof.value)];
                for (const TrustedPremise& premise : used.assumptions) {
                    rests_on(premise, false);
                }
                uses_evidence(ProofUse{used.name, used.range.begin});
            }

            if (!admitted) {
                refuse();
                continue;
            }
            if (!ready) {
                ++candidate; // its evidence is not built yet
                continue;
            }

            const std::optional<kernel::Proposition> claimed =
                claimed_proposition(proof, obligation, program, definitions, engine);
            if (!claimed.has_value()) {
                refuse();
                continue;
            }

            std::vector<TrustedPremise> assumptions;
            assumptions.reserve(premises.size());
            for (auto& [law, premise] : premises) {
                assumptions.push_back(std::move(premise));
            }

            std::vector<Obligation> omissions;
            Body body{proof, program.context, program, definitions, program.proofs, lowered, {}, 0, 0};
            body.omissions = &omissions;
            body.trusted = &assumptions;
            body.laws = &laws;
            body.automation = &automation;
            body.ranged = &ranged;
            body.partial = partial(proof);
            body.module = &module;
            ProofTrace trace;
            if (traces != nullptr) {
                trace.name = proof.name;
                trace.proof = proof.id;
                trace.law = proof.law;
                trace.location = proof.range.begin;
                trace.discharges = !proof.law.has_value() || *claimed == obligation.goal;
                body.watched.trace = &trace;
                for (const vir::Parameter& parameter : proof.parameters) {
                    body.watched.names.push_back(parameter.name);
                }
            }
            const auto described = [&](bool accepted) {
                if (traces != nullptr) {
                    trace.accepted = accepted;
                    traces->push_back(std::move(trace));
                }
            };
            std::optional<kernel::ProofTerm> term = prove(body, *claimed, engine);
            // The proof is closed over the trusted laws it rests on, so what the
            // kernel checks is its claim relative to exactly those.
            if (term.has_value()) {
                for (const TrustedPremise& premise : std::views::reverse(assumptions)) {
                    term = kernel::ProofTerm::implication_introduction(premise.proposition, std::move(*term));
                }
            }

            if (term.has_value() && body.cursor < proof.steps.size()) {
                report(engine, diagnostics::Category::ProofFailure, proof.steps[body.cursor].location,
                       declared_as(proof, program) + " has already closed every goal it states",
                       "the statements before this one leave nothing to prove");
                term.reset();
            }
            if (!term.has_value()) {
                described(false);
                refuse();
                continue;
            }

            WrittenProof written;
            written.id = proof.id;
            written.name = proof.name;
            written.law = proof.law;
            written.goal = *claimed;
            written.closes_law = proof.law.has_value() && *claimed == obligation.goal;
            written.assumptions = std::move(assumptions);
            written.uses = std::move(uses);
            written.term = std::move(*term);
            written.range = proof.range;

            // A proof that discharges its law is submitted as that law's
            // evidence and is checked there. A proof of one instance has no
            // obligation of its own, so it is checked here: an author's claim
            // is never left standing without the kernel having seen it.
            if (!written.closes_law) {
                const kernel::CheckResult checked =
                    kernel::check(program.context, relative_to(written.assumptions, written.goal), written.term,
                                  kernel::CoreLimits{});
#ifdef CPPL_CAPTURE_REPLAY
                observe_written_check(program.context, written, checked.has_value());
#endif
                if (!checked.has_value()) {
                    diagnostics::Diagnostic diagnostic;
                    diagnostic.severity = diagnostics::Severity::Error;
                    diagnostic.category = diagnostics::Category::KernelRejection;
                    diagnostic.message = "proof '" + proof.name + "' does not establish what it claims";
                    diagnostic.location = proof.range.begin;
                    // A specific instance must never inherit the identity
                    // or parameter names of the general law.
                    const auto id = written.law ? detail::identify_goal(program.context, "proof:" + written.name,
                                                                        relative_to(written.assumptions, written.goal))
                                                : obligation.id;
                    std::vector<std::string> names;
                    names.reserve(proof.parameters.size());
                    for (const auto& parameter : proof.parameters)
                        names.push_back(parameter.name);
                    diagnostic.proof =
                        rejected_goal(program, id, written.law ? "law instance" : describe(obligation.origin),
                                      written.name, written.goal, names, written.assumptions, checked.error().detail);
                    diagnostic.notes.push_back(
                        diagnostics::Note{"claim: " + diagnostic.proof->goal, proof.range.begin});
                    diagnostic.notes.push_back(diagnostics::Note{
                        "the kernel did not accept the evidence: " + checked.error().detail, proof.range.begin});
                    engine.report(std::move(diagnostic));
                    described(false);
                    refuse();
                    continue;
                }
            }

            // Only the check just made says the kernel accepted it; the
            // evidence of a law is the law's obligation's to submit.
            described(!written.closes_law);
            lowered.emplace(proof.id.value, program.proofs.size());
            program.proofs.push_back(std::move(written));
            std::ranges::move(omissions, std::back_inserter(established_omissions));

            candidate = pending.erase(candidate);
            progress = true;
        }
    }

    // Each proof left waits for another one left, so following what each waits
    // for returns to one already met: that cycle is named at every proof on it
    // and behind it (SPEC.md PROOFSRC-007).
    const auto waits_for = [&pending](const vir::Proof& proof) -> const vir::Proof* {
        for (const NamedEvidence& evidence : evidence_named_in(proof.steps))
            if (const vir::Proof* awaited = awaited_proof(proof, *evidence.reference, pending))
                return awaited;
        return nullptr;
    };
    for (const vir::Proof* proof : pending) {
        std::vector<const vir::Proof*> path{proof};
        for (const vir::Proof* next = waits_for(*proof); next != nullptr && !std::ranges::contains(path, next);
             next = waits_for(*next))
            path.push_back(next);
        const vir::Proof* closing = waits_for(*path.back());
        const auto start = closing == nullptr ? path.end() : std::ranges::find(path, closing);
        std::string cycle;
        for (auto member = start; member != path.end(); ++member)
            cycle += declared_as(**member, program) + " uses ";
        if (start != path.end())
            cycle += declared_as(**start, program);
        const std::string waiting = declared_as(*proof, program);
        const std::string message = start == path.begin() || start == path.end()
                                        ? waiting + " depends on itself through the proofs it uses"
                                        : waiting + " depends on " + declared_as(**start, program) +
                                              ", which depends on itself through the proofs it uses";
        report(engine, diagnostics::Category::ProofFailure, proof->steps.front().location, message,
               (cycle.empty() ? std::string() : "the cycle: " + cycle + "; ") +
                   "circular evidence is not evidence: an induction hypothesis comes only from 'induction' and its "
                   "principle, never from a proof naming itself (SPEC.md 21.4)");
        if (proof->law)
            program.refused_proofs.push_back(*proof->law);
    }

    std::map<std::uint32_t, std::string> closed_by;
    for (const WrittenProof& written : program.proofs) {
        if (!written.closes_law || !written.law.has_value()) {
            continue;
        }
        const auto [owner, first] = closed_by.emplace(written.law->value, written.name);
        if (!first) {
            report(engine, diagnostics::Category::CpplSyntax, written.range.begin,
                   "law '" + goals.at(written.law->value)->subject + "' already has a proof",
                   "'" + owner->second +
                       "' establishes it; a law is discharged by exactly one "
                       "written proof, though others may prove instances of it");
        }
    }

    // Writing a proof for a law is taking responsibility for it. If none of the
    // proofs that name a law establishes the law itself, the law stays open:
    // the compiler does not quietly close with its own strategy a goal the
    // author has already said how to establish.
    std::set<std::uint32_t> reported;
    for (const vir::Proof& proof : module.proofs) {
        if (!proof.law || !goals.contains(proof.law->value) || closed_by.contains(proof.law->value)) {
            continue;
        }
        if (program.proof_refused(*proof.law) || !reported.insert(proof.law->value).second) {
            continue;
        }
        report(engine, diagnostics::Category::ProofFailure, proof.range.begin,
               "law '" + goals.at(proof.law->value)->subject +
                   "' is named by a written proof, but nothing establishes the law itself",
               "a proof of one instance does not discharge the law; write a proof that claims "
               "it at its own parameters");
        if (proof.law)
            program.refused_proofs.push_back(*proof.law);
    }

    // Last, because `goals` and `direct_goals` point into this list.
    std::ranges::move(established_omissions, std::back_inserter(program.obligations));
}

} // namespace cppl::obligations
