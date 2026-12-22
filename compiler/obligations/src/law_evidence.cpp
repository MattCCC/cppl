#include "law_evidence.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/interface.hpp"
#include "cppl/artifact/portable.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/generate.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/replay_observation.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "generate_detail.hpp"

#include <algorithm>
#include <cstdint>
#include <iterator>
#include <map>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail::generation {

namespace {

using Offered = std::multimap<std::string, const ImportedLaw*>;

// Evidence read for one law, and the interface that recorded it.
struct RecordedCandidate {
    const ImportedLaw* from = nullptr;
    artifact::PortableEvidence evidence;
};

// `evidence` as it rests on this unit's own trusted laws, or the name its unit
// gave one this unit does not state. A premise is matched by what it states,
// compared as the kernel compares it: its name only chooses between two trusted
// laws of this unit stating the same.
std::optional<RecordedLaw> rest_here(const std::vector<const Obligation*>& trusted, const Obligation& law,
                                     artifact::PortableEvidence evidence, std::string& unstated) {
    if (!law.law) {
        return std::nullopt;
    }
    RecordedLaw recorded;
    recorded.law = *law.law;
    std::vector<vir::LawId> own;
    std::map<vir::LawId, TrustedPremise> premises;
    own.reserve(evidence.premises.size());
    for (const artifact::EvidencePremise& premise : evidence.premises) {
        const Obligation* same = nullptr;
        for (const Obligation* candidate : trusted) {
            if (candidate->goal == premise.proposition && (same == nullptr || candidate->subject == premise.name)) {
                same = candidate;
            }
        }
        if (same == nullptr || !same->law) {
            unstated = premise.name;
            return std::nullopt;
        }
        own.push_back(*same->law);
        // Keep the original argument order for the proof, with one entry
        // per local declaration in the reported premise list.
        premises.emplace(*same->law,
                         TrustedPremise{*same->law, same->subject, same->id, same->range.begin, same->goal, true});
    }
    for (auto& [identity, premise] : premises) {
        recorded.assumptions.push_back(std::move(premise));
    }
    recorded.term = std::move(evidence.proof);
    if (std::ranges::equal(own, recorded.assumptions, {}, {}, &TrustedPremise::law)) {
        return recorded;
    }

    // The proof supposes its premises as its own unit declares them. Discharge
    // each by this unit's supposition of the same law, beneath all of those.
    kernel::Proposition current = law.goal;
    for (const artifact::EvidencePremise& premise : std::views::reverse(evidence.premises)) {
        current = kernel::Proposition::implication(premise.proposition, std::move(current));
    }
    for (const vir::LawId id : own) {
        const auto found = std::ranges::find(recorded.assumptions, id, &TrustedPremise::law);
        if (found == recorded.assumptions.end()) {
            return std::nullopt;
        }
        const auto inner = static_cast<std::uint32_t>(std::distance(found, recorded.assumptions.end()) - 1);
        kernel::Proposition conclusion = *std::get<kernel::Implies>(current.node).conclusion;
        recorded.term =
            kernel::ProofTerm::implication_elimination(std::move(current), std::move(recorded.term),
                                                       kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{inner}));
        current = std::move(conclusion);
    }
    for (const TrustedPremise& premise : std::views::reverse(recorded.assumptions)) {
        recorded.term = kernel::ProofTerm::implication_introduction(premise.proposition, std::move(recorded.term));
    }
    return recorded;
}

// The evidence `offered` holds for `law`, resting on the fewest trusted laws
// first, so that a law is proven relative to one only where nothing recorded
// proves it without.
std::vector<RecordedCandidate> candidates_for(const Program& program, const Obligation& law, const Offered& offered) {
    std::vector<RecordedCandidate> candidates;
    const std::optional<source::Digest> statement = stated_identity(program.context, law.goal);
    if (!statement.has_value()) {
        return candidates;
    }
    const std::string identity = statement->to_hex();
    const auto [first, last] = offered.equal_range(identity);
    for (auto found = first; found != last; ++found) {
        const artifact::LawRecord& record = found->second->record;
        auto evidence = artifact::read_portable(record.evidence, program.context, law.goal);
        // Evidence that says it is of something else is none.
        if (evidence.has_value() && evidence->id == identity && evidence->origin == kLawOrigin &&
            evidence->subject == record.name && evidence->strategy.empty()) {
            candidates.push_back(RecordedCandidate{found->second, std::move(*evidence)});
        }
    }
    std::ranges::stable_sort(candidates, {},
                             [](const RecordedCandidate& candidate) { return candidate.evidence.premises.size(); });
    return candidates;
}

// Whether some statement of `proof` names `law` as its evidence.
bool names_law(const vir::Proof& proof, vir::LawId law) {
    return std::ranges::any_of(evidence_named_in(proof.steps), [law](const NamedEvidence& evidence) {
        const auto* named = std::get_if<vir::LawRef>(&evidence.reference->node);
        return named != nullptr && named->law == law;
    });
}

void collect_evidence(const std::vector<vir::ProofStep>& steps, std::vector<NamedEvidence>& found) {
    for (const vir::ProofStep& step : steps) {
        if (const auto* used = std::get_if<vir::ExactStep>(&step.node)) {
            found.push_back(NamedEvidence{&step, &used->evidence});
        } else if (const auto* applied = std::get_if<vir::ApplyStep>(&step.node)) {
            found.push_back(NamedEvidence{&step, &applied->evidence});
        } else if (const auto* rewritten = std::get_if<vir::RewriteStep>(&step.node)) {
            found.push_back(NamedEvidence{&step, &rewritten->evidence});
        } else if (const auto* refuted = std::get_if<vir::ContradictionStep>(&step.node)) {
            found.push_back(NamedEvidence{&step, &refuted->evidence});
        } else if (const auto* product = std::get_if<vir::ProductStep>(&step.node)) {
            collect_evidence(product->steps, found);
        } else if (const auto* cases = std::get_if<vir::CasesStep>(&step.node)) {
            for (const vir::CaseArm& arm : cases->arms) {
                collect_evidence(arm.steps, found);
            }
        } else if (const auto* induction = std::get_if<vir::InductionStep>(&step.node)) {
            collect_evidence(induction->zero, found);
            collect_evidence(induction->successor, found);
        } else if (const auto* let = std::get_if<vir::LetStep>(&step.node)) {
            if (let->evidence.has_value()) {
                found.push_back(NamedEvidence{&step, &*let->evidence});
            }
            collect_evidence(let->body, found);
        }
    }
}

} // namespace

std::optional<source::Digest> stated_identity(const kernel::Context& context, const kernel::Proposition& goal) {
    const std::optional<std::string> question = artifact::portable_question(context, goal);
    return question.has_value() ? std::optional(source::hash_bytes(*question)) : std::nullopt;
}

void take_recorded_laws(const vir::Module& module, const Imports& imports, const CaseAutomation& automation,
                        Program& program) {
    if (imports.laws.empty()) {
        return;
    }
    Offered offered;
    for (const ImportedLaw& law : imports.laws) {
        offered.emplace(law.record.statement.to_hex(), &law);
    }
    std::vector<const Obligation*> trusted;
    for (const Obligation& obligation : program.obligations) {
        if (obligation.trusted && obligation.origin == Origin::LawProposition && obligation.law.has_value()) {
            trusted.push_back(&obligation);
        }
    }

    for (Obligation& law : program.obligations) {
        if (law.trusted || law.origin != Origin::LawProposition || !law.law.has_value() ||
            program.proof_refused(*law.law) || std::ranges::contains(module.proofs, law.law, &vir::Proof::law)) {
            continue;
        }
        std::vector<RecordedCandidate> candidates = candidates_for(program, law, offered);
        // What this unit proves on its own rests on nothing another recorded.
        if (candidates.empty() || scoped_evidence(program.context, law.goal, {}, {}, &automation).has_value()) {
            continue;
        }
        std::vector<std::string> unstated;
        bool taken = false;
        for (RecordedCandidate& candidate : candidates) {
            const std::string origin = artifact::displayed(candidate.from->origin);
            std::string premise;
            std::optional<RecordedLaw> recorded = rest_here(trusted, law, std::move(candidate.evidence), premise);
            if (!recorded.has_value()) {
                unstated.push_back("the proof recorded in '" + origin + "' rests on trusted law '" +
                                   artifact::displayed(premise) +
                                   "', which this unit does not state as it was assumed there (SPEC.md TRUSTED-002)");
                continue;
            }
            const auto goal = relative_to(recorded->assumptions, law.goal);
            const bool accepted =
                kernel::check(program.context, goal, recorded->term, kernel::CoreLimits{}).has_value();
#ifdef CPPL_CAPTURE_REPLAY
            observe_auxiliary_check("recorded law admission", program.context, goal, recorded->term, law.range.begin,
                                    accepted);
#endif
            if (!accepted) {
                continue;
            }
            recorded->source = "evidence recorded in '" + origin + "'";
            program.recorded_laws.push_back(std::move(*recorded));
            taken = true;
            break;
        }
        if (!taken) {
            std::ranges::move(unstated, std::back_inserter(law.explanation));
        }
    }
}

const vir::Proof* awaited_proof(const vir::Proof& by, const vir::Reference& step,
                                const std::vector<const vir::Proof*>& pending) {
    const auto found = std::ranges::find_if(pending, [&by, &step](const vir::Proof* other) {
        if (const auto* proof = std::get_if<vir::ProofRef>(&step.node))
            return other->id == proof->proof;
        const auto* law = std::get_if<vir::LawRef>(&step.node);
        return law != nullptr && other != &by && other->law == law->law && !names_law(*other, law->law);
    });
    return found == pending.end() ? nullptr : *found;
}

LawStanding establish_law(const Obligation& stated, const vir::Proof& by, const vir::Module& module,
                          const std::vector<const vir::Proof*>& pending, const Program& program,
                          const CaseAutomation& automation, EstablishedLaws& laws) {
    if (!stated.law) {
        return LawStanding::Unproven;
    }
    const vir::LawId law = *stated.law;
    if (laws.contains(law)) {
        return LawStanding::Established;
    }
    const ProofUse use{stated.subject, stated.range.begin, true};
    if (const WrittenProof* proof = program.proof_for(law)) {
        laws.emplace(law, EstablishedLaw{proof->goal, proof->assumptions, proof->term, use});
        return LawStanding::Established;
    }
    // One that names the law itself cannot be what closes it, so `by` does not
    // wait for it: were none other written, the two would wait for each other.
    if (awaited_proof(by, vir::Reference{vir::LawRef{law}, stated.subject}, pending) != nullptr) {
        return LawStanding::Awaited;
    }
    if (program.proof_refused(law) || std::ranges::contains(module.proofs, stated.law, &vir::Proof::law)) {
        return LawStanding::Unproven;
    }
    if (const RecordedLaw* recorded = program.recorded_law(stated)) {
        laws.emplace(law, EstablishedLaw{stated.goal, recorded->assumptions, recorded->term, use});
        return LawStanding::Established;
    }
    // The law is this unit's to prove, by the search that proves it when it is
    // verified. What that finds is checked by the kernel here, and again as part
    // of the proof that uses it.
    if (std::optional<kernel::ProofTerm> found = scoped_evidence(program.context, stated.goal, {}, {}, &automation)) {
        laws.emplace(law, EstablishedLaw{stated.goal, {}, std::move(*found), use});
        return LawStanding::Established;
    }
    return LawStanding::Unproven;
}

std::vector<NamedEvidence> evidence_named_in(const std::vector<vir::ProofStep>& steps) {
    std::vector<NamedEvidence> found;
    collect_evidence(steps, found);
    return found;
}

} // namespace cppl::obligations::detail::generation
