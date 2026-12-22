#include "law_evidence.hpp"

#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/interface.hpp"
#include "cppl/artifact/portable.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/generate.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/replay_observation.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/references.hpp"
#include "generate_detail.hpp"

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

namespace {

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

} // namespace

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
               "trusted law '" + law + "' is used by " + declared_as(body.proof, body.program) +
                   " but is not among its premises");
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
                   "law '" + reference.name + "' is used by " + declared_as(body.proof, body.program) +
                       " without evidence");
            return std::nullopt;
        }
        const EstablishedLaw& used = body.laws->at(law->law);
        return carried(used.term, used.assumptions, used.goal);
    }

    const auto source = body.built_index.find(std::get<vir::ProofRef>(reference.node).proof.value);
    const WrittenProof& used = body.built[source->second];
    return carried(used.term, used.assumptions, used.goal);
}

std::vector<const vir::Expr*> written_premises(const vir::Law& law) {
    std::vector<const vir::Expr*> clauses;
    if (!law.premise.has_value()) {
        return clauses;
    }
    const vir::Expr* rest = &*law.premise;
    while (const auto* joined = std::get_if<vir::Connective>(&rest->node)) {
        if (joined->kind != vir::Connective::Kind::Conjunction || joined->operands.size() != 2 ||
            !(rest->provenance == joined->operands[1].provenance)) {
            break;
        }
        clauses.push_back(&joined->operands[1]);
        rest = &joined->operands[0];
    }
    clauses.push_back(rest);
    std::ranges::reverse(clauses);
    return clauses;
}

namespace {

// Whether a proof written at `written` for `law` is the body of that Law: the
// two are one declaration, so the body stands where the Law is stated.
bool law_body(const Program& program, const std::optional<vir::LawId>& law, const source::SourceLocation& written) {
    if (!law.has_value() || !written.is_valid()) {
        return false;
    }
    const auto stated = std::ranges::find_if(program.obligations, [&law](const Obligation& obligation) {
        return obligation.origin == Origin::LawProposition && obligation.law == law;
    });
    return stated != program.obligations.end() && stated->range.begin == written;
}

// The Law a statement names as evidence: the one it names itself, or the one
// whose body it names. A proof of one instance of a Law states that instance,
// at arguments of its own, and is not the Law.
const vir::Law* named_law(const Body& body, const vir::Reference& evidence) {
    if (body.module == nullptr) {
        return nullptr;
    }
    std::optional<vir::LawId> law;
    if (const auto* ordinary = std::get_if<vir::LawRef>(&evidence.node)) {
        law = ordinary->law;
    } else if (const auto* trusted = std::get_if<vir::TrustedLawRef>(&evidence.node)) {
        law = trusted->law;
    } else if (const auto* proof = std::get_if<vir::ProofRef>(&evidence.node)) {
        const auto written = std::ranges::find(body.module->proofs, proof->proof, &vir::Proof::id);
        if (written != body.module->proofs.end() && law_body(body.program, written->law, written->range.begin)) {
            law = written->law;
        }
    }
    if (!law.has_value()) {
        return nullptr;
    }
    const auto stated = std::ranges::find(body.module->laws, *law, &vir::Law::id);
    return stated == body.module->laws.end() ? nullptr : &*stated;
}

// An `expects` clause as a statement owes it: what it states of the statement's
// arguments, and where its author wrote it.
struct WrittenPremise {
    kernel::Proposition stated;
    source::SourceLocation written;
};

// Each `expects` clause of the Law `evidence` names at `arguments`, in source
// order. The clause is lowered as the Law's premise was and stated of the
// arguments by the kernel's own substitution, the way the evidence itself is
// instantiated, so each is the conjunct the instantiated evidence supposes.
std::vector<WrittenPremise> premises_at(const Body& body, const vir::Reference& evidence,
                                        const std::vector<vir::Expr>& arguments, std::size_t depth) {
    const vir::Law* law = named_law(body, evidence);
    if (law == nullptr || !law->premise.has_value() || arguments.size() < law->parameters.size()) {
        return {};
    }
    std::vector<kernel::Type> binders;
    std::vector<kernel::Term> values;
    for (std::size_t position = 0; position < law->parameters.size(); ++position) {
        const std::optional<kernel::Type> binder = lower_type(law->parameters[position].type);
        TermLowering lowering(body.definitions, depth);
        std::expected<kernel::Term, Failure> value =
            lowering.specifying(body.program.guarded).lower(arguments[position]);
        if (!binder.has_value() || !value) {
            return {};
        }
        binders.push_back(*binder);
        values.push_back(std::move(*value));
    }
    std::vector<WrittenPremise> premises;
    for (const vir::Expr* clause : written_premises(*law)) {
        std::expected<kernel::Proposition, Failure> stated =
            lower_proposition(*clause, body.program, body.definitions, law->parameters.size());
        if (!stated) {
            return {};
        }
        kernel::Proposition instance = std::move(*stated);
        for (const kernel::Type& binder : std::views::reverse(binders)) {
            instance = kernel::Proposition::for_all(binder, std::move(instance));
        }
        for (const kernel::Term& value : values) {
            kernel::Proposition at = kernel::instantiate(*std::get<kernel::Forall>(instance.node).body, value);
            instance = std::move(at);
        }
        premises.push_back(WrittenPremise{std::move(instance), clause->provenance.range.begin});
    }
    return premises;
}

// What `premises` state together, as the Law they were written for supposes it:
// the conjunction of its clauses in source order (SPEC.md CONTRACT-024).
kernel::Proposition whole_premise(const std::vector<WrittenPremise>& premises) {
    kernel::Proposition whole = premises.front().stated;
    for (const WrittenPremise& further : premises | std::views::drop(1)) {
        whole = kernel::Proposition::conjunction(std::move(whole), further.stated);
    }
    return whole;
}

// Names where each of `premises` that `owed` holds of was written, in the words
// a call's unproven precondition is named with (contracts.hpp).
template <typename Owed>
void name_owed(const std::vector<WrittenPremise>& premises, const Owed& owed, std::vector<std::string>& notes) {
    for (const WrittenPremise& premise : premises) {
        if (premise.written.is_valid() && owed(premise.stated)) {
            notes.push_back("the precondition owed here is the clause written at " + source::describe(premise.written));
        }
    }
}

} // namespace

std::string declared_as(const vir::Proof& proof, const Program& program) {
    return (law_body(program, proof.law, proof.range.begin) ? "law '" : "proof '") + proof.name + "'";
}

std::string declared_as(const vir::Reference& evidence, const Program& program) {
    const auto* named = std::get_if<vir::ProofRef>(&evidence.node);
    if (named == nullptr) {
        return vir::describe(evidence);
    }
    const auto written = std::ranges::find(program.proofs, named->proof, &WrittenProof::id);
    return vir::describe(evidence,
                         written != program.proofs.end() && law_body(program, written->law, written->range.begin));
}

std::vector<std::string> with_owed(const Body& body, const vir::Reference& evidence,
                                   const std::vector<vir::Expr>& arguments,
                                   const std::optional<kernel::Proposition>& unproven, std::string note) {
    std::vector<std::string> notes{std::move(note)};
    if (!unproven.has_value()) {
        return notes;
    }
    const std::vector<WrittenPremise> premises = premises_at(body, evidence, arguments, body.depth);
    if (premises.empty() || !(whole_premise(premises) == *unproven)) {
        return notes;
    }
    // The search is asked for a diagnostic alone: what it answers is observed
    // by nothing and recorded nowhere.
    const std::vector<Standing> standing = standing_assumptions(body);
    const ScopedCheckObserver unrecorded = [](const kernel::Proposition&, const kernel::ProofTerm&, bool) {
    };
    name_owed(
        premises,
        [&](const kernel::Proposition& clause) {
            return premises.size() == 1 ||
                   !scoped_evidence(body.context, clause, body.binders, standing, body.automation, unrecorded)
                        .has_value();
        },
        notes);
    return notes;
}

std::vector<std::string> open_premise(const Body& body, const vir::ProofStep& step, const vir::Reference& evidence,
                                      const std::vector<vir::Expr>& arguments, const kernel::Proposition& premise) {
    std::vector<std::string> notes{"the statement at " + source::describe(step.location) + " applies " +
                                   declared_as(evidence, body.program) + ", which supposes it"};
    const std::vector<WrittenPremise> premises = premises_at(body, evidence, arguments, body.depth);
    if (premises.empty() || !(whole_premise(premises) == premise)) {
        return notes;
    }
    // `apply` leaves the premise to statements, so nothing is searched for: a
    // clause of several is named where no premise standing here states it.
    using Assumed = std::pair<std::uint32_t, kernel::Proposition>;
    name_owed(
        premises,
        [&](const kernel::Proposition& clause) {
            return premises.size() == 1 || !std::ranges::contains(body.assumptions, clause, &Assumed::second);
        },
        notes);
    return notes;
}

std::vector<std::string> unsupposed_preconditions(const Body& body, const vir::Reference& evidence,
                                                  const std::vector<vir::Expr>& arguments, std::size_t introduced,
                                                  const kernel::Proposition& stated, const kernel::Proposition& goal) {
    const std::vector<WrittenPremise> premises = premises_at(body, evidence, arguments, body.depth + introduced);
    if (premises.empty()) {
        return {};
    }
    // Only where the two differ in their premises alone: the evidence supposes
    // the Law's premise, and behind every premise concludes what the goal does.
    const kernel::Proposition whole = whole_premise(premises);
    bool supposes = false;
    const kernel::Proposition* offered = &stated;
    while (const auto* implication = std::get_if<kernel::Implies>(&offered->node)) {
        supposes = supposes || *implication->premise == whole;
        offered = &*implication->conclusion;
    }
    // `exact` takes evidence that states the goal, so a clause is owed where
    // neither a premise standing here nor one the goal supposes states it.
    std::vector<kernel::Proposition> supposed;
    for (const auto& standing : body.assumptions) {
        supposed.push_back(kernel::shift(standing.second, static_cast<std::uint32_t>(introduced)));
    }
    const kernel::Proposition* concluded = &goal;
    while (const auto* implication = std::get_if<kernel::Implies>(&concluded->node)) {
        supposed.push_back(*implication->premise);
        concluded = &*implication->conclusion;
    }
    std::vector<std::string> notes;
    if (supposes && *offered == *concluded) {
        name_owed(
            premises, [&](const kernel::Proposition& clause) { return !std::ranges::contains(supposed, clause); },
            notes);
    }
    return notes;
}

} // namespace cppl::obligations::detail::generation
