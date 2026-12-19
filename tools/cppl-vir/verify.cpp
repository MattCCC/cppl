#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/portable.hpp"
#include "cppl/artifact/replay_inventory.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/record.hpp"
#include "cppl/json/json.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/generate.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/readable.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/vir/archive.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "decode.hpp"
#include "wire.hpp"

#include <cstddef>
#include <expected>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::interchange {
namespace {

using json::Array;
using json::Object;
using json::Value;
namespace o = obligations;

Value report(bool success, Array diagnostics) {
    return Object{{"format", "cppl-vir-result-1"},
                  {"success", success},
                  {"scope", "submitted-vir-only"},
                  {"sourceCorrespondence", "UNVERIFIED"},
                  {"kernel", std::string(kernel::kKernelVersion)},
                  {"core", std::string(kernel::kFormalCoreVersion)},
                  {"verifier", verifier_digest()},
                  {"diagnostics", std::move(diagnostics)}};
}

Array messages(const diagnostics::Engine& engine) {
    Array entries;
    for (const auto& issue : engine.diagnostics()) {
        Array notes;
        for (const auto& note : issue.notes)
            notes.emplace_back(Object{{"message", note.message}, {"at", location(note.location)}});
        entries.emplace_back(Object{{"severity", diagnostics::describe(issue.severity)},
                                    {"code", "VIR002"},
                                    {"category", diagnostics::describe(issue.category)},
                                    {"message", issue.message},
                                    {"at", location(issue.location)},
                                    {"notes", std::move(notes)}});
    }
    return entries;
}

Array premises(const std::vector<o::TrustedPremise>& trusted) {
    Array out;
    for (const auto& assumption : trusted)
        out.emplace_back(Object{{"name", assumption.name},
                                {"id", assumption.identity.digest.to_hex()},
                                {"direct", assumption.direct},
                                {"at", location(assumption.location)}});
    return out;
}

std::string statement(const o::Program& program, const o::Obligation& obligation) {
    auto question = artifact::portable_question(program.context, obligation.goal);
    if (!question)
        throw json::Error("cannot identify the statement's dependencies");
    return source::hash_bytes(*question).to_hex();
}

// Accept the ordinary compiler's evidence for a standalone collection of Laws.
// Recheck it in its own context before transporting anything. The reported
// subject selects a candidate only. bind_proofs checks the fresh VIR goal.
std::map<std::string, std::string> original_proofs(const std::string& text, const Submission& submission) {
    const auto document = artifact::read_evidence(text);
    if (!document || !document->definitions.empty() || document->obligations.empty() ||
        document->obligations.size() != submission.module.laws.size())
        throw json::Error("expected one standalone evidence entry per Law");
    const auto checked = artifact::recheck(*document);
    detail::require(checked.passed(), "compiler evidence failed recheck");
    const auto prefix = detail::field(submission.document, "module").as_string() + "/";
    std::map<std::string, std::string> proofs;
    for (const auto& entry : document->obligations) {
        if (!entry.proof || !entry.premises.empty() || entry.origin != o::describe(o::Origin::LawProposition))
            throw json::Error("expected closed Law evidence");
        const auto subject = entry.subject.starts_with(prefix) ? entry.subject : prefix + entry.subject;
        const auto question = artifact::portable_question(checked.context, entry.goal);
        if (!question)
            throw json::Error("unavailable evidence dependencies");
        auto encoded = artifact::write_portable(
            checked.context, entry.goal,
            artifact::PortableEvidence{source::hash_bytes(*question).to_hex(), "law", subject, {}, {}, *entry.proof});
        if (!encoded || !proofs.emplace(subject, std::move(*encoded)).second)
            throw json::Error("unportable or duplicate compiler evidence");
    }
    return proofs;
}

// An explicit application first needs evidence of the universal Law.
// The ordinary proof lowerer requests a closed proposition and checks the
// candidate before specializing it. A matching name alone grants nothing.
// bind_proofs independently checks the entire provider inventory afterwards.
o::CaseAutomation instance_evidence(const Submission& submission, automation::SearchCache* cache) {
    if (submission.module.proofs.empty())
        return {};
    return [&submission, cache](const kernel::Context& context,
                                const kernel::Proposition& goal) -> std::optional<kernel::ProofTerm> {
        const auto question = artifact::portable_question(context, goal);
        if (!question)
            return std::nullopt;
        const auto identity = source::hash_bytes(*question).to_hex();
        std::optional<kernel::ProofTerm> candidate;
        for (const auto& name : submission.instances) {
            const auto& proofs = submission.dependencies.at(name.substr(0, name.find('/'))).proofs;
            const auto found = proofs.find(name);
            if (found == proofs.end())
                continue;
            auto evidence = artifact::read_portable(found->second, context, goal);
            if (!evidence || evidence->subject != name || evidence->id != identity || evidence->origin != "law" ||
                !evidence->strategy.empty() || !evidence->premises.empty())
                continue;
            if (candidate)
                throw json::Error("ambiguous imported Law instances");
            candidate = std::move(evidence->proof);
        }
        // The lowerer also asks for the closed statement of a local Law
        // named by a written step. It must be proved before that step can
        // use it. Every package proof is still mandatory in bind_proofs.
        if (!candidate) {
            if (auto local = automation::propose(context, goal, cache))
                candidate = std::move(local->proof);
        }
        return candidate;
    };
}

// Pin every offered proof to a generated provider judgment, then to every
// independently generated consumer judgment. Do not let search repair a bad
// import. Only closed proofs are portable in this profile.
std::optional<Error> bind_proofs(const Submission& submission, o::Program& program,
                                 const std::map<std::string, std::string>& originals) {
    std::map<std::string, const std::string*> proofs;
    for (const auto& [id, text] : originals)
        proofs.emplace(id, &text);
    for (const auto& [name, dependency] : submission.dependencies) {
        for (const auto& [id, text] : dependency.proofs) {
            if (!id.starts_with(name + "/") || !proofs.emplace(id, &text).second)
                return Error{"misattributed or duplicate proof"};
        }
    }
    std::size_t providers = 0;
    std::size_t consumers = 0;
    for (const auto& obligation : program.obligations) {
        if (obligation.origin != o::Origin::LawProposition || !obligation.law)
            continue;
        const auto& id = obligation.subject;
        const auto use = submission.reuse.find(id);
        const bool imported = !originals.empty() || submission.dependencies.contains(id.substr(0, id.find('/')));
        if (!imported && use == submission.reuse.end())
            continue;
        const auto& source = imported ? id : use->second;
        const auto found = proofs.find(source);
        if (found == proofs.end())
            return Error{"missing portable proof for " + source, obligation.range.begin};
        auto evidence = artifact::read_portable(*found->second, program.context, obligation.goal);
        if (!evidence || evidence->subject != source || evidence->id != statement(program, obligation) ||
            evidence->origin != "law" || !evidence->strategy.empty() || !evidence->premises.empty() ||
            !kernel::check(program.context, obligation.goal, evidence->proof, kernel::CoreLimits{}))
            return Error{"incompatible or rejected portable proof for " + source, obligation.range.begin};
        program.recorded_laws.push_back({*obligation.law, "portable " + source, {}, std::move(evidence->proof)});
        if (imported) {
            ++providers;
            // A re-export carries its own proof and names its provider.
            // Validate that edge independently against the same fresh goal.
            if (use != submission.reuse.end()) {
                const auto prior = proofs.find(use->second);
                if (prior == proofs.end() || !artifact::read_portable(*prior->second, program.context, obligation.goal))
                    return Error{"incompatible re-export for " + id, obligation.range.begin};
                ++consumers;
            }
        } else
            ++consumers;
    }
    if (providers != proofs.size() || consumers != submission.reuse.size())
        return Error{"portable evidence inventory mismatch"};
    return std::nullopt;
}

Output package(const Submission& submission, const o::Program& program, const artifact::EvidenceDocument& checked,
               const std::optional<std::string>& evidence) {
    Object proofs;
    std::size_t size = 0;
    const auto prefix = detail::field(submission.document, "module").as_string() + "/";
    for (std::size_t index = 0; index < program.obligations.size(); ++index) {
        const auto& obligation = program.obligations.at(index);
        if (obligation.origin != o::Origin::LawProposition || !obligation.subject.starts_with(prefix))
            continue;
        const auto& entry = checked.obligations.at(index);
        if (!entry.proof || !entry.premises.empty())
            return refusal({"cannot export an assumption or relative proof", obligation.range.begin});
        auto encoded = artifact::write_portable(
            program.context, obligation.goal,
            artifact::PortableEvidence{
                statement(program, obligation), "law", obligation.subject, {}, {}, *entry.proof});
        if (!encoded || encoded->size() > package_limit - size)
            return refusal({"law evidence exceeds the portable format", obligation.range.begin});
        size += encoded->size();
        proofs.emplace_back(obligation.subject, std::move(*encoded));
    }
    Value object = Object{{"format", "cppl-vir-package-1"},
                          {"kernel", checked.kernel},
                          {"core", checked.core},
                          {"verifier", verifier_digest()},
                          {"document", submission.document},
                          {"inputEvidence", evidence ? Value{source::hash_bytes(*evidence).to_hex()} : Value{}},
                          {"proofs", std::move(proofs)}};
    object.set("digest", fingerprint(object));
    auto text = detail::canonical(object).dump();
    if (text.size() >= package_limit)
        return refusal({"package exceeds transport bound"});
    return {true, std::move(text)};
}

Array judgments(const o::Program& program, const std::vector<o::ObligationResult>& results, bool publish) {
    Array list;
    for (const auto& result : results) {
        const auto& obligation = result.obligation;
        const auto readable =
            o::readable(program.context, obligation.goal, obligation.binder_names, program.observations);
        Array facts;
        for (const auto& fact : readable.assumptions)
            facts.emplace_back(fact);
        Array binders;
        for (const auto& binder : readable.binders)
            binders.emplace_back(Array{binder.name, binder.type});
        Value counterexample;
        const auto& search = result.search;
        if (search && search->assignments) {
            Array model;
            for (const auto& assignment : *search->assignments)
                model.emplace_back(
                    Object{{"name", assignment.name}, {"type", assignment.type}, {"value", assignment.value}});
            counterexample = std::move(model);
        }
        // A failed module never publishes partial proof results.
        const auto status = publish || result.verdict.is_trusted() ? result.verdict.status() : o::Status::Unresolved;
        list.emplace_back(Object{{"name", obligation.subject},
                                 {"id", obligation.id.digest.to_hex()},
                                 {"statement", statement(program, obligation)},
                                 {"origin", o::describe(obligation.origin)},
                                 {"at", location(obligation.range.begin)},
                                 {"status", o::describe(status)},
                                 {"strategy", result.strategy},
                                 {"goal", readable.claim},
                                 {"binders", std::move(binders)},
                                 {"facts", std::move(facts)},
                                 {"assumptions", premises(result.verdict.premises())},
                                 {"reason", result.verdict.reason()},
                                 {"counterexample", std::move(counterexample)}});
    }
    return list;
}

Array providers(const Submission& submission) {
    Array list;
    for (const auto& [name, dependency] : submission.dependencies) {
        list.emplace_back(Object{{"module", name},
                                 {"frontend", detail::field(dependency.document, "frontend")},
                                 {"packageDigest", dependency.digest},
                                 {"moduleDigest", fingerprint(dependency.document)},
                                 {"inputEvidence", dependency.input_evidence}});
    }
    return list;
}

Array claims(const o::TrustClosure& closure, const Submission& submission) {
    Array list;
    for (const auto& claim : closure.claims) {
        Array dependencies;
        for (const auto& use : claim.uses)
            dependencies.emplace_back(use.name);
        if (const auto from = submission.reuse.find(claim.subject); from != submission.reuse.end())
            dependencies.emplace_back(from->second);
        const auto* declaration = submission.explicit_obligations.contains(claim.subject) ? "obligation"
                                  : claim.kind == o::ClaimKind::Contract                  ? "function"
                                                                                          : "law";
        list.emplace_back(Object{{"name", claim.subject},
                                 {"declarationKind", declaration},
                                 {"kind", o::describe(claim.kind)},
                                 {"at", location(claim.location)},
                                 {"id", claim.identity.digest.to_hex()},
                                 {"status", "PROVEN"},
                                 {"total", claim.total},
                                 {"vacuous", claim.vacuous},
                                 {"floatingEnvironment", o::rests_on_floating_environment(claim)},
                                 {"assumptions", premises(claim.premises)},
                                 {"dependencies", std::move(dependencies)}});
    }
    return list;
}

} // namespace

Output refusal(const Error& error) {
    auto result = report(false, {Object{{"severity", "error"},
                                        {"code", "VIR001"},
                                        {"category", "VIR"},
                                        {"message", error.message},
                                        {"at", location(error.location)},
                                        {"notes", Array{}}}});
    return {false, result.dump()};
}

Output verify(const Submission& submission, Mode mode, const std::optional<std::string>& evidence,
              automation::SearchCache* cache) {
    if (mode == Mode::Pack) {
        if (!submission.foreign.empty())
            return refusal({"pack requires a provider without foreign declarations"});
        for (const auto& entry : detail::field(submission.document, "declarations").as_array()) {
            const auto& kind = detail::field(entry, "kind").as_string();
            if (kind != "law" && kind != "function")
                return refusal({"only laws and defined functions may be exported"});
        }
    }
    std::map<std::string, std::string> originals;
    if (evidence && mode != Mode::Bind) {
        if (mode != Mode::Pack || !submission.module.functions.empty() || !submission.dependencies.empty())
            return refusal({"compiler evidence requires a Law-only provider"});
        originals = original_proofs(*evidence, submission);
    }
    diagnostics::Engine engine;
    const auto& module = submission.module;
    std::map<std::string, vir::LawId> symbols;
    for (const auto& law : module.laws)
        if (!symbols.emplace(law.name, law.id).second)
            return refusal({"duplicate resolved Law identity"});
    auto program = o::generate_from_vir(module, {symbols}, engine, {}, instance_evidence(submission, cache));
    if (engine.has_errors())
        return {false, report(false, messages(engine)).dump()};
    if (program.proofs.size() != module.proofs.size() || program.contracts.size() != module.functions.size())
        return refusal({"incomplete declaration coverage"});
    if (auto problem = bind_proofs(submission, program, originals))
        return refusal(*problem);

    std::vector<std::optional<kernel::ProofTerm>> accepted;
    const auto results = automation::verify(program, engine, nullptr, &accepted, cache);
    Value output = report(!engine.has_errors(), messages(engine));
    output.set("module", detail::field(submission.document, "module"));
    output.set("frontend", detail::field(submission.document, "frontend"));
    output.set("digest", fingerprint(submission.document));
    const auto vir_digest = vir::module_digest(module);
    if (!vir_digest)
        return refusal({vir_digest.error()});
    output.set("virDigest", vir_digest->to_hex());
    output.set("semantics", semantics());
    output.set("imports", detail::field(submission.document, "imports"));
    output.set("providers", providers(submission));
    output.set("capabilities", detail::field(submission.document, "capabilities"));
    output.set("unsupported", detail::field(submission.document, "unsupported"));
    output.set("foreign", submission.foreign);
    if (engine.has_errors()) {
        output.set("obligations", judgments(program, results, false));
        return {false, output.dump()};
    }

    auto recorded = driver::detail::record_evidence(program, results, std::move(accepted));
    if (!recorded)
        return refusal({recorded.error()});
    const auto replay = driver::detail::recheck_recorded_evidence(*recorded);
    if (!replay)
        return refusal({replay.error()});
    const auto inventory = driver::detail::record_replay_inventory(program, results);
    if (!inventory || artifact::replay_inventory(*recorded) != *inventory)
        return refusal({"claim inventory mismatch"});
    const auto closure = o::close_trust(program, results);
    if (!closure.faults.empty())
        return refusal({closure.faults.front()});
    if (closure.claims.size() + closure.assumptions.size() != module.laws.size() + module.functions.size())
        return refusal({"missing verified claim or assumption"});
    if (mode == Mode::Pack)
        return package(submission, program, *recorded, evidence);
    if (mode == Mode::Evidence || mode == Mode::Bind) {
        const auto text = artifact::write_evidence(*recorded);
        if (mode == Mode::Bind && (!evidence || *evidence != text))
            return refusal({"evidence differs from the regenerated source proof"});
        auto parsed = artifact::read_evidence(text);
        if (!parsed || artifact::replay_inventory(*parsed) != *inventory ||
            !driver::detail::recheck_recorded_evidence(*parsed))
            return refusal({"serialized evidence failed independent recheck"});
        if (mode == Mode::Evidence)
            return {true, text};
    }
    output.set("claims", claims(closure, submission));
    output.set("assumptions", premises(closure.assumptions));
    output.set("obligations", judgments(program, results, true));
    return {true, output.dump()};
}

} // namespace cppl::interchange
