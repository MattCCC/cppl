#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/portable.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/json/json.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/source/digest.hpp"
#include "decode.hpp"
#include "wire.hpp"

#include <algorithm>
#include <cstddef>
#include <map>
#include <optional>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <utility>

namespace cppl::interchange {
namespace {
using detail::field;
using detail::require;
using json::Array;
using json::Object;
using json::Value;

// JSON supplies one proposition and its reachable definitions. Atoms
// cannot change the tree shape. Names are counted byte strings. The
// artifact reader and portable writer below decide grammar and identity.
void append_tree(std::string& out, const Value& node) {
    if (node.is_array()) {
        const auto& parts = node.as_array();
        require(!parts.empty() && parts.front().is_string(), "expected tagged kernel term");
        out += '(';
        bool first = true;
        for (const auto& part : parts) {
            if (!first)
                out += ' ';
            first = false;
            append_tree(out, part);
        }
        out += ')';
    } else if (node.is_string()) {
        const auto& atom = node.as_string();
        require(!atom.empty() &&
                    atom.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-_.") ==
                        std::string::npos,
                "invalid kernel atom");
        out += atom;
    } else {
        detail::fields(node, {"bytes"});
        const auto& name = field(node, "bytes").as_string();
        out += std::to_string(name.size()) + ":" + name;
    }
    require(out.size() <= package_limit, "kernel term exceeds budget");
}

std::string question_text(const Value& question) {
    if (question.is_string())
        return question.as_string();
    detail::fields(question, {"definitions", "proposition"});
    const auto counted = [](std::string_view text) {
        return std::to_string(text.size()) + ":" + std::string(text);
    };
    auto text = "(cppl-evidence " + std::to_string(artifact::kEvidenceVersion) + "\n(kernel " +
                counted(kernel::kKernelVersion) + ")\n(core " + counted(kernel::kFormalCoreVersion) + ")\n(definitions";
    for (const auto& definition : field(question, "definitions").as_array()) {
        require(definition.is_array(), "expected kernel definition");
        text += '\n';
        append_tree(text, definition);
    }
    text += ")\n(obligations\n(obligation 0: 0: 0: (at 0: 0 0) 0: ";
    require(field(question, "proposition").is_array(), "expected kernel proposition");
    append_tree(text, field(question, "proposition"));
    text += " (premises) (trusted))))\n";
    require(text.size() <= package_limit, "kernel question exceeds budget");
    return text;
}

void portable_text(std::string_view text) {
    require(!text.empty() && text.size() <= package_limit &&
                std::ranges::all_of(text, [](char c) { return c == '\n' || (c >= ' ' && c <= '~'); }),
            "expected bounded portable ASCII text");
}

struct Imports {
    std::map<std::string, const std::string*> proofs;
    std::map<std::string, std::string> used;

    std::optional<kernel::ProofTerm> candidate(const Value& by, const std::string& module,
                                               const kernel::Context& context, const kernel::Proposition& goal,
                                               const std::string& statement, automation::SearchCache* cache) {
        if (by.is_null()) {
            auto proposed = automation::propose(context, goal, cache);
            if (!proposed)
                return std::nullopt;
            return std::move(proposed->proof);
        }
        detail::fields(by, {"law", "digest"});
        const auto& law = field(by, "law").as_string();
        const auto slash = law.find('/');
        require(slash != std::string::npos && detail::identifier(law.substr(0, slash)) != module &&
                    !detail::identifier(law.substr(slash + 1)).empty(),
                "expected a qualified external Law");
        const auto& pin = field(by, "digest").as_string();
        const auto found = proofs.find(pin);
        require(found != proofs.end(), "missing or stale portable proof");
        const auto [prior, fresh] = used.emplace(law, pin);
        require(fresh || prior->second == pin, "ambiguous portable Law");
        auto imported = artifact::read_portable(*found->second, context, goal);
        require(imported && imported->origin == "law" && imported->subject == law && imported->id == statement &&
                    imported->premises.empty() && imported->strategy.empty(),
                "portable proof does not match the requested closed Law");
        return std::move(imported->proof);
    }
};
} // namespace

// Recover questions only. Evidence supplied to this command is never used as
// an assumption or a candidate by a later invocation of prove-goals.
Output export_goals(const std::string& module, std::string_view bytes) {
    auto input = artifact::read_evidence(bytes);
    require(input && !input->obligations.empty() && input->obligations.size() <= 64, "expected bounded Law evidence");
    const auto checked = artifact::recheck(*input);
    require(checked.passed(), "Law evidence failed kernel replay");
    Array goals;
    const auto prefix = module + "/";
    std::set<std::string> names;
    std::size_t remaining = package_limit;
    for (const auto& entry : input->obligations) {
        const bool portable = entry.origin == "law";
        require((entry.origin == "law proposition" || portable) && entry.proof && entry.premises.empty(),
                "only closed Law propositions can be projected");
        const auto name =
            detail::identifier(entry.subject.starts_with(prefix) ? entry.subject.substr(prefix.size()) : entry.subject);
        require(names.insert(name).second, "duplicate Law name");
        Value at =
            Array{entry.location.file, std::to_string(entry.location.line), std::to_string(entry.location.column)};
        auto question = artifact::portable_question(checked.context, entry.goal);
        if (!question || question->size() > remaining)
            return refusal({"unavailable or excessive portable definitions"});
        if (portable) {
            require(input->obligations.size() == 1 && entry.subject == prefix + name &&
                        entry.id == source::hash_bytes(*question).to_hex() && entry.strategy.empty() &&
                        entry.location.file.empty() && entry.location.line == 0 && entry.location.column == 0 &&
                        artifact::read_portable(bytes, checked.context, entry.goal).has_value(),
                    "expected an exact portable Law and its original namespace");
            // Portable evidence erases display coordinates. Point at the
            // submitted artifact itself, never a guessed source position.
            at = Array{"evidence://sha256/" + source::hash_bytes(bytes).to_hex(), "1", "1"};
        }
        static_cast<void>(detail::position(at));
        remaining -= question->size();
        portable_text(*question);
        goals.emplace_back(Object{{"name", name}, {"at", at}, {"question", std::move(*question)}, {"by", nullptr}});
    }
    const Value request = Object{{"format", "cppl-vir-goals-1"},
                                 {"verifier", verifier_digest()},
                                 {"module", module},
                                 {"frontend", "evidence"},
                                 {"goals", std::move(goals)}};
    auto text = request.dump();
    require(text.size() < package_limit, "portable question request too large");
    return {true, std::move(text)};
}

Output prove_goals(const Value& request, std::span<const std::string> proofs, automation::SearchCache* cache) {
    detail::fields(request, {"format", "verifier", "module", "frontend", "goals"});
    require(field(request, "format").as_string() == "cppl-vir-goals-1" &&
                field(request, "verifier").as_string() == verifier_digest(),
            "incompatible goal profile");
    const auto module = detail::identifier(field(request, "module"));
    const auto frontend = detail::identifier(field(request, "frontend"));
    const auto& goals = field(request, "goals").as_array();
    require(!goals.empty() && goals.size() <= 64, "expected one to 64 kernel goals");
    Imports imports;
    for (const auto& proof : proofs)
        require(imports.proofs.emplace(source::hash_bytes(proof).to_hex(), &proof).second, "duplicate proof pin");

    std::set<std::string> names;
    Array answers;
    std::size_t remaining = package_limit * dependency_limit;
    for (const auto& entry : goals) {
        detail::fields(entry, {"name", "at", "question", "by"});
        const auto name = module + "/" + detail::identifier(field(entry, "name"));
        const auto at = detail::position(field(entry, "at"));
        require(names.insert(name).second, "duplicate goal name");
        const auto text = question_text(field(entry, "question"));
        auto document = artifact::read_evidence(text);
        require(document && document->obligations.size() == 1, "expected one canonical kernel question");
        auto& pending = document->obligations.front();
        require(!pending.proof && pending.premises.empty(), "a question cannot contain evidence or premises");
        // The portable question writer uses an empty subject and a no-proof
        // marker. Recheck validates formation via P -> P. No assumption from
        // this check enters the kernel context or the proof search.
        pending.subject = name;
        const auto formation = artifact::recheck(*document);
        require(formation.passed() && artifact::portable_question(formation.context, pending.goal) == text,
                "ill-typed or noncanonical kernel question");
        const auto identity = source::hash_bytes(text).to_hex();
        const auto& by = field(entry, "by");
        auto proof = imports.candidate(by, module, formation.context, pending.goal, identity, cache);
        if (!proof)
            return refusal({"UNRESOLVED kernel goal " + name, at});
        auto encoded =
            artifact::write_portable(formation.context, pending.goal,
                                     artifact::PortableEvidence{identity, "law", name, {}, {}, std::move(*proof)});
        if (!encoded || encoded->size() > remaining)
            return refusal({"unavailable or excessive portable evidence", at});
        portable_text(*encoded);
        remaining -= encoded->size();
        auto replay = artifact::read_evidence(*encoded);
        if (!replay || replay->obligations.size() != 1 || !replay->obligations.front().proof ||
            !replay->obligations.front().premises.empty())
            return refusal({"invalid portable evidence", at});
        const auto accepted = artifact::recheck(*replay);
        if (!accepted.passed() ||
            artifact::portable_question(accepted.context, replay->obligations.front().goal) != text)
            return refusal({"kernel rejected portable proof", at});
        answers.emplace_back(Object{{"name", name},
                                    {"at", location(at)},
                                    {"by", by},
                                    {"statement", identity},
                                    {"status", "PROVEN"},
                                    {"assumptions", Array{}},
                                    {"digest", source::hash_bytes(*encoded).to_hex()},
                                    {"proof", std::move(*encoded)}});
    }
    require(imports.used.size() == imports.proofs.size(), "unused portable evidence");
    const Value result = Object{{"format", "cppl-vir-proven-goals-1"},
                                {"scope", "submitted-propositions-only"},
                                {"sourceCorrespondence", "UNVERIFIED"},
                                {"success", true},
                                {"module", module},
                                {"frontend", frontend},
                                {"verifier", verifier_digest()},
                                {"request", fingerprint(request)},
                                {"goals", std::move(answers)}};
    return {true, result.dump()};
}
} // namespace cppl::interchange
