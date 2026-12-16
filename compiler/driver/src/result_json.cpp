#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/buffer_compile.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "explain.hpp"
#include "explain_states.hpp"
#include "report_json.hpp"

#include <cstddef>
#include <optional>
#include <ostream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// What `cppl check`, `prove` and `explain` report, as a JSON document for tools
// (docs/DEVELOPER_GUIDE.md, "Reading verification results as JSON"). It states
// the records the text states and nothing they do not.
namespace cppl::driver::detail {

namespace {

void strings(Writer& json, std::string_view key, const std::vector<std::string>& values) {
    json.key(key);
    json.begin_array();
    for (const std::string& value : values) {
        json.string(value);
    }
    json.end_array();
}

void counterexample(Writer& json, const std::optional<std::vector<diagnostics::Assignment>>& found) {
    json.key("counterexample");
    if (!found.has_value()) {
        json.null();
        return;
    }
    json.begin_array();
    for (const diagnostics::Assignment& assignment : *found) {
        json.begin_object();
        json.key("name");
        json.string(assignment.name);
        json.key("type");
        json.string(assignment.type);
        json.key("value");
        json.string(assignment.value);
        json.end_object();
    }
    json.end_array();
}

void diagnostic_entry(Writer& json, const diagnostics::Diagnostic& diagnostic) {
    json.begin_object();
    json.key("severity");
    json.string(diagnostics::describe(diagnostic.severity));
    json.key("category");
    json.string(diagnostics::describe(diagnostic.category));
    json.key("location");
    location(json, diagnostic.location);
    json.key("message");
    json.string(diagnostic.message);
    json.key("notes");
    json.begin_array();
    for (const diagnostics::Note& note : diagnostic.notes) {
        json.begin_object();
        json.key("message");
        json.string(note.message);
        json.key("location");
        location(json, note.location);
        json.end_object();
    }
    json.end_array();
    if (diagnostic.proof) {
        const diagnostics::ProofFailure& proof = *diagnostic.proof;
        json.key("obligation");
        json.string(proof.obligation);
        json.key("status");
        json.string(proof.status);
        json.key("reason");
        json.string(proof.reason);
        json.key("goal");
        json.string(proof.goal);
        counterexample(json, proof.counterexample);
    }
    json.end_object();
}

std::string_view spelled(obligations::ClaimKind kind) {
    switch (kind) {
        case obligations::ClaimKind::Law:
            return "law";
        case obligations::ClaimKind::Proof:
            return "proof";
        case obligations::ClaimKind::LawInstance:
            return "law_instance";
        case obligations::ClaimKind::Contract:
            return "contract";
        case obligations::ClaimKind::OmittedCase:
            return "omitted_case";
        case obligations::ClaimKind::ImpossiblePath:
            return "impossible_path";
    }
    return "unknown";
}

void claim_entry(Writer& json, const ClaimRecord& claim, const std::vector<ObligationRecord>& obligations) {
    const bool contract = claim.kind == obligations::ClaimKind::Contract;
    json.begin_object();
    json.key("kind");
    json.string(spelled(claim.kind));
    json.key("subject");
    json.string(claim.subject);
    json.key("location");
    location(json, claim.location);
    // Null for the contract an abstract function states for its overrides.
    json.key("status");
    optional_string(json, claim.status.has_value() ? obligations::describe(*claim.status) : std::string{});
    json.key("identity");
    optional_string(json, claim.identity);
    json.key("correctness");
    optional_string(json, !contract ? std::string{} : claim.partial ? "partial" : "total");
    json.key("vacuous");
    if (contract) {
        json.boolean(claim.vacuous);
    } else {
        json.null();
    }
    json.key("obligations");
    json.begin_array();
    for (const std::size_t index : claim.obligations) {
        json.string(report_identity(obligations[index]));
    }
    json.end_array();
    json.end_object();
}

void memory_assumption(Writer& json, const ObligationRecord& record) {
    json.key("used");
    json.boolean(false);
    json.key("capabilities");
    json.begin_array();
    for (const MemoryAccessRecord& access : record.memory_accesses) {
        json.begin_object();
        json.key("kind");
        json.string(access.kind);
        json.key("parameter");
        json.string(access.parameter);
        json.key("extent");
        optional_string(json, access.extent);
        json.key("location");
        location(json, access.location);
        json.end_object();
    }
    json.end_array();
}

void obligation_entry(Writer& json, const ObligationRecord& record, std::optional<std::size_t> claim, bool states) {
    json.begin_object();
    json.key("id");
    optional_string(json, record.id);
    json.key("memory_assumption_id");
    optional_string(json, record.memory_assumption_id);
    if (!record.memory_assumption_id.empty()) {
        memory_assumption(json, record);
    }
    json.key("claim");
    if (claim.has_value()) {
        json.number(*claim);
    } else {
        json.null();
    }
    json.key("origin");
    json.string(obligations::describe(record.origin));
    json.key("subject");
    json.string(record.subject);
    json.key("location");
    location(json, record.location);
    json.key("status");
    json.string(obligations::describe(record.status));
    json.key("strategy");
    optional_string(json, record.strategy);
    json.key("reason");
    optional_string(json, record.reason);
    json.key("binders");
    json.begin_array();
    for (const GoalBinder& binder : record.variables) {
        json.begin_object();
        json.key("name");
        json.string(binder.name);
        json.key("type");
        json.string(binder.type);
        json.end_object();
    }
    json.end_array();
    strings(json, "assumptions", record.assumptions);
    json.key("to_prove");
    optional_string(json, record.claim);
    counterexample(json, record.witness);
    strings(json, "hypotheses", record.hypotheses);
    json.key("goal");
    json.string(record.goal);
    json.key("conclusion");
    optional_string(json, record.conclusion);
    if (states) {
        json.key("proofs");
        write_proof_states(json, record.proofs);
    }
    strings(json, "context", record.explanation);
    strings(json, "trusted_laws", record.premises);
    strings(json, "library_models", record.models);
    strings(json, "unsafe_blocks", record.unsafe);
    strings(json, "runtime_validations", record.validations);
    json.key("default_floating_environment");
    json.boolean(record.floating_environment);
    json.key("imports");
    json.begin_array();
    for (const ImportedRecord& imported : record.imported) {
        json.begin_object();
        json.key("name");
        json.string(imported.name);
        json.key("origin");
        json.string(imported.origin);
        json.end_object();
    }
    json.end_array();
    json.end_object();
}

} // namespace

bool print_json(const Results& results, const diagnostics::Engine& engine, const Options& options, std::ostream& out) {
    Writer json;
    json.begin_object();
    json.key("schema");
    json.string("cppl-diagnostics-1");
    json.key("command");
    json.string(describe(options.command));
    json.key("complete");
    json.boolean(results.complete);
    json.key("diagnostics");
    json.begin_array();
    for (const diagnostics::Diagnostic& diagnostic : engine.diagnostics()) {
        diagnostic_entry(json, diagnostic);
    }
    json.end_array();
    json.key("claims");
    json.begin_array();
    for (const ClaimRecord& claim : results.claims) {
        claim_entry(json, claim, results.obligations);
    }
    json.end_array();

    const std::vector<std::optional<std::size_t>> claims = claim_of_each(results);
    bool found = options.obligation.empty();
    json.key("obligations");
    json.begin_array();
    for (std::size_t index = 0; index < results.obligations.size(); ++index) {
        const ObligationRecord& record = results.obligations[index];
        if (options.command == Command::Explain &&
            (options.obligation.empty() ? !unproven(record) : report_identity(record) != options.obligation)) {
            continue;
        }
        found = true;
        obligation_entry(json, record, claims[index], options.command == Command::Explain);
    }
    json.end_array();
    json.key("selection_found");
    json.boolean(found);
    json.end_object();
    out << std::move(json).take();
    return found;
}

} // namespace cppl::driver::detail
