#include "explain.hpp"

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/buffer_compile.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/readable.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/source/location.hpp"
#include "report_json.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <ostream>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::driver::detail {

namespace {

std::string written_at(const source::SourceLocation& location) {
    return location.file + ":" + std::to_string(location.line) + ":" + std::to_string(location.column);
}

// What the record is, as both commands name it: `law proposition 'f'`.
std::string claim(const ObligationRecord& record) {
    return obligations::describe(record.origin) + " '" + record.subject + "'";
}

// Everything a proven claim rests on, as the trust report names it.
std::vector<std::string> rests_on(const ObligationRecord& record) {
    std::vector<std::string> grounds;
    grounds.reserve(record.premises.size() + record.imported.size() + record.models.size() + record.unsafe.size() +
                    record.validations.size());
    for (const std::string& premise : record.premises) {
        grounds.push_back("trusted law " + premise);
    }
    for (const ImportedRecord& imported : record.imported) {
        grounds.push_back("contract of " + imported.name + ", imported from " + imported.origin);
    }
    for (const std::string& model : record.models) {
        grounds.push_back("the " + model + " model");
    }
    for (const std::string& block : record.unsafe) {
        grounds.push_back("unsafe block at " + block);
    }
    for (const std::string& validation : record.validations) {
        grounds.push_back("the validation of " + validation);
    }
    if (record.floating_environment) {
        grounds.emplace_back("the default floating-point environment");
    }
    return grounds;
}

bool unproven(const ObligationRecord& record) {
    return record.status != obligations::Status::Proven && record.status != obligations::Status::Trusted;
}

// One field of an explanation, its values aligned after the widest label.
void field(std::ostream& out, std::string_view label, const std::string& value) {
    constexpr std::size_t kWidth = 16;
    std::string line = "  " + std::string(label) + ":";
    line.resize(std::max(line.size() + 1, kWidth + 2), ' ');
    out << line << value << "\n";
}

const std::string& report_identity(const ObligationRecord& record) {
    return record.memory_assumption_id.empty() ? record.id : record.memory_assumption_id;
}

void explain(const ObligationRecord& record, std::ostream& out) {
    out << (record.memory_assumption_id.empty() ? "obligation " : "memory assumption ") << report_identity(record)
        << ": " << obligations::describe(record.status) << "\n";
    field(out, "claim", claim(record));
    field(out, "at", written_at(record.location));
    if (record.binders.empty()) {
        field(out, "for all", "nothing: the goal quantifies over no value");
    }
    for (const std::string& binder : record.binders) {
        field(out, "for all", binder);
    }
    if (record.hypotheses.empty()) {
        field(out, "hypotheses", "none");
    }
    for (std::size_t index = 0; index < record.hypotheses.size(); ++index) {
        field(out, "hypothesis " + std::to_string(index + 1), record.hypotheses[index]);
    }
    field(out, record.memory_assumption_id.empty() ? "goal" : "admits", record.conclusion);
    for (const std::string& assumption : record.assumptions) {
        field(out, "assuming", assumption);
    }
    if (!record.claim.empty()) {
        field(out, "to prove", record.claim);
    }
    for (const std::string& line : record.explanation) {
        field(out, "context", line);
    }
    if (record.status == obligations::Status::Proven) {
        field(out, "proven by", record.strategy);
        for (const std::string& ground : rests_on(record)) {
            field(out, "rests on", ground);
        }
        return;
    }
    if (record.status == obligations::Status::Trusted) {
        field(out, "trusted", record.strategy);
        return;
    }
    field(out, "why", record.reason);
    // A diagnostic aid only: the status above is what the kernel decided, and
    // finding no counterexample would establish nothing (SPEC.md CEX-002).
    field(out, "counterexample", record.counterexample.empty() ? "none found" : record.counterexample);
}

} // namespace

void describe_goal(const obligations::Program& program, const obligations::ObligationResult& result,
                   ObligationRecord& record) {
    const obligations::Obligation& obligation = result.obligation;
    record.id = obligation.id.text();
    record.explanation = obligation.explanation;
    record.counterexample = result.counterexample;

    std::vector<const kernel::Type*> binders;
    const kernel::Proposition* body = &obligation.goal;
    while (const auto* quantified = std::get_if<kernel::Forall>(&body->node)) {
        binders.push_back(&quantified->binder);
        body = &*quantified->body;
    }
    // Each binder with the index the hypotheses and the goal beneath all of
    // them refer to it by, since that is how the goal is described.
    for (std::size_t index = 0; index < binders.size(); ++index) {
        const std::string name = obligations::binder_name(obligation.binder_names, index);
        record.variables.push_back({name, kernel::describe(*binders[index])});
        record.binders.push_back(name + ": " + kernel::describe(*binders[index]) + " (#" +
                                 std::to_string(binders.size() - 1 - index) + ")");
    }
    while (const auto* implication = std::get_if<kernel::Implies>(&body->node)) {
        record.hypotheses.push_back(kernel::describe(*implication->premise));
        body = &*implication->conclusion;
    }
    record.conclusion = kernel::describe(*body);

    obligations::ReadableGoal stated =
        obligations::readable(program.context, obligation.goal, obligation.binder_names, program.observations);
    record.assumptions = std::move(stated.assumptions);
    record.claim = std::move(stated.claim);
}

bool print_json(const std::vector<ObligationRecord>& records, const diagnostics::Engine& engine, const Options& options,
                std::ostream& out) {
    Writer json;
    json.begin_object();
    json.key("schema");
    json.string("cppl-diagnostics-1");
    json.key("command");
    json.string(describe(options.command));
    json.key("diagnostics");
    json.begin_array();
    for (const auto& diagnostic : engine.diagnostics()) {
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
        for (const auto& note : diagnostic.notes) {
            json.begin_object();
            json.key("message");
            json.string(note.message);
            json.key("location");
            location(json, note.location);
            json.end_object();
        }
        json.end_array();
        if (diagnostic.proof) {
            const auto& proof = *diagnostic.proof;
            json.key("obligation");
            json.string(proof.obligation);
            json.key("status");
            json.string(proof.status);
            json.key("reason");
            json.string(proof.reason);
            json.key("goal");
            json.string(proof.goal);
            json.key("counterexample");
            if (!proof.counterexample) {
                json.null();
            } else {
                json.begin_array();
                for (const auto& assignment : *proof.counterexample) {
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
        }
        json.end_object();
    }
    json.end_array();
    const auto list = [&](std::string_view key, const std::vector<std::string>& values) {
        json.key(key);
        json.begin_array();
        for (const auto& value : values) {
            json.string(value);
        }
        json.end_array();
    };
    bool found = options.obligation.empty();
    json.key("obligations");
    json.begin_array();
    for (const auto& record : records) {
        if (options.command == Command::Explain &&
            (options.obligation.empty() ? !unproven(record) : report_identity(record) != options.obligation)) {
            continue;
        }
        found = true;
        json.begin_object();
        json.key("id");
        optional_string(json, record.id);
        json.key("memory_assumption_id");
        optional_string(json, record.memory_assumption_id);
        if (!record.memory_assumption_id.empty()) {
            json.key("used");
            json.boolean(false);
            json.key("capabilities");
            json.begin_array();
            for (const auto& access : record.memory_accesses) {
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
        for (const auto& binder : record.variables) {
            json.begin_object();
            json.key("name");
            json.string(binder.name);
            json.key("type");
            json.string(binder.type);
            json.end_object();
        }
        json.end_array();
        list("hypotheses", record.hypotheses);
        json.key("goal");
        json.string(record.goal);
        json.key("conclusion");
        optional_string(json, record.conclusion);
        list("context", record.explanation);
        list("trusted_laws", record.premises);
        list("library_models", record.models);
        list("unsafe_blocks", record.unsafe);
        list("runtime_validations", record.validations);
        json.key("default_floating_environment");
        json.boolean(record.floating_environment);
        json.key("imports");
        json.begin_array();
        for (const auto& imported : record.imported) {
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
    json.end_array();
    json.key("selection_found");
    json.boolean(found);
    json.end_object();
    out << std::move(json).take();
    return found;
}

void print_proof_status(const std::vector<ObligationRecord>& records, std::ostream& out) {
    std::array<std::size_t, 6> counts{};
    constexpr std::array kStatuses = {obligations::Status::Proven,         obligations::Status::Trusted,
                                      obligations::Status::RuntimeChecked, obligations::Status::Unsafe,
                                      obligations::Status::Unverified,     obligations::Status::Unresolved};
    for (const ObligationRecord& record : records) {
        out << written_at(record.location) << ": " << obligations::describe(record.status) << " " << claim(record);
        if (!record.id.empty()) {
            out << " [obligation " << record.id << "]";
        } else if (!record.memory_assumption_id.empty()) {
            out << " [memory assumption " << record.memory_assumption_id << "]";
        }
        if (record.status == obligations::Status::Proven) {
            out << ": " << record.strategy;
            const std::vector<std::string> grounds = rests_on(record);
            for (std::size_t index = 0; index < grounds.size(); ++index) {
                out << (index == 0 ? ", relative to " : "; ") << grounds[index];
            }
        } else if (record.status == obligations::Status::Trusted) {
            out << ": " << record.strategy;
        } else {
            out << ": " << record.reason;
        }
        out << "\n";
        for (std::size_t index = 0; index < kStatuses.size(); ++index) {
            if (kStatuses[index] == record.status) {
                ++counts[index];
            }
        }
    }
    out << records.size() << (records.size() == 1 ? " obligation" : " obligations");
    for (std::size_t index = 0; index < kStatuses.size(); ++index) {
        // The three every compile can produce are always counted; the others
        // only when one occurs.
        if (index < 2 || index == kStatuses.size() - 1 || counts[index] != 0) {
            out << (index == 0 ? ": " : ", ") << counts[index] << " " << obligations::describe(kStatuses[index]);
        }
    }
    out << "\n";
}

bool print_explanations(const std::vector<ObligationRecord>& records, const std::string& selected, std::ostream& out) {
    if (!selected.empty()) {
        const auto named = std::ranges::find(records, selected, report_identity);
        if (named == records.end()) {
            return false;
        }
        explain(*named, out);
        return true;
    }
    bool first = true;
    for (const ObligationRecord& record : records) {
        if (!unproven(record)) {
            continue;
        }
        if (!first) {
            out << "\n";
        }
        first = false;
        explain(record, out);
    }
    if (first) {
        out << "nothing to explain: " << records.size()
            << (records.size() == 1 ? " obligation was" : " obligations were") << " verified, and none is unproven\n";
    }
    return true;
}

} // namespace cppl::driver::detail
