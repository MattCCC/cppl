#include "explain.hpp"

#include "cppl/driver/buffer_compile.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/source/location.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <ostream>
#include <string>
#include <string_view>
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

void explain(const ObligationRecord& record, std::ostream& out) {
    out << "obligation " << record.id << ": " << obligations::describe(record.status) << "\n";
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
    field(out, "goal", record.conclusion);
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

void describe_goal(const obligations::ObligationResult& result, ObligationRecord& record) {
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
        const bool named = index < obligation.binder_names.size() && !obligation.binder_names[index].empty();
        const std::string name = named ? obligation.binder_names[index] : "binder " + std::to_string(index + 1);
        record.binders.push_back(name + ": " + kernel::describe(*binders[index]) + " (#" +
                                 std::to_string(binders.size() - 1 - index) + ")");
    }
    while (const auto* implication = std::get_if<kernel::Implies>(&body->node)) {
        record.hypotheses.push_back(kernel::describe(*implication->premise));
        body = &*implication->conclusion;
    }
    record.conclusion = kernel::describe(*body);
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
        const auto named = std::ranges::find(records, selected, &ObligationRecord::id);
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
