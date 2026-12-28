#include "explain.hpp"

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/buffer_compile.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/proof_states.hpp"
#include "cppl/obligations/readable.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "explain_states.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <optional>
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

// One field of an explanation, its values aligned after the widest label.
void field(std::ostream& out, std::string_view label, const std::string& value) {
    constexpr std::size_t kWidth = 16;
    std::string line = "  " + std::string(label) + ":";
    line.resize(std::max(line.size() + 1, kWidth + 2), ' ');
    out << line << value << "\n";
}

// What a claim is, as a heading names it: `contract of 'f'`.
std::string named(const ClaimRecord& claim) {
    return obligations::describe(claim.kind) + " '" + claim.subject + "'";
}

// Whether the first obligation of `claim` is the claim itself, stated whole.
bool states_itself(const ClaimRecord& claim) {
    return claim.kind == obligations::ClaimKind::Law || claim.kind == obligations::ClaimKind::Proof;
}

// What became of a claim as a whole: its status and, for a contract, how many
// of its obligations are proven and what its statement leaves open.
std::string outcome(const ClaimRecord& claim, const std::vector<ObligationRecord>& records) {
    std::string text = claim.status.has_value() ? obligations::describe(*claim.status)
                                                : std::string("stated for the functions that override it");
    if (claim.kind != obligations::ClaimKind::Contract) {
        return text;
    }
    const auto proven = std::ranges::count_if(claim.obligations, [&records](std::size_t index) {
        return records[index].status == obligations::Status::Proven;
    });
    text += ", " + std::to_string(proven) + " of " + std::to_string(claim.obligations.size()) + " obligations proven";
    if (claim.status == obligations::Status::Proven && claim.vacuous) {
        text += ", holding vacuously: no path of its body returns normally";
    } else if (claim.status == obligations::Status::Proven && claim.partial) {
        text += ", for partial correctness only: it holds if the function returns";
    }
    return text;
}

void explain(const ObligationRecord& record, const ClaimRecord* whole, const std::vector<ObligationRecord>& records,
             std::ostream& out) {
    out << (record.memory_assumption_id.empty() ? "obligation " : "memory assumption ") << report_identity(record)
        << ": " << obligations::describe(record.status) << "\n";
    field(out, "claim", claim(record));
    // A law or a proof is the claim its own obligation states.
    if (whole != nullptr && (!states_itself(*whole) || &records[whole->obligations.front()] != &record)) {
        field(out, "part of", named(*whole) + ": " + outcome(*whole, records));
    }
    field(out, "at", written_at(record.location));
    if (record.binders.empty()) {
        field(out, "for all", "nothing: the goal quantifies over no value");
    }
    for (const std::string& binder : record.binders) {
        field(out, "for all", binder);
    }
    // A trusted memory proposition is described in the words it is written in
    // and has no goal; every other goal is stated as its author would write it,
    // and last as the kernel was given it.
    const bool admitted = !record.memory_assumption_id.empty();
    const std::vector<std::string>& supposed = admitted ? record.hypotheses : record.assumptions;
    if (supposed.empty()) {
        field(out, "assuming", "nothing");
    }
    for (const std::string& assumption : supposed) {
        field(out, "assuming", assumption);
    }
    field(out, admitted ? "admits" : "to prove", admitted ? record.conclusion : record.claim);
    for (const std::string& line : record.explanation) {
        field(out, "context", line);
    }
    if (!admitted) {
        field(out, "kernel goal", record.goal);
    }
    if (record.status == obligations::Status::Proven) {
        field(out, "proven by", record.strategy);
        for (const std::string& ground : rests_on(record)) {
            field(out, "rests on", ground);
        }
    } else if (record.status == obligations::Status::Trusted) {
        field(out, "trusted", record.strategy);
    } else {
        field(out, "why", record.reason);
        // A diagnostic aid only: the status above is what the kernel decided,
        // and finding no counterexample would establish nothing (SPEC.md
        // CEX-002).
        field(out, "counterexample",
              !record.search                  ? "not searched"
              : record.counterexample.empty() ? "none found"
                                              : record.counterexample);
    }
    for (const obligations::ProofTrace& proof : record.proofs) {
        field(out, "proof",
              "'" + proof.name + "' at " + written_at(proof.location) +
                  (proof.accepted ? ", accepted by the kernel" : ", not accepted"));
        print_proof_states(proof, out);
    }
}

// One obligation of `cppl prove`, on a line of its own.
void print_status(const ObligationRecord& record, std::string_view indent, std::ostream& out) {
    out << indent << written_at(record.location) << ": " << obligations::describe(record.status) << " "
        << claim(record);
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
}

// A claim of `cppl prove`, its obligations indented beneath it. A law or a
// proof is what its own obligation states, whose line heads the claim.
void print_claim(const ClaimRecord& claim, const std::vector<ObligationRecord>& records, std::ostream& out) {
    const bool headed = states_itself(claim) && !claim.obligations.empty();
    if (!headed) {
        out << written_at(claim.location) << ": " << named(claim) << ": " << outcome(claim, records) << "\n";
    }
    for (std::size_t index = 0; index < claim.obligations.size(); ++index) {
        print_status(records[claim.obligations[index]], headed && index == 0 ? "" : "  ", out);
    }
}

// What is said when an error was no obligation's refusal, so nobody reads a
// report of the obligations as a report of everything.
void print_incomplete(const Results& results, std::ostream& out) {
    if (!results.complete) {
        out << "not complete: errors other than these refusals were reported, and what they name may be missing here\n";
    }
}

} // namespace

const std::string& report_identity(const ObligationRecord& record) {
    return record.memory_assumption_id.empty() ? record.id : record.memory_assumption_id;
}

bool unproven(const ObligationRecord& record) {
    // TRUSTED-001: acceptance as an assumption is not proof. Both text and
    // JSON should explain that assumption even without an explicit selection.
    return record.status != obligations::Status::Proven;
}

bool complete_results(const diagnostics::Engine& engine) {
    return std::ranges::none_of(engine.diagnostics(), [](const diagnostics::Diagnostic& diagnostic) {
        return diagnostic.severity == diagnostics::Severity::Error && !diagnostic.proof.has_value();
    });
}

void Results::add(const std::vector<ObligationRecord>& unit, const std::vector<ClaimRecord>& stated) {
    const std::size_t offset = obligations.size();
    obligations.insert(obligations.end(), unit.begin(), unit.end());
    for (ClaimRecord claim : stated) {
        for (std::size_t& index : claim.obligations) {
            index += offset;
        }
        claims.push_back(std::move(claim));
    }
}

std::vector<std::optional<std::size_t>> claim_of_each(const Results& results) {
    std::vector<std::optional<std::size_t>> claims(results.obligations.size());
    for (std::size_t claim = 0; claim < results.claims.size(); ++claim) {
        for (const std::size_t index : results.claims[claim].obligations) {
            claims[index] = claim;
        }
    }
    return claims;
}

void describe_goal(const obligations::Program& program, const obligations::ObligationResult& result,
                   ObligationRecord& record) {
    const obligations::Obligation& obligation = result.obligation;
    record.id = obligation.id.text();
    record.obligation_digest = obligation.id.digest.to_hex();
    record.search = result.search;
    record.explanation = obligation.explanation;
    record.counterexample = result.counterexample;
    record.goal = obligations::display_collections(std::move(record.goal));
    record.reason = obligations::display_collections(std::move(record.reason));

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
        record.binders.push_back(name + ": " + obligations::display_collections(kernel::describe(*binders[index])) +
                                 " (#" + std::to_string(binders.size() - 1 - index) + ")");
    }
    while (const auto* implication = std::get_if<kernel::Implies>(&body->node)) {
        record.hypotheses.push_back(obligations::display_collections(kernel::describe(*implication->premise)));
        body = &*implication->conclusion;
    }
    record.conclusion = obligations::display_collections(kernel::describe(*body));

    obligations::ReadableGoal stated =
        obligations::readable(program.context, obligation.goal, obligation.binder_names, program.observations);
    record.assumptions = std::move(stated.assumptions);
    record.variables = std::move(stated.binders);
    record.claim = std::move(stated.claim);
}

void print_proof_status(const Results& results, std::ostream& out) {
    const std::vector<ObligationRecord>& records = results.obligations;
    std::array<std::size_t, 6> counts{};
    constexpr std::array kStatuses = {obligations::Status::Proven,         obligations::Status::Trusted,
                                      obligations::Status::RuntimeChecked, obligations::Status::Unsafe,
                                      obligations::Status::Unverified,     obligations::Status::Unresolved};
    const std::vector<std::optional<std::size_t>> claims = claim_of_each(results);
    for (std::size_t index = 0; index < records.size(); ++index) {
        const auto& owner = claims[index];
        if (!owner.has_value()) {
            print_status(records[index], "", out);
        } else if (results.claims[*owner].obligations.front() == index) {
            // Each claim stands where its first obligation does, its other
            // obligations with it.
            print_claim(results.claims[*owner], records, out);
        }
    }
    for (const ClaimRecord& stated : results.claims) {
        if (stated.obligations.empty()) {
            print_claim(stated, records, out);
        }
    }
    for (const ObligationRecord& record : records) {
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
    print_incomplete(results, out);
}

bool print_explanations(const Results& results, const std::string& selected, std::ostream& out) {
    const std::vector<ObligationRecord>& records = results.obligations;
    const std::vector<std::optional<std::size_t>> claims = claim_of_each(results);
    const auto whole = [&](std::size_t index) {
        const auto& owner = claims[index];
        return owner.has_value() ? &results.claims[*owner] : nullptr;
    };
    if (!selected.empty()) {
        const auto found = std::ranges::find(records, selected, report_identity);
        if (found == records.end()) {
            return false;
        }
        explain(*found, whole(static_cast<std::size_t>(found - records.begin())), records, out);
        return true;
    }
    bool first = true;
    for (std::size_t index = 0; index < records.size(); ++index) {
        if (!unproven(records[index])) {
            continue;
        }
        if (!first) {
            out << "\n";
        }
        first = false;
        explain(records[index], whole(index), records, out);
    }
    if (first) {
        out << "nothing to explain: " << records.size()
            << (records.size() == 1 ? " obligation was" : " obligations were") << " verified, and none is unproven\n";
    }
    print_incomplete(results, out);
    return true;
}

} // namespace cppl::driver::detail
