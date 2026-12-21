#include "cppl/devtools/files.hpp"
#include "cppl/devtools/lint.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/json/json.hpp"
#include "lint_detail.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <functional>
#include <limits>
#include <optional>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

// The findings of `cppl-dev lint`, read from what the compiler wrote: the
// `cppl-diagnostics-1` document of `cppl check --cppl-json` and the trust
// report. Every finding restates a record; none is inferred from source text.
namespace cppl::devtools::lint {

namespace detail {

const json::Value& member(const json::Value& object, std::string_view key) {
    const json::Value* found = object.find(std::string(key));
    if (found == nullptr) {
        throw Failure("a compiler document lacks the member '" + std::string(key) + "'");
    }
    return *found;
}

const std::string& text(const json::Value& object, std::string_view key) {
    const json::Value& found = member(object, key);
    if (!found.is_string()) {
        throw Failure("the member '" + std::string(key) + "' of a compiler document is not a string");
    }
    return found.as_string();
}

std::string optional_text(const json::Value& object, std::string_view key) {
    const json::Value& found = member(object, key);
    if (found.is_null()) {
        return {};
    }
    if (!found.is_string()) {
        throw Failure("the member '" + std::string(key) + "' of a compiler document is not a string or null");
    }
    return found.as_string();
}

const json::Array& list(const json::Value& object, std::string_view key) {
    const json::Value& found = member(object, key);
    if (!found.is_array()) {
        throw Failure("the member '" + std::string(key) + "' of a compiler document is not an array");
    }
    return found.as_array();
}

bool flag(const json::Value& object, std::string_view key) {
    const json::Value& found = member(object, key);
    if (!found.is_boolean()) {
        throw Failure("the member '" + std::string(key) + "' of a compiler document is not a boolean");
    }
    return found.as_boolean();
}

std::uint32_t count(const json::Value& number) {
    if (!number.is_number()) {
        throw Failure("a compiler document has a count that is not a number");
    }
    const double value = number.as_number();
    constexpr double kLimit = static_cast<double>(std::numeric_limits<std::uint32_t>::max());
    if (!std::isfinite(value) || value < 0 || value > kLimit || std::floor(value) != value) {
        throw Failure("a compiler document has a count that is not a whole number in range");
    }
    return static_cast<std::uint32_t>(value);
}

Location location(const json::Value& object) {
    if (!object.is_object()) {
        throw Failure("a location in a compiler document is not an object");
    }
    return Location{.file = percent_decoded(text(object, "file")),
                    .line = count(member(object, "line")),
                    .column = count(member(object, "column"))};
}

std::string file_key(const std::string& file) {
    std::error_code error;
    std::filesystem::path absolute = std::filesystem::absolute(file, error);
    if (error) {
        absolute = file;
    }
    return absolute.lexically_normal().generic_string();
}

} // namespace detail

namespace {

using detail::count;
using detail::flag;
using detail::list;
using detail::location;
using detail::member;
using detail::optional_text;
using detail::text;

Finding make(std::string_view rule_id, std::string message, Location where) {
    const Rule* rule = find_rule(rule_id);
    Finding finding;
    finding.rule = std::string(rule_id);
    finding.level = rule == nullptr ? Level::Error : rule->level;
    finding.message = std::move(message);
    finding.location = std::move(where);
    finding.remediation = rule == nullptr ? std::string{} : std::string(rule->remediation);
    return finding;
}

std::optional<std::vector<Assignment>> assignments(const json::Value& object) {
    const json::Value& found = member(object, "counterexample");
    if (found.is_null()) {
        return std::nullopt;
    }
    if (!found.is_array()) {
        throw Failure("a counterexample in a compiler document is neither an array nor null");
    }
    std::vector<Assignment> out;
    for (const json::Value& entry : found.as_array()) {
        out.push_back(
            Assignment{.name = text(entry, "name"), .type = text(entry, "type"), .value = text(entry, "value")});
    }
    return out;
}

Level severity(std::string_view spelled) {
    if (spelled == "error") {
        return Level::Error;
    }
    if (spelled == "warning") {
        return Level::Warning;
    }
    if (spelled == "note") {
        return Level::Note;
    }
    throw Failure("a compiler diagnostic has the unknown severity '" + std::string(spelled) + "'");
}

// A diagnostic the compiler reported, under its category's code and at its own
// level. For a failed proof, the obligation, its goal and whether a
// counterexample was found come with it.
Finding diagnostic(const json::Value& entry, std::set<std::string, std::less<>>& reported) {
    const std::string& category = text(entry, "category");
    const Rule* rule = compiler_rule(category);
    Finding finding = make(rule == nullptr ? "cppl.compiler.other" : rule->id, text(entry, "message"),
                           location(member(entry, "location")));
    finding.level = severity(text(entry, "severity"));
    if (rule == nullptr) {
        finding.message += " [category '" + category + "']";
    }
    for (const json::Value& note : list(entry, "notes")) {
        finding.related.push_back(
            Related{.message = text(note, "message"), .location = location(member(note, "location"))});
    }
    if (entry.find("obligation") != nullptr) {
        finding.subject = text(entry, "obligation");
        finding.status = text(entry, "status");
        finding.counterexample = assignments(entry);
        finding.resolution = finding.counterexample.has_value() ? "counterexample" : "inconclusive";
        // The goal, what is to prove and the counterexample are among the
        // compiler's own notes, already related above.
        reported.insert(finding.subject);
    }
    return finding;
}

std::string quoted(std::string_view kind, std::string_view subject) {
    std::string out(kind);
    if (!subject.empty()) {
        out += " '";
        out += subject;
        out += "'";
    }
    return out;
}

// The statuses the compiler writes for a claim (obligations::describe). A null
// status, the contract an abstract function states for its overrides, is none.
bool known_status(std::string_view status) {
    static constexpr std::array kStatuses = {std::string_view("PROVEN"),          std::string_view("TRUSTED"),
                                             std::string_view("RUNTIME-CHECKED"), std::string_view("UNSAFE"),
                                             std::string_view("UNVERIFIED"),      std::string_view("UNRESOLVED")};
    return std::ranges::find(kStatuses, status) != kStatuses.end();
}

// What the claims of a `cppl-diagnostics-1` document say on their own: a
// status that is not PROVEN, a contract that holds vacuously.
void claims(const json::Value& results, std::vector<Finding>& out, Outcome& outcome) {
    for (const json::Value& claim : list(results, "claims")) {
        const std::string kind = text(claim, "kind");
        const std::string subject = text(claim, "subject");
        const std::string status = optional_text(claim, "status");
        ++outcome.claim_statuses[status.empty() ? "none" : status];
        const Location where = location(member(claim, "location"));
        const std::string named = quoted(kind, subject);
        std::string_view rule;
        std::string message;
        if (status == "TRUSTED") {
            rule = "cppl.claim.trusted";
            message = named + " is TRUSTED: it is assumed, and nothing proves it";
        } else if (status == "UNSAFE") {
            rule = "cppl.claim.unsafe";
            message = named + " is UNSAFE: its guarantees are suspended";
        } else if (status == "UNVERIFIED") {
            rule = "cppl.claim.unverified";
            message = named + " is UNVERIFIED";
        } else if (status == "RUNTIME-CHECKED") {
            rule = "cppl.claim.runtime-checked";
            message = named + " is RUNTIME-CHECKED: a check at run time establishes it, not a proof";
        } else if (!member(claim, "status").is_null() && !known_status(status)) {
            // A status this linter cannot read is never taken for a clean one.
            rule = "cppl.claim.unknown-status";
            message = named;
            message += " has the status '" + status + "', which this linter does not know";
        }
        if (!rule.empty()) {
            Finding finding = make(rule, std::move(message), where);
            finding.subject = subject;
            finding.status = status;
            out.push_back(std::move(finding));
        }
        const json::Value& vacuous = member(claim, "vacuous");
        if (status == "PROVEN" && vacuous.is_boolean() && vacuous.as_boolean()) {
            Finding finding = make("cppl.contract.vacuous",
                                   named + " holds vacuously: no path of its body returns normally, so its "
                                           "postcondition constrains nothing",
                                   where);
            finding.subject = subject;
            finding.status = status;
            out.push_back(std::move(finding));
        }
    }
}

// An obligation left UNRESOLVED that no diagnostic reported. The compiler
// normally reports each one; this keeps one that it did not from passing
// silently (AGENTS.md 23).
void obligations(const json::Value& results, const std::set<std::string, std::less<>>& reported,
                 std::vector<Finding>& out) {
    for (const json::Value& obligation : list(results, "obligations")) {
        const std::string id = optional_text(obligation, "id");
        if (text(obligation, "status") != "UNRESOLVED" || id.empty() || reported.contains(id)) {
            continue;
        }
        const std::string reason = optional_text(obligation, "reason");
        Finding finding = make("cppl.obligation.unresolved",
                               "obligation " + id + " of '" + text(obligation, "subject") + "' is UNRESOLVED" +
                                   (reason.empty() ? std::string{} : ": " + reason),
                               location(member(obligation, "location")));
        finding.subject = id;
        finding.status = "UNRESOLVED";
        finding.counterexample = assignments(obligation);
        finding.resolution = finding.counterexample.has_value() ? "counterexample" : "inconclusive";
        out.push_back(std::move(finding));
    }
}

// A proven Law or standalone proof, for the check across units of which are
// used.
struct Law {
    std::string kind;
    std::string subject;
    Location location;
};

// What a trust report adds: proven claims that rest on trusted Laws or on
// unsafe blocks, trusted Laws nothing rests on, and the proven Laws, for the
// check across units of which are used.
void trust(const json::Value& report, std::vector<Finding>& out, Outcome& outcome, std::vector<Law>& laws,
           std::set<std::string, std::less<>>& used) {
    for (const json::Value& claim : list(report, "claims")) {
        const std::string kind = text(claim, "kind");
        const std::string subject = text(claim, "subject");
        const Location where = location(member(claim, "location"));
        const std::string named = quoted(kind, subject);
        if (!flag(claim, "trusted_closure_empty")) {
            ++outcome.proven_under_trusted;
            Finding finding = make("cppl.claim.rests-on-trusted", named + " is PROVEN relative to trusted Laws", where);
            for (const json::Value& premise : list(claim, "trusted_laws")) {
                finding.related.push_back(Related{.message = "rests on trusted Law '" + text(premise, "name") + "'",
                                                  .location = location(member(premise, "location"))});
            }
            finding.subject = subject;
            finding.status = "PROVEN";
            out.push_back(std::move(finding));
        }
        const json::Array& unsafe = list(claim, "unsafe_blocks");
        if (!unsafe.empty()) {
            Finding finding = make("cppl.claim.rests-on-unsafe", named + " depends on unsafe code", where);
            for (const json::Value& block : unsafe) {
                finding.related.push_back(
                    Related{.message = "unsafe block", .location = location(member(block, "location"))});
            }
            finding.subject = subject;
            finding.status = "PROVEN";
            out.push_back(std::move(finding));
        }
        for (const json::Value& use : list(claim, "proof_dependencies")) {
            used.insert(text(use, "name"));
        }
        if (kind == "law" || kind == "proof") {
            laws.push_back(Law{.kind = kind, .subject = subject, .location = where});
        }
    }
    // A memory proposition is a capability nothing can rest on, and the
    // report always calls it unused (SPEC.md TRUSTED-003), so only a trusted
    // proposition the unit's proven claims do not use is reported.
    for (const json::Value& law : list(report, "trusted_laws")) {
        if (text(law, "kind") != "proposition" || flag(law, "used")) {
            continue;
        }
        const std::string& name = text(law, "name");
        Finding finding = make("cppl.trust.unused",
                               "trusted Law '" + name + "' is assumed, and no proven claim of its unit rests on it",
                               location(member(law, "location")));
        finding.subject = name;
        finding.status = "TRUSTED";
        out.push_back(std::move(finding));
    }
}

} // namespace

void check_results(const json::Value& results) {
    if (!results.is_object() || results.find_string("schema") != "cppl-diagnostics-1") {
        throw Failure("not a 'cppl-diagnostics-1' document");
    }
    (void)flag(results, "complete");
    (void)list(results, "diagnostics");
    (void)list(results, "claims");
    (void)list(results, "obligations");
}

bool reports_error(const json::Value& results) {
    return std::ranges::any_of(list(results, "diagnostics"),
                               [](const json::Value& entry) { return text(entry, "severity") == "error"; });
}

namespace detail {

std::vector<Finding> extract(std::span<const Unit> units, Outcome& outcome) {
    std::vector<Finding> out;
    std::vector<Law> laws;
    std::set<std::string, std::less<>> used;
    for (const Unit& unit : units) {
        if (!unit.failure.empty()) {
            outcome.complete = false;
            Finding finding = make("cppl.results.missing", "no results for this unit: " + unit.failure,
                                   Location{.file = unit.source, .line = 1, .column = 1});
            finding.subject = unit.source;
            out.push_back(std::move(finding));
            continue;
        }
        check_results(unit.results);
        std::set<std::string, std::less<>> reported;
        for (const json::Value& entry : list(unit.results, "diagnostics")) {
            out.push_back(diagnostic(entry, reported));
        }
        claims(unit.results, out, outcome);
        obligations(unit.results, reported, out);
        if (!flag(unit.results, "complete")) {
            outcome.complete = false;
            out.push_back(make("cppl.results.incomplete",
                               "the compiler reported an error that is not about an obligation; claims of this unit "
                               "may be missing",
                               Location{.file = unit.source, .line = 1, .column = 1}));
        }
        if (!unit.report_failure.empty()) {
            outcome.complete = false;
            Finding finding = make("cppl.results.missing", "no trust report for this unit: " + unit.report_failure,
                                   Location{.file = unit.source, .line = 1, .column = 1});
            finding.subject = unit.source;
            out.push_back(std::move(finding));
        }
        if (const std::optional<json::Value>& report = unit.trust_report; report.has_value()) {
            check_report(*report);
            trust(*report, out, outcome, laws, used);
        }
    }
    // A proven Law or proof that no claim of any linted unit names among the
    // proof dependencies the trust reports record. A dependency names what it
    // uses by name; the kind it records is not always the kind of the claim
    // (a Law can be named as a proof), so the name alone is matched.
    for (const Law& law : laws) {
        if (used.contains(law.subject)) {
            continue;
        }
        const bool proof = law.kind == "proof";
        Finding finding = make(proof ? "cppl.proof.unused" : "cppl.law.unused",
                               std::string(proof ? "proof '" : "Law '") + law.subject +
                                   "' is proven, and no claim of the linted units uses it",
                               law.location);
        finding.subject = law.subject;
        finding.status = "PROVEN";
        out.push_back(std::move(finding));
    }
    return out;
}

} // namespace detail

} // namespace cppl::devtools::lint
