#include "cppl/devtools/lint.hpp"
#include "cppl/json/json.hpp"
#include "lint_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// How `cppl-dev lint` writes its findings: text for a person, a `cppl-lint-1`
// document for tools and agents, SARIF 2.1.0 for code scanning
// (tools/cppl-dev/README.md, "Linting").
namespace cppl::devtools::lint {

namespace {

json::Value whole(std::size_t value) {
    return {static_cast<std::int64_t>(value)};
}

json::Value text_or_null(const std::string& value) {
    return value.empty() ? json::Value(nullptr) : json::Value(value);
}

json::Value located(const Location& where, const std::filesystem::path& root) {
    if (!where.valid()) {
        return nullptr;
    }
    json::Value out = json::Value::object();
    out.set("file", shown_path(where.file, root));
    out.set("line", json::Value(where.line));
    out.set("column", json::Value(where.column));
    return out;
}

json::Value assignments(const std::optional<std::vector<Assignment>>& found) {
    if (!found.has_value()) {
        return nullptr;
    }
    json::Value out = json::Value::array();
    for (const Assignment& assignment : *found) {
        json::Value entry = json::Value::object();
        entry.set("name", assignment.name);
        entry.set("type", assignment.type);
        entry.set("value", assignment.value);
        out.push_back(std::move(entry));
    }
    return out;
}

json::Value statuses(const Outcome& outcome) {
    json::Value out = json::Value::object();
    for (const auto& [status, total] : outcome.claim_statuses) {
        out.set(status, whole(total));
    }
    return out;
}

std::string where(const Location& location, const std::filesystem::path& root) {
    if (!location.valid()) {
        return "cppl-dev";
    }
    return shown_path(location.file, root) + ":" + std::to_string(location.line) + ":" +
           std::to_string(location.column);
}

// A path as a URI reference: every byte but RFC 3986's unreserved characters
// and '/' percent-encoded.
std::string uri_path(std::string_view path) {
    std::string out;
    for (const char character : path) {
        const auto byte = static_cast<unsigned char>(character);
        const bool unreserved = (byte >= 'A' && byte <= 'Z') || (byte >= 'a' && byte <= 'z') ||
                                (byte >= '0' && byte <= '9') || character == '-' || character == '.' ||
                                character == '_' || character == '~' || character == '/';
        if (unreserved) {
            out += character;
        } else {
            constexpr std::string_view kDigits = "0123456789ABCDEF";
            out += '%';
            out += kDigits[byte >> 4U];
            out += kDigits[byte & 0xFU];
        }
    }
    return out;
}

constexpr std::string_view kRootBase = "PROJECTROOT";

json::Value artifact(const std::string& file, const std::filesystem::path& root) {
    const detail::Placed placed = detail::place(file, root);
    json::Value out = json::Value::object();
    if (placed.inside) {
        out.set("uri", uri_path(placed.path));
        out.set("uriBaseId", std::string(kRootBase));
    } else {
        out.set("uri", "file://" + uri_path(placed.path));
    }
    return out;
}

json::Value physical(const Location& location, const std::filesystem::path& root) {
    json::Value region = json::Value::object();
    // The compiler counts columns in bytes, and SARIF in UTF-16 code units or
    // code points: a column is given only by the line.
    region.set("startLine", json::Value(location.line));
    json::Value out = json::Value::object();
    out.set("artifactLocation", artifact(location.file, root));
    out.set("region", std::move(region));
    return out;
}

json::Value message(const std::string& text) {
    json::Value out = json::Value::object();
    out.set("text", text);
    return out;
}

std::string_view sarif_level(Level level) {
    switch (level) {
        case Level::Error:
            return "error";
        case Level::Warning:
            return "warning";
        case Level::Note:
            return "note";
        case Level::Off:
            return "none";
    }
    return "error";
}

json::Value sarif_rule(const Rule& rule) {
    json::Value out = json::Value::object();
    out.set("id", std::string(rule.id));
    out.set("shortDescription", message(std::string(rule.summary)));
    out.set("help", message(std::string(rule.remediation)));
    json::Value configuration = json::Value::object();
    configuration.set("level", std::string(sarif_level(rule.level)));
    out.set("defaultConfiguration", std::move(configuration));
    return out;
}

json::Value sarif_result(const Finding& finding, const std::filesystem::path& root) {
    json::Value out = json::Value::object();
    out.set("ruleId", finding.rule);
    std::size_t index = 0;
    for (const Rule& rule : rules()) {
        if (rule.id == finding.rule) {
            out.set("ruleIndex", whole(index));
        }
        ++index;
    }
    out.set("level", std::string(sarif_level(finding.level)));
    out.set("message", message(finding.message));
    if (finding.location.valid()) {
        json::Value location = json::Value::object();
        location.set("physicalLocation", physical(finding.location, root));
        json::Value locations = json::Value::array();
        locations.push_back(std::move(location));
        out.set("locations", std::move(locations));
    }
    json::Value related = json::Value::array();
    std::int64_t id = 0;
    for (const Related& note : finding.related) {
        if (!note.location.valid()) {
            continue;
        }
        json::Value entry = json::Value::object();
        entry.set("id", json::Value(id++));
        entry.set("physicalLocation", physical(note.location, root));
        entry.set("message", message(note.message));
        related.push_back(std::move(entry));
    }
    if (!related.as_array().empty()) {
        out.set("relatedLocations", std::move(related));
    }
    json::Value fingerprints = json::Value::object();
    fingerprints.set("cpplFinding/v1", finding.fingerprint);
    out.set("partialFingerprints", std::move(fingerprints));
    if (finding.suppressed.has_value()) {
        json::Value suppression = json::Value::object();
        suppression.set("kind", finding.suppressed->kind == "in-source" ? "inSource" : "external");
        suppression.set("justification", finding.suppressed->reason);
        json::Value suppressions = json::Value::array();
        suppressions.push_back(std::move(suppression));
        out.set("suppressions", std::move(suppressions));
    }
    json::Value properties = json::Value::object();
    properties.set("subject", text_or_null(finding.subject));
    properties.set("status", text_or_null(finding.status));
    properties.set("resolution", text_or_null(finding.resolution));
    properties.set("counterexample", assignments(finding.counterexample));
    out.set("properties", std::move(properties));
    return out;
}

} // namespace

namespace detail {

Placed place(const std::string& file, const std::filesystem::path& root) {
    const std::filesystem::path absolute(file_key(file));
    const std::filesystem::path relative = absolute.lexically_relative(root);
    if (relative.empty() || *relative.begin() == "..") {
        return Placed{.inside = false, .path = absolute.generic_string()};
    }
    return Placed{.inside = true, .path = relative.generic_string()};
}

} // namespace detail

std::string render_text(const Outcome& outcome, const std::filesystem::path& root) {
    std::string out;
    for (const Finding& finding : outcome.findings) {
        if (finding.suppressed.has_value()) {
            continue;
        }
        out += where(finding.location, root) + ": " + std::string(describe(finding.level)) + ": " + finding.message +
               " [" + finding.rule + "]\n";
        for (const Related& note : finding.related) {
            out += "  " + where(note.location, root) + ": note: " + note.message + "\n";
        }
        // A compiler diagnostic states its counterexample among its notes;
        // a finding of the linter's own has only the structured one.
        const bool stated = std::ranges::any_of(
            finding.related, [](const Related& note) { return note.message.starts_with("counterexample:"); });
        const std::optional<std::vector<Assignment>>& counterexample = finding.counterexample;
        if (counterexample.has_value() && !stated) {
            const std::vector<Assignment>& values = *counterexample;
            out += "  counterexample:";
            for (const Assignment& assignment : values) {
                out += " " + assignment.name + " = " + assignment.value;
            }
            out += values.empty() ? " the goal is false\n" : "\n";
        }
        if (!finding.remediation.empty()) {
            out += "  help: " + finding.remediation + "\n";
        }
    }
    out += std::to_string(outcome.errors) + " error(s), " + std::to_string(outcome.warnings) + " warning(s), " +
           std::to_string(outcome.notes) + " note(s), " + std::to_string(outcome.suppressed) + " suppressed\n";
    if (!outcome.claim_statuses.empty()) {
        out += "claims:";
        for (const auto& [status, total] : outcome.claim_statuses) {
            out += " " + status + " " + std::to_string(total);
        }
        out += "; proven relative to trusted Laws: " + std::to_string(outcome.proven_under_trusted) + "\n";
    }
    if (const std::optional<std::size_t>& budget = outcome.max_warnings; budget.has_value() && outcome.over_budget()) {
        out += "warnings exceed the budget of " + std::to_string(*budget) + "\n";
    }
    if (!outcome.complete) {
        out += "the results are incomplete: fix the compiler errors before relying on them\n";
    }
    return out;
}

json::Value render_json(const Outcome& outcome, const std::filesystem::path& root) {
    json::Value summary = json::Value::object();
    summary.set("errors", whole(outcome.errors));
    summary.set("warnings", whole(outcome.warnings));
    summary.set("notes", whole(outcome.notes));
    summary.set("suppressed", whole(outcome.suppressed));
    summary.set("max_warnings", outcome.max_warnings.has_value() ? whole(*outcome.max_warnings) : json::Value(nullptr));
    summary.set("over_budget", outcome.over_budget());
    summary.set("claims", statuses(outcome));
    summary.set("proven_under_trusted", whole(outcome.proven_under_trusted));

    json::Value findings = json::Value::array();
    for (const Finding& finding : outcome.findings) {
        json::Value entry = json::Value::object();
        entry.set("rule", finding.rule);
        entry.set("level", std::string(describe(finding.level)));
        entry.set("message", finding.message);
        entry.set("location", located(finding.location, root));
        json::Value related = json::Value::array();
        for (const Related& note : finding.related) {
            json::Value item = json::Value::object();
            item.set("message", note.message);
            item.set("location", located(note.location, root));
            related.push_back(std::move(item));
        }
        entry.set("related", std::move(related));
        entry.set("subject", text_or_null(finding.subject));
        entry.set("status", text_or_null(finding.status));
        entry.set("resolution", text_or_null(finding.resolution));
        entry.set("counterexample", assignments(finding.counterexample));
        entry.set("remediation", text_or_null(finding.remediation));
        if (const std::optional<Suppressed>& given = finding.suppressed; given.has_value()) {
            json::Value suppressed = json::Value::object();
            suppressed.set("kind", given->kind);
            suppressed.set("reason", given->reason);
            entry.set("suppressed", std::move(suppressed));
        } else {
            entry.set("suppressed", nullptr);
        }
        entry.set("fingerprint", finding.fingerprint);
        findings.push_back(std::move(entry));
    }

    json::Value out = json::Value::object();
    out.set("format", "cppl-lint");
    out.set("version", 1);
    out.set("complete", outcome.complete);
    out.set("exit_status", outcome.exit_status());
    out.set("summary", std::move(summary));
    out.set("findings", std::move(findings));
    return out;
}

json::Value render_sarif(const Outcome& outcome, const std::filesystem::path& root, std::string_view version) {
    json::Value rule_list = json::Value::array();
    for (const Rule& rule : rules()) {
        rule_list.push_back(sarif_rule(rule));
    }
    json::Value driver = json::Value::object();
    driver.set("name", "cppl-dev lint");
    driver.set("version", std::string(version));
    driver.set("informationUri", "https://github.com/MattCCC/cppl");
    driver.set("rules", std::move(rule_list));
    json::Value tool = json::Value::object();
    tool.set("driver", std::move(driver));

    json::Value base = json::Value::object();
    base.set("uri", "file://" + uri_path(root.generic_string()) + (root.generic_string().ends_with('/') ? "" : "/"));
    json::Value bases = json::Value::object();
    bases.set(std::string(kRootBase), std::move(base));

    json::Value results = json::Value::array();
    for (const Finding& finding : outcome.findings) {
        results.push_back(sarif_result(finding, root));
    }

    json::Value run = json::Value::object();
    run.set("tool", std::move(tool));
    run.set("originalUriBaseIds", std::move(bases));
    run.set("results", std::move(results));
    json::Value runs = json::Value::array();
    runs.push_back(std::move(run));

    json::Value out = json::Value::object();
    out.set("$schema", "https://json.schemastore.org/sarif-2.1.0.json");
    out.set("version", "2.1.0");
    out.set("runs", std::move(runs));
    return out;
}

} // namespace cppl::devtools::lint
