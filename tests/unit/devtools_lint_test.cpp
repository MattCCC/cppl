// `cppl-dev lint` over documents of the shapes the compiler writes
// (compiler/driver/src/result_json.cpp, trust_report.cpp): which findings each
// record gives, levels and suppressions as a configuration states them, a
// refusal that nothing lowers or hides, the budget, a deterministic order, and
// the text, JSON and SARIF a run writes. The same command over the real
// compiler's output is tests/e2e/dev_lint.sh.

#include "cppl/devtools/files.hpp"
#include "cppl/devtools/lint.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/json/json.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

using namespace cppl::devtools;
using namespace cppl::devtools::lint;
using cppl::json::Value;

namespace {

const std::filesystem::path kRoot = "/project";

// The sources a test's findings are in, by absolute path.
std::map<std::string, std::string>& files() {
    static std::map<std::string, std::string> sources;
    return sources;
}

std::optional<std::string> from_files(const std::filesystem::path& file) {
    const auto found = files().find(file.generic_string());
    if (found == files().end()) {
        return std::nullopt;
    }
    return found->second;
}

std::string located(std::string_view file, int line) {
    return R"({"file": ")" + std::string(file) + R"(", "line": )" + std::to_string(line) + R"(, "column": 5})";
}

// A `cppl-diagnostics-1` document with the given arrays.
Value results(const std::string& diagnostics, const std::string& claims, const std::string& obligations,
              bool complete = true) {
    return parse_document(R"({"schema": "cppl-diagnostics-1", "command": "check", "complete": )" +
                          std::string(complete ? "true" : "false") + R"(, "diagnostics": [)" + diagnostics +
                          R"(], "claims": [)" + claims + R"(], "obligations": [)" + obligations +
                          R"(], "selection_found": true})");
}

std::string proof_failure(std::string_view obligation, std::string_view counterexample) {
    return R"({"severity": "error", "category": "proof-failure", "location": )" + located("/project/src/a.cpp", 7) +
           R"(, "message": "postcondition may not hold", "notes": [], "obligation": ")" + std::string(obligation) +
           R"(", "status": "UNRESOLVED", "reason": "no proof found", "goal": "result >= 0", "counterexample": )" +
           std::string(counterexample) + "}";
}

std::string claim(std::string_view kind, std::string_view subject, std::string_view status, int line,
                  std::string_view vacuous = "null") {
    return R"({"kind": ")" + std::string(kind) + R"(", "subject": ")" + std::string(subject) + R"(", "location": )" +
           located("/project/src/a.cpp", line) + R"(, "status": )" +
           (status.empty() ? std::string("null") : "\"" + std::string(status) + "\"") +
           R"(, "identity": null, "correctness": null, "vacuous": )" + std::string(vacuous) + R"(, "obligations": []})";
}

std::string obligation(std::string_view id, std::string_view status) {
    return R"({"id": ")" + std::string(id) + R"(", "memory_assumption_id": null, "claim": null, "origin": "ensures",)" +
           R"( "subject": "f", "location": )" + located("/project/src/a.cpp", 9) + R"(, "status": ")" +
           std::string(status) + R"(", "strategy": null, "reason": "no proof found", "binders": [],)" +
           R"( "assumptions": [], "to_prove": null, "counterexample": null, "hypotheses": [], "goal": "g",)" +
           R"( "conclusion": null, "context": [], "trusted_laws": [], "library_models": [], "unsafe_blocks": [],)" +
           R"( "runtime_validations": [], "default_floating_environment": false, "imports": []})";
}

Unit unit(Value document) {
    return Unit{.source = "/project/src/a.cpp", .results = std::move(document), .failure = {}, .trust_report = {}};
}

Outcome run(const std::vector<Unit>& units, const Config& config = {}) {
    return lint::lint(units, config, kRoot, {.reader = from_files});
}

Config configured(const std::string& text) {
    return parse_config(parse_document(text));
}

bool refused(const std::string& text) {
    try {
        static_cast<void>(configured(text));
    } catch (const Failure&) {
        return true;
    }
    return false;
}

// The first finding, or an empty one when there is none: a check that fails
// then reports, rather than ending the run by reading past the end.
const Finding& first_finding(const Outcome& outcome) {
    static const Finding none;
    CPPL_CHECK(!outcome.findings.empty());
    return outcome.findings.empty() ? none : outcome.findings.front();
}

std::vector<std::string> rules_of(const Outcome& outcome) {
    std::vector<std::string> out;
    out.reserve(outcome.findings.size());
    for (const Finding& finding : outcome.findings) {
        out.push_back(finding.rule);
    }
    return out;
}

const Finding* first(const Outcome& outcome, std::string_view rule) {
    for (const Finding& finding : outcome.findings) {
        if (finding.rule == rule) {
            return &finding;
        }
    }
    return nullptr;
}

const std::string kConfigHead = R"({"format": "cppl-lint-config", "version": 1)";

// A trust report (compiler/driver/src/trust_report.cpp) with the given claims
// and trusted Laws; the records are shaped as the compiler writes them for
// tests/fixtures/trust_closure.cpp and unsafe_boundary.cpp.
Value report(const std::string& claims, const std::string& trusted) {
    return parse_document(
        R"({"format": "cppl-trust-report", "version": 1, "string_encoding": "percent", "build": {)"
        R"("compiler": "1.2.0", "source_revision": "abc", "source_tag": "none", "source_tree": "clean",)"
        R"("compiler_build": "b", "verification_semantics": "v", "verifier_semantics_digest": "d", "kernel": "k",)"
        R"("formal_core": "f", "interface_format": 4, "clang": "c", "runtime_compiler": "r", "language": "c++20",)"
        R"("target": "t", "semantic_flags": ["-std=c++20"]}, "counts": {"unresolved_obligations": 0}, "claims": [)" +
        claims + R"(], "trusted_laws": [)" + trusted +
        R"(], "imported_contracts": [], "unsafe_regions": [], "runtime_validation_sites": [],)"
        R"( "trusted_solvers": [], "directly_trusted_automation": [],)"
        R"( "trusted_translation": {"verified": false, "components": ["clang"]},)"
        R"( "implementation_binding": "unchecked", "interface_provenance": "unauthenticated",)"
        R"( "unverified_ffi_boundaries": null})");
}

const std::string kIdentity = std::string(64, 'a');

// A proven claim of the report: the trusted Laws, unsafe blocks and proof
// dependencies are JSON arrays as written.
std::string proven(std::string_view kind, std::string_view subject, int line, const std::string& trusted = "",
                   const std::string& unsafe = "", const std::string& dependencies = "") {
    return R"({"kind": ")" + std::string(kind) + R"(", "subject": ")" + std::string(subject) +
           R"(", "symbol": null, "location": )" + located("/project/src/a.cpp", line) + R"(, "identity": ")" +
           kIdentity + R"(", "status": "PROVEN", "correctness": null, "vacuous": null, "assumption_free": )" +
           (trusted.empty() ? "true" : "false") + R"(, "trusted_closure_empty": )" +
           (trusted.empty() ? "true" : "false") + R"(, "trusted_laws": [)" + trusted + R"(], "unsafe_blocks": [)" +
           unsafe + R"(], "library_models": [], "floating_environment": null, "runtime_checks": [],)" +
           R"( "imported_contracts": [], "proof_dependencies": [)" + dependencies + "]}";
}

std::string premise(std::string_view name, int line) {
    return R"({"name": ")" + std::string(name) + R"(", "location": )" + located("/project/src/a.cpp", line) +
           R"(, "identity": ")" + kIdentity + R"(", "direct": true})";
}

std::string uses(std::string_view kind, std::string_view name) {
    return R"({"kind": ")" + std::string(kind) + R"(", "name": ")" + std::string(name) + R"(", "location": )" +
           located("/project/src/a.cpp", 1) + "}";
}

std::string trusted_law(std::string_view name, std::string_view kind, bool used, int line) {
    const bool memory = kind == "memory";
    return R"({"name": ")" + std::string(name) + R"(", "location": )" + located("/project/src/a.cpp", line) +
           R"(, "identity": ")" + kIdentity + R"(", "status": "TRUSTED", "kind": ")" + std::string(kind) +
           R"(", "proposition": )" + (memory ? "null" : R"x("forall u32. Eq<u32>(#0, #0)")x") + R"(, "admits": )" +
           (memory ? R"x("readable(p, n)")x" : "null") + R"(, "used": )" + (used ? "true" : "false") + "}";
}

Unit reported(Value document, Value trust) {
    Unit out = unit(std::move(document));
    out.trust_report = std::move(trust);
    return out;
}

} // namespace

CPPL_TEST(every_rule_has_a_distinct_stable_code_and_text) {
    std::set<std::string_view> seen;
    for (const Rule& rule : rules()) {
        CPPL_CHECK(rule.id.starts_with("cppl."));
        CPPL_CHECK(seen.insert(rule.id).second);
        CPPL_CHECK(!rule.summary.empty());
        CPPL_CHECK(!rule.remediation.empty());
        CPPL_CHECK(find_rule(rule.id) == &rule);
        CPPL_CHECK(rule.level != Level::Off);
    }
    CPPL_CHECK(find_rule("cppl.no-such-rule") == nullptr);
}

CPPL_TEST(every_category_the_compiler_reports_has_a_code) {
    // compiler/diagnostics/src/diagnostic.cpp, describe(Category).
    for (const std::string_view category :
         {"cppl-syntax", "cpp-semantic", "elaboration", "unsupported-semantics", "proof-failure", "kernel-rejection",
          "verification-interface", "policy", "style", "partial-correctness", "internal"}) {
        const Rule* rule = compiler_rule(category);
        CPPL_CHECK(rule != nullptr);
        CPPL_CHECK_EQ(std::string(rule->id), "cppl.compiler." + std::string(category));
    }
    CPPL_CHECK(compiler_rule("other") == nullptr);
    CPPL_CHECK(compiler_rule("tomorrow") == nullptr);
}

CPPL_TEST(a_level_is_one_of_four_words) {
    CPPL_CHECK(parse_level("off") == Level::Off);
    CPPL_CHECK(parse_level("note") == Level::Note);
    CPPL_CHECK(parse_level("warning") == Level::Warning);
    CPPL_CHECK(parse_level("error") == Level::Error);
    CPPL_CHECK(!parse_level("Error").has_value());
    CPPL_CHECK(!parse_level("").has_value());
}

CPPL_TEST(a_failed_proof_keeps_its_obligation_and_whether_a_counterexample_was_found) {
    const Outcome found = run({unit(results(proof_failure("o1", R"([{"name": "x", "type": "int", "value": "-1"}])"),
                                            claim("contract", "f", "UNRESOLVED", 3), obligation("o1", "UNRESOLVED")))});
    CPPL_CHECK_EQ(found.findings.size(), std::size_t{1});
    const Finding& failure = first_finding(found);
    CPPL_CHECK_EQ(failure.rule, std::string("cppl.compiler.proof-failure"));
    CPPL_CHECK(failure.level == Level::Error);
    CPPL_CHECK_EQ(failure.subject, std::string("o1"));
    CPPL_CHECK_EQ(failure.resolution, std::string("counterexample"));
    const std::vector<Assignment> values = failure.counterexample.value_or(std::vector<Assignment>{});
    CPPL_CHECK_EQ(values.size(), std::size_t{1});
    if (!values.empty()) {
        CPPL_CHECK_EQ(values.front().value, std::string("-1"));
    }
    CPPL_CHECK_EQ(found.exit_status(), 1);

    // No counterexample found proves nothing: the obligation is inconclusive.
    const Outcome none = run({unit(results(proof_failure("o1", "null"), "", obligation("o1", "UNRESOLVED")))});
    CPPL_CHECK_EQ(first_finding(none).resolution, std::string("inconclusive"));
    CPPL_CHECK(!first_finding(none).counterexample.has_value());

    // An empty assignment refutes a closed goal.
    const Outcome closed = run({unit(results(proof_failure("o1", "[]"), "", ""))});
    CPPL_CHECK_EQ(first_finding(closed).resolution, std::string("counterexample"));
}

CPPL_TEST(an_unresolved_obligation_no_diagnostic_reported_is_still_an_error) {
    const Outcome outcome =
        run({unit(results("", "", obligation("o2", "UNRESOLVED") + "," + obligation("o3", "PROVEN")))});
    CPPL_CHECK_EQ(rules_of(outcome), std::vector<std::string>{"cppl.obligation.unresolved"});
    CPPL_CHECK_EQ(first_finding(outcome).subject, std::string("o2"));
    CPPL_CHECK_EQ(outcome.exit_status(), 1);
}

CPPL_TEST(each_status_that_is_not_proven_is_reported_under_its_own_code) {
    const Outcome outcome = run({unit(results(
        "",
        claim("law", "assumed", "TRUSTED", 1) + "," + claim("contract", "raw", "UNSAFE", 2) + "," +
            claim("contract", "later", "UNVERIFIED", 3) + "," + claim("contract", "input", "RUNTIME-CHECKED", 4) + "," +
            claim("contract", "fine", "PROVEN", 5, "false") + "," + claim("contract", "abstract", "", 6),
        ""))});
    CPPL_CHECK_EQ(rules_of(outcome), (std::vector<std::string>{"cppl.claim.trusted", "cppl.claim.unsafe",
                                                               "cppl.claim.unverified", "cppl.claim.runtime-checked"}));
    CPPL_CHECK_EQ(outcome.claim_statuses.at("PROVEN"), std::size_t{1});
    CPPL_CHECK_EQ(outcome.claim_statuses.at("TRUSTED"), std::size_t{1});
    CPPL_CHECK_EQ(outcome.claim_statuses.at("none"), std::size_t{1});
    CPPL_CHECK_EQ(outcome.errors, std::size_t{0});
    CPPL_CHECK_EQ(outcome.warnings, std::size_t{3});
    CPPL_CHECK_EQ(outcome.notes, std::size_t{1});
    CPPL_CHECK_EQ(outcome.exit_status(), 0);
}

CPPL_TEST(a_status_this_linter_does_not_know_is_an_error_that_stays_one) {
    // A newer compiler's status, or a text that is no status at all, is never
    // read as a clean claim; only a null status, the contract an abstract
    // function states, has none.
    std::string empty = claim("contract", "blank", "", 3);
    empty.replace(empty.find(R"("status": null)"), std::string_view(R"("status": null)").size(), R"("status": "")");
    const Outcome outcome = run({unit(results(
        "",
        claim("contract", "newer", "PROVEN-SOMEHOW", 1) + "," + claim("contract", "lower", "proven", 2) + "," + empty +
            "," + claim("contract", "abstract", "", 4) + "," + claim("contract", "open", "UNRESOLVED", 5),
        ""))});
    CPPL_CHECK_EQ(rules_of(outcome), (std::vector<std::string>{"cppl.claim.unknown-status", "cppl.claim.unknown-status",
                                                               "cppl.claim.unknown-status"}));
    std::vector<std::string> subjects;
    for (const Finding& finding : outcome.findings) {
        subjects.push_back(finding.subject);
        CPPL_CHECK(finding.message.contains("does not know"));
    }
    CPPL_CHECK_EQ(subjects, (std::vector<std::string>{"newer", "lower", "blank"}));
    CPPL_CHECK_EQ(outcome.errors, std::size_t{3});
    CPPL_CHECK_EQ(outcome.exit_status(), 1);
    CPPL_CHECK(refused(kConfigHead + R"(, "rules": {"cppl.claim.unknown-status": "warning"}})"));
    CPPL_CHECK(refused(kConfigHead + R"(, "suppressions": [{"rule": "cppl.claim.unknown-status", "reason": "r"}]})"));
}

CPPL_TEST(a_contract_holding_vacuously_is_a_warning_and_says_why) {
    const Outcome outcome = run({unit(results("", claim("contract", "loops", "PROVEN", 4, "true"), ""))});
    CPPL_CHECK_EQ(rules_of(outcome), std::vector<std::string>{"cppl.contract.vacuous"});
    CPPL_CHECK(first_finding(outcome).message.find("no path of its body returns normally") != std::string::npos);
    CPPL_CHECK(first_finding(outcome).level == Level::Warning);
}

CPPL_TEST(incomplete_or_missing_results_are_never_a_clean_run) {
    const Outcome incomplete = run({unit(results("", "", "", false))});
    CPPL_CHECK(!incomplete.complete);
    CPPL_CHECK_EQ(rules_of(incomplete), std::vector<std::string>{"cppl.results.incomplete"});

    Unit failed{.source = "/project/src/b.cpp", .results = {}, .failure = "'cppl check' exited 1", .trust_report = {}};
    const Outcome missing = run({failed});
    CPPL_CHECK(!missing.complete);
    CPPL_CHECK_EQ(rules_of(missing), std::vector<std::string>{"cppl.results.missing"});
    CPPL_CHECK_EQ(missing.exit_status(), 1);
}

CPPL_TEST(a_document_that_is_not_results_is_refused) {
    const auto refuses = [](const std::string& text) {
        try {
            static_cast<void>(run({unit(parse_document(text))}));
        } catch (const Failure&) {
            return true;
        }
        return false;
    };
    CPPL_CHECK(refuses(R"({"schema": "cppl-diagnostics-2", "complete": true, "diagnostics": [], "claims": [],)"
                       R"( "obligations": []})"));
    CPPL_CHECK(refuses(R"({"schema": "cppl-diagnostics-1", "complete": true, "diagnostics": [], "claims": []})"));
    CPPL_CHECK(refuses(R"({"schema": "cppl-diagnostics-1", "complete": "yes", "diagnostics": [], "claims": [],)"
                       R"( "obligations": []})"));
    std::string fractional = proof_failure("o1", "null");
    fractional.replace(fractional.find("\"line\": 7"), 9, "\"line\": 7.5");
    CPPL_CHECK(refuses(R"({"schema": "cppl-diagnostics-1", "complete": true, "diagnostics": [)" + fractional +
                       R"(], "claims": [], "obligations": []})"));
    std::string negative = proof_failure("o1", "null");
    negative.replace(negative.find("\"line\": 7"), 9, "\"line\": -7");
    CPPL_CHECK(refuses(R"({"schema": "cppl-diagnostics-1", "complete": true, "diagnostics": [)" + negative +
                       R"(], "claims": [], "obligations": []})"));
    std::string severity = proof_failure("o1", "null");
    severity.replace(severity.find("\"error\""), 7, "\"fatal\"");
    CPPL_CHECK(refuses(R"({"schema": "cppl-diagnostics-1", "complete": true, "diagnostics": [)" + severity +
                       R"(], "claims": [], "obligations": []})"));
}

CPPL_TEST(a_category_this_linter_does_not_know_is_reported_not_dropped) {
    std::string entry = proof_failure("o1", "null");
    entry.replace(entry.find("proof-failure"), 13, "new-category");
    const Outcome outcome = run({unit(results(entry, "", ""))});
    CPPL_CHECK_EQ(rules_of(outcome), std::vector<std::string>{"cppl.compiler.other"});
    CPPL_CHECK(first_finding(outcome).message.find("new-category") != std::string::npos);
    CPPL_CHECK_EQ(outcome.exit_status(), 1);
}

CPPL_TEST(a_configuration_is_read_strictly) {
    CPPL_CHECK(!refused(kConfigHead + "}"));
    CPPL_CHECK(refused(R"({"format": "eslint", "version": 1})"));
    CPPL_CHECK(refused(R"({"format": "cppl-lint-config", "version": 2})"));
    CPPL_CHECK(refused(kConfigHead + R"(, "extends": "x"})"));
    CPPL_CHECK(refused(kConfigHead + R"(, "rules": {"cppl.no-such-rule": "off"}})"));
    CPPL_CHECK(refused(kConfigHead + R"(, "rules": {"cppl.contract.vacuous": "loud"}})"));
    CPPL_CHECK(refused(kConfigHead + R"(, "max_warnings": -1})"));
    CPPL_CHECK(refused(kConfigHead + R"(, "max_warnings": 1.5})"));
    CPPL_CHECK(refused(kConfigHead + R"(, "max_warnings": "3"})"));
    CPPL_CHECK(!refused(kConfigHead + R"(, "max_warnings": 0})"));
    // A suppression always says why, and stays inside the project.
    CPPL_CHECK(refused(kConfigHead + R"(, "suppressions": [{"rule": "cppl.contract.vacuous"}]})"));
    CPPL_CHECK(refused(kConfigHead + R"(, "suppressions": [{"rule": "cppl.contract.vacuous", "reason": "  "}]})"));
    CPPL_CHECK(refused(kConfigHead + R"(, "suppressions": [{"rule": "cppl.contract.vacuous", "reason": "r",)"
                                     R"( "path": "../elsewhere/"}]})"));
    CPPL_CHECK(refused(kConfigHead + R"(, "suppressions": [{"rule": "cppl.contract.vacuous", "reason": "r",)"
                                     R"( "path": "/etc/"}]})"));
    CPPL_CHECK(refused(kConfigHead + R"(, "suppressions": [{"rule": "cppl.contract.vacuous", "reason": "r",)"
                                     R"( "until": "never"}]})"));
    CPPL_CHECK(!refused(kConfigHead + R"(, "suppressions": [{"rule": "cppl.contract.vacuous", "reason": "r",)"
                                      R"( "path": "src/legacy/", "subject": "loops"}]})"));
}

CPPL_TEST(a_refusal_cannot_be_lowered_or_suppressed) {
    CPPL_CHECK(refused(kConfigHead + R"(, "rules": {"cppl.compiler.proof-failure": "warning"}})"));
    CPPL_CHECK(refused(kConfigHead + R"(, "rules": {"cppl.obligation.unresolved": "off"}})"));
    CPPL_CHECK(refused(kConfigHead + R"(, "rules": {"cppl.results.missing": "note"}})"));
    CPPL_CHECK(!refused(kConfigHead + R"(, "rules": {"cppl.compiler.proof-failure": "error"}})"));
    CPPL_CHECK(refused(kConfigHead + R"(, "suppressions": [{"rule": "cppl.compiler.proof-failure", "reason": "r"}]})"));

    // In source, such a comment is itself an error, and the refusal stays.
    files()["/project/src/a.cpp"] = "\n\n\n\n\n// cppl-lint: allow cppl.compiler.proof-failure -- trust me\n"
                                    "int f();\n";
    const Outcome outcome = run({unit(results(proof_failure("o1", "null"), "", ""))});
    CPPL_CHECK_EQ(rules_of(outcome),
                  (std::vector<std::string>{"cppl.lint.suppression-invalid", "cppl.compiler.proof-failure"}));
    CPPL_CHECK(!outcome.findings.back().suppressed.has_value());
    CPPL_CHECK_EQ(outcome.errors, std::size_t{2});
    files().clear();
}

CPPL_TEST(levels_are_configured_per_rule) {
    const std::vector<Unit> units = {unit(results("", claim("contract", "loops", "PROVEN", 4, "true"), ""))};
    const Outcome off = run(units, configured(kConfigHead + R"(, "rules": {"cppl.contract.vacuous": "off"}})"));
    CPPL_CHECK(off.findings.empty());
    const Outcome error = run(units, configured(kConfigHead + R"(, "rules": {"cppl.contract.vacuous": "error"}})"));
    CPPL_CHECK(first_finding(error).level == Level::Error);
    CPPL_CHECK_EQ(error.exit_status(), 1);
}

CPPL_TEST(warnings_past_the_budget_fail_the_run) {
    const std::vector<Unit> units = {unit(results(
        "", claim("contract", "a", "PROVEN", 4, "true") + "," + claim("contract", "b", "PROVEN", 5, "true"), ""))};
    CPPL_CHECK_EQ(run(units).exit_status(), 0);
    CPPL_CHECK_EQ(run(units, configured(kConfigHead + R"(, "max_warnings": 2})")).exit_status(), 0);
    const Outcome over = run(units, configured(kConfigHead + R"(, "max_warnings": 1})"));
    CPPL_CHECK(over.over_budget());
    CPPL_CHECK_EQ(over.exit_status(), 1);
}

CPPL_TEST(a_comment_suppresses_its_own_line_and_the_next_with_its_reason) {
    files()["/project/src/a.cpp"] = "line 1\n"
                                    "// cppl-lint: allow cppl.contract.vacuous -- serves forever by design\n"
                                    "line 3\n"
                                    "void serve() {} // cppl-lint: allow cppl.contract.vacuous -- same\n"
                                    "line 5\n"
                                    "line 6\n"
                                    "// cppl-lint: allow cppl.claim.unsafe -- nothing is unsafe here\n"
                                    "line 8\n";
    const Outcome outcome = run({unit(results("",
                                              claim("contract", "two_below", "PROVEN", 4, "true") + "," +
                                                  claim("contract", "next", "PROVEN", 3, "true") + "," +
                                                  claim("contract", "far", "PROVEN", 6, "true"),
                                              ""))});
    // Line 3 is covered by the comment on line 2, line 4 by its own; line 6 by
    // neither; the comment on line 7 matched nothing.
    CPPL_CHECK_EQ(outcome.suppressed, std::size_t{2});
    CPPL_CHECK_EQ(outcome.warnings, std::size_t{2});
    const Finding* next = nullptr;
    for (const Finding& finding : outcome.findings) {
        if (finding.subject == "next") {
            next = &finding;
        }
    }
    CPPL_CHECK(next != nullptr);
    if (next != nullptr) {
        const Suppressed given = next->suppressed.value_or(Suppressed{});
        CPPL_CHECK_EQ(given.kind, std::string("in-source"));
        CPPL_CHECK_EQ(given.reason, std::string("serves forever by design"));
    }
    const Finding* unused = first(outcome, "cppl.lint.suppression-unused");
    CPPL_CHECK(unused != nullptr);
    if (unused != nullptr) {
        CPPL_CHECK_EQ(unused->location.line, std::uint32_t{7});
    }
    files().clear();
}

CPPL_TEST(a_malformed_suppression_comment_is_an_error) {
    files()["/project/src/a.cpp"] = "// cppl-lint: allow cppl.contract.vacuous\n"
                                    "// cppl-lint: allow cppl.contract.vacuous --   \n"
                                    "// cppl-lint: allow cppl.unknown -- why\n"
                                    "// cppl-lint: please\n"
                                    "// an ordinary comment that mentions cppl-lint later\n";
    const Outcome outcome = run({unit(results("", "", ""))});
    CPPL_CHECK_EQ(rules_of(outcome),
                  (std::vector<std::string>{"cppl.lint.suppression-invalid", "cppl.lint.suppression-invalid",
                                            "cppl.lint.suppression-invalid", "cppl.lint.suppression-invalid"}));
    CPPL_CHECK_EQ(outcome.exit_status(), 1);
    // The second comment has its separator and nothing after it: it is told
    // that the reason is missing, not that it is malformed.
    std::vector<std::string> said;
    said.reserve(outcome.findings.size());
    for (const Finding& finding : outcome.findings) {
        said.push_back(std::to_string(finding.location.line) + " " + finding.message);
    }
    CPPL_CHECK(std::ranges::any_of(said, [](const std::string& line) {
        return line.starts_with("2 ") && line.find("has no reason") != std::string::npos;
    }));
    CPPL_CHECK(std::ranges::any_of(said, [](const std::string& line) {
        return line.starts_with("1 ") && line.find("expected '// cppl-lint: allow") != std::string::npos;
    }));
    files().clear();
}

namespace {

// A vacuous contract on each of lines 1 to `lines` of /project/src/a.cpp.
Unit vacuous_on_every_line(int lines) {
    std::string claims;
    for (int line = 1; line <= lines; ++line) {
        claims += (line == 1 ? "" : ",") + claim("contract", "f" + std::to_string(line), "PROVEN", line, "true");
    }
    return unit(results("", claims, ""));
}

} // namespace

CPPL_TEST(text_that_only_looks_like_a_suppression_suppresses_nothing) {
    // Inside a string or raw string literal, a `/* */` comment, a macro's
    // string, or on the line a comment continues onto, the text is not a
    // suppression comment: it neither hides a finding nor is reported unused.
    files()["/project/src/a.cpp"] = R"src(const char* s = "// cppl-lint: allow cppl.contract.vacuous -- in a string";
const char* r = R"(
// cppl-lint: allow cppl.contract.vacuous -- in a raw string
)";
const char* d = R"x( )" // cppl-lint: allow cppl.contract.vacuous -- after a false end )x";
/* // cppl-lint: allow cppl.contract.vacuous -- in a block comment */
/*
// cppl-lint: allow cppl.contract.vacuous -- in a block comment
*/
const char* e = "\" // cppl-lint: allow cppl.contract.vacuous -- after an escaped quote";
#define NOTE "// cppl-lint: allow cppl.contract.vacuous -- in a macro"
const char* n = NOTE;
// a comment that goes on \
cppl-lint: allow cppl.contract.vacuous -- on the line it goes on to
const char* t = "a string that goes on \
// cppl-lint: allow cppl.contract.vacuous -- in a string spliced";
int last;
)src";
    const Outcome outcome = run({vacuous_on_every_line(17)});
    CPPL_CHECK_EQ(outcome.suppressed, std::size_t{0});
    CPPL_CHECK_EQ(outcome.warnings, std::size_t{17});
    CPPL_CHECK(std::ranges::all_of(outcome.findings,
                                   [](const Finding& finding) { return finding.rule == "cppl.contract.vacuous"; }));
    files().clear();
}

CPPL_TEST(a_suppression_after_text_like_a_comment_or_a_quote_still_suppresses) {
    // Each comment covers the line after it; what comes before the comment on
    // its own line must not hide it, nor be taken for the start of a literal.
    files()["/project/src/a.cpp"] =
        R"src(int n = 1'000; // cppl-lint: allow cppl.contract.vacuous -- after a digit separator
int a;
char q = '"'; // cppl-lint: allow cppl.contract.vacuous -- after a quote character
int b;
const char* url = "http://example.com"; // cppl-lint: allow cppl.contract.vacuous -- after a URL
int c;
const char* raw = R"(")"; // cppl-lint: allow cppl.contract.vacuous -- after a raw string
int d;
char32_t e = U'\''; // cppl-lint: allow cppl.contract.vacuous -- after an escaped quote
int f;
/* a block comment */ // cppl-lint: allow cppl.contract.vacuous -- after a block comment
int g;
)src";
    std::string claims;
    for (const int line : {2, 4, 6, 8, 10, 12}) {
        claims += (line == 2 ? "" : ",") + claim("contract", "f" + std::to_string(line), "PROVEN", line, "true");
    }
    const Outcome outcome = run({unit(results("", claims, ""))});
    CPPL_CHECK_EQ(outcome.suppressed, std::size_t{6});
    CPPL_CHECK_EQ(outcome.warnings, std::size_t{0});
    CPPL_CHECK(first(outcome, "cppl.lint.suppression-unused") == nullptr);
    files().clear();
}

CPPL_TEST(a_suppression_on_a_macro_definition_does_not_reach_where_it_is_expanded) {
    // A comment is gone before a macro expands, so the one on the definition
    // covers only the definition's lines, and the finding where the macro is
    // used stays.
    files()["/project/src/a.cpp"] = "#define FOREVER for (;;) {} // cppl-lint: allow cppl.contract.vacuous -- defined\n"
                                    "\n"
                                    "\n"
                                    "void serve() {\n"
                                    "    FOREVER\n"
                                    "}\n";
    const Outcome outcome = run({unit(results("", claim("contract", "serve", "PROVEN", 5, "true"), ""))});
    CPPL_CHECK_EQ(outcome.suppressed, std::size_t{0});
    const Finding* vacuous = first(outcome, "cppl.contract.vacuous");
    CPPL_CHECK(vacuous != nullptr);
    if (vacuous != nullptr) {
        CPPL_CHECK(!vacuous->suppressed.has_value());
    }
    const Finding* unused = first(outcome, "cppl.lint.suppression-unused");
    CPPL_CHECK(unused != nullptr);
    if (unused != nullptr) {
        CPPL_CHECK_EQ(unused->location.line, std::uint32_t{1});
    }
    files().clear();
}

CPPL_TEST(a_configured_suppression_matches_rule_path_and_subject) {
    const std::vector<Unit> units = {unit(results(
        "", claim("contract", "loops", "PROVEN", 4, "true") + "," + claim("contract", "other", "PROVEN", 5, "true"),
        ""))};
    const Outcome outcome = run(units, configured(kConfigHead + R"(, "suppressions": [)"
                                                                R"({"rule": "cppl.contract.vacuous", "path": "src/",)"
                                                                R"( "subject": "loops", "reason": "a server loop"},)"
                                                                R"({"rule": "cppl.contract.vacuous", "path": "test/",)"
                                                                R"( "reason": "never matches"}]})"));
    CPPL_CHECK_EQ(outcome.suppressed, std::size_t{1});
    // "other" is reported; the second suppression matched nothing.
    CPPL_CHECK_EQ(outcome.warnings, std::size_t{2});
    const Finding* unused = first(outcome, "cppl.lint.suppression-unused");
    CPPL_CHECK(unused != nullptr);
    if (unused != nullptr) {
        CPPL_CHECK(unused->message.find("test/") != std::string::npos);
    }
    const Finding* loops = first(outcome, "cppl.contract.vacuous");
    CPPL_CHECK(loops != nullptr);
    if (loops != nullptr) {
        CPPL_CHECK_EQ(loops->subject, std::string("loops"));
        CPPL_CHECK_EQ(loops->suppressed.value_or(Suppressed{}).kind, std::string("external"));
    }
}

CPPL_TEST(the_same_documents_give_the_same_output_in_any_order) {
    const Unit first_unit = unit(results(proof_failure("o1", "null"), claim("contract", "a", "PROVEN", 4, "true"), ""));
    Unit second_unit = unit(results("", claim("law", "assumed", "TRUSTED", 2), ""));
    second_unit.source = "/project/src/b.cpp";
    const std::string forward = render_json(run({first_unit, second_unit}), kRoot).dump();
    const std::string backward = render_json(run({second_unit, first_unit}), kRoot).dump();
    CPPL_CHECK_EQ(forward, backward);
    CPPL_CHECK_EQ(render_sarif(run({first_unit, second_unit}), kRoot, "1.2.0").dump(),
                  render_sarif(run({second_unit, first_unit}), kRoot, "1.2.0").dump());
}

CPPL_TEST(a_path_is_shown_relative_to_the_project_and_cannot_drive_a_terminal) {
    CPPL_CHECK_EQ(percent_decoded("a%20b%25c%zz%4"), std::string("a b%c%zz%4"));
    CPPL_CHECK_EQ(shown_path("/project/src/a.cpp", kRoot), std::string("src/a.cpp"));
    CPPL_CHECK_EQ(shown_path("/project/src/../src/a.cpp", kRoot), std::string("src/a.cpp"));
    CPPL_CHECK_EQ(shown_path("/elsewhere/a.cpp", kRoot), std::string("/elsewhere/a.cpp"));
    CPPL_CHECK_EQ(shown_path("/project/a\x1b[31m.cpp", kRoot), std::string("a%1B[31m.cpp"));
    CPPL_CHECK_EQ(shown_path("/project/100%.cpp", kRoot), std::string("100%25.cpp"));
}

CPPL_TEST(text_output_states_each_finding_and_the_totals) {
    const Outcome outcome = run({unit(results(proof_failure("o1", R"([{"name": "x", "type": "int", "value": "-1"}])"),
                                              claim("contract", "f", "UNRESOLVED", 3), ""))});
    const std::string text = render_text(outcome, kRoot);
    CPPL_CHECK(text.find("src/a.cpp:7:5: error: postcondition may not hold [cppl.compiler.proof-failure]\n") !=
               std::string::npos);
    CPPL_CHECK(text.find("  counterexample: x = -1\n") != std::string::npos);
    CPPL_CHECK(text.find("1 error(s), 0 warning(s), 0 note(s), 0 suppressed\n") != std::string::npos);
    CPPL_CHECK(text.find("claims: UNRESOLVED 1") != std::string::npos);
}

CPPL_TEST(json_output_is_a_versioned_document) {
    const Outcome outcome = run({unit(results(proof_failure("o1", "null"), "", ""))});
    const Value document = render_json(outcome, kRoot);
    CPPL_CHECK_EQ(document.find_string("format").value_or(""), std::string("cppl-lint"));
    CPPL_CHECK_EQ(document.find_number("version").value_or(-1.0), 1.0);
    CPPL_CHECK_EQ(document.find_number("exit_status").value_or(-1.0), 1.0);
    const Value& finding = document.find("findings")->as_array().front();
    CPPL_CHECK_EQ(finding.find_string("rule").value_or(""), std::string("cppl.compiler.proof-failure"));
    CPPL_CHECK_EQ(finding.find_string("resolution").value_or(""), std::string("inconclusive"));
    CPPL_CHECK(finding.find("counterexample")->is_null());
    CPPL_CHECK_EQ(finding.find("location")->find_string("file").value_or(""), std::string("src/a.cpp"));
    CPPL_CHECK_EQ(finding.find_string("fingerprint").value_or("").size(), std::size_t{64});
}

CPPL_TEST(sarif_output_names_every_rule_and_places_results_under_the_project) {
    files()["/project/src/a.cpp"] = "// cppl-lint: allow cppl.contract.vacuous -- a server loop\n"
                                    "void serve();\n";
    Unit elsewhere = unit(results("", claim("contract", "loops", "PROVEN", 2, "true"), ""));
    Unit outside = unit(results(proof_failure("o1", "null"), "", ""));
    std::string text = proof_failure("o1", "null");
    text.replace(text.find("/project/src/a.cpp"), 18, "/elsewhere/b%20c.cpp");
    outside.results = results(text, "", "");
    const Value log = render_sarif(run({elsewhere, outside}), kRoot, "1.2.0");
    CPPL_CHECK_EQ(log.find_string("version").value_or(""), std::string("2.1.0"));
    const Value& run_entry = log.find("runs")->as_array().front();
    const Value& driver = *run_entry.find("tool")->find("driver");
    CPPL_CHECK_EQ(driver.find("rules")->as_array().size(), rules().size());
    CPPL_CHECK_EQ(run_entry.find("originalUriBaseIds")->find("PROJECTROOT")->find_string("uri").value_or(""),
                  std::string("file:///project/"));
    const auto& found = run_entry.find("results")->as_array();
    CPPL_CHECK_EQ(found.size(), std::size_t{2});
    for (const Value& result : found) {
        const std::string rule = result.find_string("ruleId").value_or("");
        // A missing index reads as one past the last rule, which names none.
        const double index = result.find_number("ruleIndex").value_or(static_cast<double>(rules().size()));
        const bool indexed = index >= 0 && index < static_cast<double>(rules().size());
        CPPL_CHECK(indexed);
        if (indexed) {
            CPPL_CHECK_EQ(std::string(rules()[static_cast<std::size_t>(index)].id), rule);
        }
        const Value& artifact =
            *result.find("locations")->as_array().front().find("physicalLocation")->find("artifactLocation");
        if (rule == "cppl.contract.vacuous") {
            CPPL_CHECK_EQ(artifact.find_string("uri").value_or(""), std::string("src/a.cpp"));
            CPPL_CHECK_EQ(artifact.find_string("uriBaseId").value_or(""), std::string("PROJECTROOT"));
            const Value& suppression = result.find("suppressions")->as_array().front();
            CPPL_CHECK_EQ(suppression.find_string("kind").value_or(""), std::string("inSource"));
            CPPL_CHECK_EQ(suppression.find_string("justification").value_or(""), std::string("a server loop"));
        } else {
            CPPL_CHECK_EQ(artifact.find_string("uri").value_or(""), std::string("file:///elsewhere/b%20c.cpp"));
            CPPL_CHECK(artifact.find("uriBaseId") == nullptr);
            CPPL_CHECK_EQ(result.find_string("level").value_or(""), std::string("error"));
        }
    }
    files().clear();
}

CPPL_TEST(the_format_is_one_of_three_words) {
    CPPL_CHECK(parse_format("text") == Format::Text);
    CPPL_CHECK(parse_format("json") == Format::Json);
    CPPL_CHECK(parse_format("sarif") == Format::Sarif);
    CPPL_CHECK(!parse_format("xml").has_value());
}

CPPL_TEST(a_claim_resting_on_trusted_laws_or_unsafe_code_is_reported_with_what_it_rests_on) {
    const Outcome outcome = run({reported(
        results("", "", ""),
        report(proven("law", "bound_again", 20, premise("sensor_identity", 3) + "," + premise("device_bound", 4)) +
                   "," +
                   proven("contract", "clamped", 30, "",
                          R"({"location": )" + located("/project/src/a.cpp", 32) + R"(, "direct": true})") +
                   "," + proven("contract", "outright", 40),
               trusted_law("sensor_identity", "proposition", true, 3) + "," +
                   trusted_law("device_bound", "proposition", true, 4)))});
    const Finding* trusted = first(outcome, "cppl.claim.rests-on-trusted");
    CPPL_CHECK(trusted != nullptr);
    if (trusted != nullptr) {
        CPPL_CHECK_EQ(trusted->subject, std::string("bound_again"));
        CPPL_CHECK_EQ(trusted->related.size(), std::size_t{2});
        if (!trusted->related.empty()) {
            CPPL_CHECK(trusted->related.front().message.find("sensor_identity") != std::string::npos);
            CPPL_CHECK_EQ(trusted->related.front().location.line, std::uint32_t{3});
        }
    }
    const Finding* unsafe = first(outcome, "cppl.claim.rests-on-unsafe");
    CPPL_CHECK(unsafe != nullptr);
    if (unsafe != nullptr) {
        CPPL_CHECK_EQ(unsafe->subject, std::string("clamped"));
        CPPL_CHECK_EQ(unsafe->related.size(), std::size_t{1});
        CPPL_CHECK(!unsafe->related.empty());
        if (!unsafe->related.empty()) {
            CPPL_CHECK_EQ(unsafe->related.front().location.line, std::uint32_t{32});
        }
    }
    CPPL_CHECK_EQ(outcome.proven_under_trusted, std::size_t{1});
    // A claim proven outright, with nothing trusted or unsafe under it, gives
    // nothing.
    for (const Finding& finding : outcome.findings) {
        CPPL_CHECK(finding.subject != "outright");
    }
}

CPPL_TEST(only_a_trusted_proposition_nothing_rests_on_is_unused) {
    const Outcome outcome =
        run({reported(results("", "", ""), report("", trusted_law("used_one", "proposition", true, 3) + "," +
                                                          trusted_law("never_used", "proposition", false, 4) + "," +
                                                          trusted_law("device_window", "memory", false, 5)))});
    std::vector<std::string> unused;
    for (const Finding& finding : outcome.findings) {
        if (finding.rule == "cppl.trust.unused") {
            unused.push_back(finding.subject);
        }
    }
    // A memory proposition is always written unused: nothing can rest on one.
    CPPL_CHECK_EQ(unused, (std::vector<std::string>{"never_used"}));
}

CPPL_TEST(a_proven_law_or_proof_is_unused_only_when_no_linted_unit_names_it) {
    // `used_law` is named by a dependency of another unit, recorded with the
    // kind "proof" as the compiler records a Law a proof is chained from.
    const Unit first_unit =
        reported(results("", "", ""), report(proven("law", "used_law", 3) + "," + proven("law", "lonely_law", 4) + "," +
                                                 proven("proof", "lonely_proof", 5),
                                             ""));
    Unit second_unit =
        reported(results("", "", ""), report(proven("proof", "user", 6, "", "", uses("proof", "used_law")), ""));
    second_unit.source = "/project/src/b.cpp";
    const Outcome outcome = run({first_unit, second_unit});
    std::vector<std::string> unused;
    for (const Finding& finding : outcome.findings) {
        if (finding.rule == "cppl.law.unused" || finding.rule == "cppl.proof.unused") {
            unused.push_back(finding.rule + " " + finding.subject);
        }
    }
    CPPL_CHECK_EQ(unused, (std::vector<std::string>{"cppl.law.unused lonely_law", "cppl.proof.unused lonely_proof",
                                                    "cppl.proof.unused user"}));
}

CPPL_TEST(a_unit_that_verifies_without_a_trust_report_is_an_error) {
    Unit verified = unit(results("", "", ""));
    verified.report_failure = "'cppl trust-report' exited 1 without a document";
    const Outcome outcome = run({verified});
    const Finding* missing = first(outcome, "cppl.results.missing");
    CPPL_CHECK(missing != nullptr);
    if (missing != nullptr) {
        CPPL_CHECK(missing->message.find("no trust report") != std::string::npos);
    }
    CPPL_CHECK(!outcome.complete);
    CPPL_CHECK_EQ(outcome.exit_status(), 1);
}

CPPL_TEST(a_run_over_some_sources_judges_nothing_only_the_whole_project_can_show) {
    // A Law nothing in the run uses, a stale comment and a stale configured
    // suppression: over the project each is a finding; over some sources it is
    // not, since the use or the match may be in a source not linted. What
    // suppressions match still applies, and an invalid comment is still an
    // error.
    files()["/project/src/a.cpp"] = "line 1\n"
                                    "// cppl-lint: allow cppl.claim.unsafe -- nothing is unsafe here\n"
                                    "// cppl-lint: allow cppl.contract.vacuous\n"
                                    "line 4\n"
                                    "line 5\n";
    const std::vector<Unit> units = {reported(results("", claim("contract", "loops", "PROVEN", 5, "true"), ""),
                                              report(proven("law", "lonely_law", 4), ""))};
    const Config config = configured(kConfigHead + R"(, "max_warnings": 0, "suppressions": [)"
                                                   R"({"rule": "cppl.contract.vacuous", "path": "src/",)"
                                                   R"( "subject": "loops", "reason": "a server loop"},)"
                                                   R"({"rule": "cppl.claim.trusted", "reason": "elsewhere"}]})");
    const Outcome project = lint::lint(units, config, kRoot, {.scope = Scope::Project, .reader = from_files});
    const Outcome sources = lint::lint(units, config, kRoot, {.scope = Scope::Sources, .reader = from_files});
    files().clear();
    const auto count = [](const Outcome& outcome, std::string_view rule) {
        return std::ranges::count_if(outcome.findings, [&](const Finding& finding) { return finding.rule == rule; });
    };
    CPPL_CHECK_EQ(count(project, "cppl.law.unused"), 1);
    CPPL_CHECK_EQ(count(project, "cppl.lint.suppression-unused"), 2);
    CPPL_CHECK(project.over_budget());
    for (const Finding& finding : sources.findings) {
        const Rule* rule = find_rule(finding.rule);
        CPPL_CHECK(rule != nullptr);
        if (rule != nullptr) {
            CPPL_CHECK(!rule->project);
        }
    }
    CPPL_CHECK_EQ(count(sources, "cppl.lint.suppression-invalid"), 1);
    CPPL_CHECK_EQ(sources.suppressed, std::size_t{1});
    CPPL_CHECK_EQ(sources.warnings, std::size_t{0});
    CPPL_CHECK(!sources.over_budget());
    // Only the rules judged over the project are left out.
    std::vector<std::string> project_only;
    for (const Rule& rule : rules()) {
        if (rule.project) {
            project_only.emplace_back(rule.id);
        }
    }
    CPPL_CHECK_EQ(project_only,
                  (std::vector<std::string>{"cppl.law.unused", "cppl.proof.unused", "cppl.lint.suppression-unused"}));
}

CPPL_TEST(a_document_reports_an_error_only_when_an_entry_is_one) {
    const std::string warning = R"({"severity": "warning", "category": "style", "location": )" +
                                located("/project/src/a.cpp", 3) + R"(, "message": "layout", "notes": []})";
    CPPL_CHECK(!reports_error(results("", "", "")));
    CPPL_CHECK(!reports_error(results(warning, "", "")));
    CPPL_CHECK(reports_error(results(warning + "," + proof_failure("o1", "null"), "", "")));
    bool refused_entry = false;
    try {
        static_cast<void>(reports_error(results(R"({"category": "style"})", "", "")));
    } catch (const Failure&) {
        refused_entry = true;
    }
    CPPL_CHECK(refused_entry);
}

CPPL_TEST(suppressions_are_read_from_the_text_the_reader_gives_not_the_file) {
    // An editor's text, not saved: the comment is not in any file.
    const std::string held = "line 1\n// cppl-lint: allow cppl.contract.vacuous -- not saved yet\nline 3\n";
    std::size_t reads = 0;
    const SourceReader editor = [&held, &reads](const std::filesystem::path& file) -> std::optional<std::string> {
        ++reads;
        return std::filesystem::path(file).filename() == "a.cpp" ? std::optional<std::string>(held) : std::nullopt;
    };
    const std::vector<Unit> units{unit(results("", claim("contract", "next", "PROVEN", 3, "true"), ""))};
    const Outcome saved = lint::lint(units, {}, kRoot, {.reader = from_files});
    const Outcome unsaved = lint::lint(units, {}, kRoot, {.reader = editor});
    CPPL_CHECK_EQ(saved.suppressed, std::size_t{0});
    CPPL_CHECK_EQ(saved.warnings, std::size_t{1});
    CPPL_CHECK_EQ(unsaved.suppressed, std::size_t{1});
    CPPL_CHECK_EQ(unsaved.warnings, std::size_t{0});
    CPPL_CHECK_EQ(first_finding(unsaved).suppressed.value_or(Suppressed{}).reason, std::string("not saved yet"));
    // Each file is read once, however many findings it holds.
    CPPL_CHECK_EQ(reads, std::size_t{1});
}
