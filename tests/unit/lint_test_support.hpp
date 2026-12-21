#pragma once

// The documents the lint tests (devtools_lint_test, devtools_lint_runs_test)
// are written with: compiler documents shaped as the compiler writes them, a
// project at /project and the sources its findings are in.

#include "cppl/devtools/files.hpp"
#include "cppl/devtools/lint.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/json/json.hpp"
#include "cppl/testing/test.hpp"

#include <filesystem>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace lint_test_detail {

using namespace cppl::devtools;
using namespace cppl::devtools::lint;
using cppl::json::Value;

inline const std::filesystem::path kRoot = "/project";

// The sources a test's findings are in, by absolute path.
inline std::map<std::string, std::string>& files() {
    static std::map<std::string, std::string> sources;
    return sources;
}

inline std::optional<std::string> from_files(const std::filesystem::path& file) {
    const auto found = files().find(file.generic_string());
    if (found == files().end()) {
        return std::nullopt;
    }
    return found->second;
}

inline std::string located(std::string_view file, int line) {
    return R"({"file": ")" + std::string(file) + R"(", "line": )" + std::to_string(line) + R"(, "column": 5})";
}

// A `cppl-diagnostics-1` document with the given arrays.
inline Value results(const std::string& diagnostics, const std::string& claims, const std::string& obligations,
                     bool complete = true) {
    return parse_document(R"({"schema": "cppl-diagnostics-1", "command": "check", "complete": )" +
                          std::string(complete ? "true" : "false") + R"(, "diagnostics": [)" + diagnostics +
                          R"(], "claims": [)" + claims + R"(], "obligations": [)" + obligations +
                          R"(], "selection_found": true})");
}

inline std::string proof_failure(std::string_view obligation, std::string_view counterexample) {
    return R"({"severity": "error", "category": "proof-failure", "location": )" + located("/project/src/a.cpp", 7) +
           R"(, "message": "postcondition may not hold", "notes": [], "obligation": ")" + std::string(obligation) +
           R"(", "status": "UNRESOLVED", "reason": "no proof found", "goal": "result >= 0", "counterexample": )" +
           std::string(counterexample) + "}";
}

inline std::string claim(std::string_view kind, std::string_view subject, std::string_view status, int line,
                         std::string_view vacuous = "null") {
    return R"({"kind": ")" + std::string(kind) + R"(", "subject": ")" + std::string(subject) + R"(", "location": )" +
           located("/project/src/a.cpp", line) + R"(, "status": )" +
           (status.empty() ? std::string("null") : "\"" + std::string(status) + "\"") +
           R"(, "identity": null, "correctness": null, "vacuous": )" + std::string(vacuous) + R"(, "obligations": []})";
}

inline std::string obligation(std::string_view id, std::string_view status) {
    return R"({"id": ")" + std::string(id) + R"(", "memory_assumption_id": null, "claim": null, "origin": "ensures",)" +
           R"( "subject": "f", "location": )" + located("/project/src/a.cpp", 9) + R"(, "status": ")" +
           std::string(status) + R"(", "strategy": null, "reason": "no proof found", "binders": [],)" +
           R"( "assumptions": [], "to_prove": null, "counterexample": null, "hypotheses": [], "goal": "g",)" +
           R"( "conclusion": null, "context": [], "trusted_laws": [], "library_models": [], "unsafe_blocks": [],)" +
           R"( "runtime_validations": [], "default_floating_environment": false, "imports": []})";
}

inline Unit unit(Value document) {
    return Unit{.source = "/project/src/a.cpp", .results = std::move(document), .failure = {}, .trust_report = {}};
}

inline Outcome run(const std::vector<Unit>& units, const Config& config = {}) {
    return lint::lint(units, config, kRoot, {.reader = from_files});
}

inline Config configured(const std::string& text) {
    return parse_config(parse_document(text));
}

inline bool refused(const std::string& text) {
    try {
        static_cast<void>(configured(text));
    } catch (const Failure&) {
        return true;
    }
    return false;
}

// The first finding, or an empty one when there is none: a check that fails
// then reports, rather than ending the run by reading past the end.
inline const Finding& first_finding(const Outcome& outcome) {
    static const Finding none;
    CPPL_CHECK(!outcome.findings.empty());
    return outcome.findings.empty() ? none : outcome.findings.front();
}

inline std::vector<std::string> rules_of(const Outcome& outcome) {
    std::vector<std::string> out;
    out.reserve(outcome.findings.size());
    for (const Finding& finding : outcome.findings) {
        out.push_back(finding.rule);
    }
    return out;
}

inline const Finding* first(const Outcome& outcome, std::string_view rule) {
    for (const Finding& finding : outcome.findings) {
        if (finding.rule == rule) {
            return &finding;
        }
    }
    return nullptr;
}

inline const std::string kConfigHead = R"({"format": "cppl-lint-config", "version": 1)";

// A trust report (compiler/driver/src/trust_report.cpp) with the given claims
// and trusted Laws; the records are shaped as the compiler writes them for
// tests/fixtures/trust_closure.cpp and unsafe_boundary.cpp.
inline Value report(const std::string& claims, const std::string& trusted) {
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

inline const std::string kIdentity = std::string(64, 'a');

// A proven claim of the report: the trusted Laws, unsafe blocks and proof
// dependencies are JSON arrays as written.
inline std::string proven(std::string_view kind, std::string_view subject, int line, const std::string& trusted = "",
                          const std::string& unsafe = "", const std::string& dependencies = "") {
    return R"({"kind": ")" + std::string(kind) + R"(", "subject": ")" + std::string(subject) +
           R"(", "symbol": null, "location": )" + located("/project/src/a.cpp", line) + R"(, "identity": ")" +
           kIdentity + R"(", "status": "PROVEN", "correctness": null, "vacuous": null, "assumption_free": )" +
           (trusted.empty() ? "true" : "false") + R"(, "trusted_closure_empty": )" +
           (trusted.empty() ? "true" : "false") + R"(, "trusted_laws": [)" + trusted + R"(], "unsafe_blocks": [)" +
           unsafe + R"(], "library_models": [], "floating_environment": null, "runtime_checks": [],)" +
           R"( "imported_contracts": [], "proof_dependencies": [)" + dependencies + "]}";
}

inline std::string premise(std::string_view name, int line) {
    return R"({"name": ")" + std::string(name) + R"(", "location": )" + located("/project/src/a.cpp", line) +
           R"(, "identity": ")" + kIdentity + R"(", "direct": true})";
}

inline std::string uses(std::string_view kind, std::string_view name) {
    return R"({"kind": ")" + std::string(kind) + R"(", "name": ")" + std::string(name) + R"(", "location": )" +
           located("/project/src/a.cpp", 1) + "}";
}

inline std::string trusted_law(std::string_view name, std::string_view kind, bool used, int line) {
    const bool memory = kind == "memory";
    return R"({"name": ")" + std::string(name) + R"(", "location": )" + located("/project/src/a.cpp", line) +
           R"(, "identity": ")" + kIdentity + R"(", "status": "TRUSTED", "kind": ")" + std::string(kind) +
           R"(", "proposition": )" + (memory ? "null" : R"x("forall u32. Eq<u32>(#0, #0)")x") + R"(, "admits": )" +
           (memory ? R"x("readable(p, n)")x" : "null") + R"(, "used": )" + (used ? "true" : "false") + "}";
}

inline Unit reported(Value document, Value trust) {
    Unit out = unit(std::move(document));
    out.trust_report = std::move(trust);
    return out;
}

} // namespace lint_test_detail
