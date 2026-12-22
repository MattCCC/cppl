#include "cppl/lsp/buffer_lint.hpp"

#include "cppl/devtools/lint.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/buffer_compile.hpp"
#include "cppl/lsp/diagnostic_codes.hpp"
#include "cppl/lsp/linter.hpp"
#include "cppl/lsp/position.hpp"
#include "cppl/lsp/protocol.hpp"

#include <algorithm>
#include <array>
#include <exception>
#include <filesystem>
#include <iterator>
#include <optional>
#include <string>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::lsp {

namespace lint = devtools::lint;

namespace {

// A path made absolute and lexically normal, without a trailing separator, so
// a root and the files under it compare element by element.
std::filesystem::path normal(const std::filesystem::path& path) {
    std::error_code error;
    std::filesystem::path absolute = std::filesystem::absolute(path, error);
    if (error) {
        absolute = path;
    }
    absolute = absolute.lexically_normal();
    if (absolute.has_relative_path() && absolute.filename().empty()) {
        absolute = absolute.parent_path();
    }
    return absolute;
}

bool holds(const std::filesystem::path& root, const std::filesystem::path& file) {
    auto at = file.begin();
    for (const std::filesystem::path& part : root) {
        if (at == file.end() || *at != part) {
            return false;
        }
        ++at;
    }
    return true;
}

} // namespace

std::filesystem::path lint_root(const std::string& path, const std::vector<std::filesystem::path>& roots) {
    const std::filesystem::path file = normal(path);
    std::filesystem::path found;
    for (const std::filesystem::path& given : roots) {
        const std::filesystem::path root = normal(given);
        if (holds(root, file) && std::distance(root.begin(), root.end()) > std::distance(found.begin(), found.end())) {
            found = root;
        }
    }
    return found.empty() ? file.parent_path() : found;
}

BufferLint lint_buffer(const std::string& path, const std::string& text, const std::filesystem::path& root,
                       const driver::BufferCompileOutcome& outcome, const diagnostics::Engine& engine) {
    BufferLint out;
    // Ordinary C++ is not C++L's to lint, as `cppl-dev lint` has nothing to say
    // of it either.
    if (!outcome.has_cppl) {
        return out;
    }
    out.ran = true;
    const std::filesystem::path document = normal(path);
    lint::Options options{
        .scope = lint::Scope::Sources,
        .trust_reports = false,
        .state_not_checked = true,
        .reader = [&document, &text](const std::filesystem::path& file) -> std::optional<std::string> {
            // The document as the editor holds it; any other
            // file as it is saved.
            if (normal(file) == document) {
                return text;
            }
            return lint::read_source(file);
        }};
    try {
        lint::Config config;
        const std::filesystem::path configured = root / "cppl-lint.json";
        std::error_code error;
        if (std::filesystem::is_regular_file(configured, error)) {
            config = lint::load_config(configured);
        }
        out.levels = config.levels;
        // Named as the compile names it, so what is placed on the unit is
        // placed in the document.
        const std::array units{lint::Unit{.source = path,
                                          .results = devtools::parse_document(driver::check_json(outcome, engine)),
                                          .failure = {},
                                          .trust_report = {},
                                          .report_failure = {}}};
        out.outcome = lint::lint(units, config, root, options);
    } catch (const std::exception& refused) {
        out.failure = refused.what();
    }
    return out;
}

namespace {

diagnostics::Severity severity(lint::Level level) {
    switch (level) {
        case lint::Level::Error:
            return diagnostics::Severity::Error;
        case lint::Level::Warning:
            return diagnostics::Severity::Warning;
        case lint::Level::Note:
        case lint::Level::Off:
            break;
    }
    return diagnostics::Severity::Note;
}

// The finding the run made of `diagnostic`: under its category's rule, where
// it is and saying what it says, as the linter reads it from the document.
const lint::Finding* finding_of(const BufferLint& lint, const diagnostics::Diagnostic& diagnostic, std::string& rule) {
    const std::string category = diagnostics::describe(diagnostic.category);
    const lint::Rule* known = lint::compiler_rule(category);
    rule = known == nullptr ? "cppl.compiler.other" : std::string(known->id);
    const std::string message =
        known == nullptr ? diagnostic.message + " [category '" + category + "']" : diagnostic.message;
    const auto found = std::ranges::find_if(lint.outcome.findings, [&](const lint::Finding& finding) {
        return finding.rule == rule && finding.message == message &&
               finding.location.file == diagnostic.location.file && finding.location.line == diagnostic.location.line &&
               finding.location.column == diagnostic.location.column;
    });
    return found == lint.outcome.findings.end() ? nullptr : &*found;
}

} // namespace

void configure_diagnostics(const BufferLint& lint, std::vector<diagnostics::Diagnostic>& diagnostics) {
    if (!lint.ran || !lint.failure.empty()) {
        return;
    }
    std::vector<diagnostics::Diagnostic> kept;
    kept.reserve(diagnostics.size());
    for (diagnostics::Diagnostic& diagnostic : diagnostics) {
        std::string rule;
        if (const lint::Finding* finding = finding_of(lint, diagnostic, rule)) {
            if (finding->suppressed.has_value()) {
                continue;
            }
            diagnostic.severity = severity(finding->level);
        } else if (const auto level = lint.levels.find(rule); level != lint.levels.end() &&
                                                              level->second == lint::Level::Off &&
                                                              diagnostic.severity != diagnostics::Severity::Error) {
            // A refusal is never turned off: `cppl-lint.json` cannot say so.
            continue;
        }
        kept.push_back(std::move(diagnostic));
    }
    diagnostics = std::move(kept);
}

void add_lint_diagnostics(const BufferLint& lint, const Linter& linter, const PositionMapper& mapper,
                          const PublishedDocument& document, std::vector<Diagnostic>& out) {
    if (!lint.failure.empty()) {
        Diagnostic unavailable;
        unavailable.severity = DiagnosticSeverity::Warning;
        unavailable.code = std::string(diagnostic_codes::lint_unavailable);
        unavailable.source = "cppl-lint";
        unavailable.message = "lint findings are not shown: " + lint.failure;
        out.push_back(std::move(unavailable));
        return;
    }
    for (const lint::Finding& finding : lint.outcome.findings) {
        const lint::Rule* rule = lint::find_rule(finding.rule);
        if (finding.suppressed.has_value() || (rule != nullptr && rule->origin == lint::Origin::Compiler)) {
            continue;
        }
        out.push_back(linter.convert_finding(finding, mapper, document));
    }
}

} // namespace cppl::lsp
