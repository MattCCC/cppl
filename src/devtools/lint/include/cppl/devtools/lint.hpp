#pragma once

// `cppl-dev lint`: findings about a project's C++L, read from what the compiler
// already wrote of it (tools/cppl-dev/README.md, "Linting"). A client of the
// compiler's documents: `cppl check --cppl-json` (docs/DEVELOPER_GUIDE.md,
// "Reading verification results as JSON") and the trust report
// (docs/TRUST.md 36). It parses no C++L and decides nothing about a proof. A
// finding restates what a document records, with a stable code, a level a
// project may configure and, where one is known, what to do about it.
//
// The compiler's own errors stay errors: no configuration lowers one, and no
// suppression hides one (AGENTS.md 4, 23).

#include "cppl/json/json.hpp"

#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <functional>
#include <map>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::devtools::lint {

enum class Level : std::uint8_t {
    Off,
    Note,
    Warning,
    Error,
};

[[nodiscard]] std::string_view describe(Level level);
[[nodiscard]] std::optional<Level> parse_level(std::string_view text);

// Who states what a rule reports.
enum class Origin : std::uint8_t {
    // A diagnostic the compiler reported, passed through under a code.
    Compiler,
    // A record of a compiler document that the linter reports on its own.
    Record,
    // About the linter's own input: its configuration and suppressions.
    Linter,
};

struct Rule {
    std::string_view id;
    // The level a finding has unless the configuration says otherwise. For a
    // compiler rule, the level of the diagnostic itself.
    Level level;
    Origin origin;
    // A refusal: its findings are errors that no configuration lowers or
    // suppresses. A compiler diagnostic that is an error is treated the same.
    bool fixed;
    std::string_view summary;
    std::string_view remediation;
    // Judged only over the whole project: what such a finding says is missing,
    // a use or a match, may be in a source the run did not lint.
    bool project = false;
    // Read from a unit's trust report, so judged only by a run given the
    // reports (Options::trust_reports).
    bool report = false;
};

// Every rule, in a fixed order. Codes are stable: a code is never reused for
// another meaning, and a removed rule's code is not given to a new one.
[[nodiscard]] std::span<const Rule> rules();
[[nodiscard]] const Rule* find_rule(std::string_view id);

// The code under which the compiler's diagnostics of a category are reported,
// `cppl.compiler.<category>`, or none for a category this linter does not know.
[[nodiscard]] const Rule* compiler_rule(std::string_view category);

struct Location {
    // As the compiler wrote it, decoded from its percent encoding.
    std::string file;
    std::uint32_t line = 0;
    std::uint32_t column = 0;

    [[nodiscard]] bool valid() const {
        return !file.empty() && line > 0;
    }
    friend auto operator<=>(const Location&, const Location&) = default;
};

struct Related {
    std::string message;
    Location location;
};

struct Assignment {
    std::string name;
    std::string type;
    std::string value;
};

struct Suppressed {
    // "in-source" for a comment in the file, "external" for the configuration.
    std::string kind;
    std::string reason;
};

struct Finding {
    std::string rule;
    Level level = Level::Error;
    std::string message;
    Location location;
    std::vector<Related> related;
    // What the finding is about: a claim's subject, an obligation's ID or a
    // trusted Law's name. Empty when the compiler named nothing.
    std::string subject;
    // The compiler's own status for it, verbatim (PROVEN, TRUSTED, ...), or empty.
    std::string status;
    // For an obligation that is not proven: "refuted" when the compiler found
    // values that falsify its goal, "inconclusive" when it found none. Never a
    // verdict of its own: no counterexample found proves nothing (AGENTS.md 19).
    std::string resolution;
    std::optional<std::vector<Assignment>> counterexample;
    std::string remediation;
    std::optional<Suppressed> suppressed;
    // Stable across edits that move the finding: rule, file, subject, message.
    std::string fingerprint;
};

// A scoped decision, with its reason, not to report one rule's findings.
struct Suppression {
    std::string rule;
    // A path relative to the project root: a file, or a directory when it ends
    // in '/'. Empty for every file.
    std::string path;
    // A finding's subject, or empty for every subject.
    std::string subject;
    std::string reason;
};

struct Config {
    std::map<std::string, Level, std::less<>> levels;
    std::optional<std::size_t> max_warnings;
    std::vector<Suppression> suppressions;
};

// A configuration document (`cppl-lint.json`), as untrusted input. Throws
// Failure for one this linter does not read, for a rule it does not know, for
// a level that would hide a compiler error, and for a suppression without a
// reason.
[[nodiscard]] Config parse_config(const json::Value& document);
[[nodiscard]] Config load_config(const std::filesystem::path& path);

// What the compiler wrote of one translation unit.
struct Unit {
    // The source it was asked to check, for a finding about the unit itself.
    std::string source;
    // A `cppl-diagnostics-1` document, unless `failure` says why there is none.
    json::Value results;
    // Why the compiler wrote no results for this unit: the command did not
    // finish, or wrote no document. A unit with a failure is an error finding.
    std::string failure;
    // The trust report of a unit that verifies. One that refuses has none.
    std::optional<json::Value> trust_report;
    // Why a unit that verifies has no trust report: an error finding, since
    // the rules that read the report could not run.
    std::string report_failure = {};
};

// Refuses, with Failure, a value that is not a `cppl-diagnostics-1` document or
// lacks a field the linter reads.
void check_results(const json::Value& results);

// Whether a `cppl-diagnostics-1` document reports an error, as the document of
// a unit that does not verify does. Failure for an entry it cannot read.
[[nodiscard]] bool reports_error(const json::Value& results);

// Reads a source file to look for suppression comments in it. Returns nothing
// when the file cannot be read; its findings are then reported unsuppressed.
// An editor answers with the text it holds for a file it has open, which may
// not be saved yet.
using SourceReader = std::function<std::optional<std::string>(const std::filesystem::path& file)>;
[[nodiscard]] std::optional<std::string> read_source(const std::filesystem::path& file);

struct Outcome {
    std::vector<Finding> findings;
    std::size_t errors = 0;
    std::size_t warnings = 0;
    std::size_t notes = 0;
    std::size_t suppressed = 0;
    std::optional<std::size_t> max_warnings;
    // How many claims of the units have each status, as the compiler states it
    // ("PROVEN", "TRUSTED", ..., "none" for a contract claimed of nothing).
    std::map<std::string, std::size_t, std::less<>> claim_statuses;
    // Proven claims that rest on a trusted Law, from the trust reports.
    std::size_t proven_under_trusted = 0;
    // Every unit's document was complete (`complete` in each), so nothing the
    // compiler would have reported can be missing from the findings.
    bool complete = true;
    // The rules this run did not judge, in the order of rules(): none of their
    // findings is reported, so their absence says nothing about the units. A
    // rule that ran and found nothing is not listed.
    std::vector<std::string> not_checked;

    [[nodiscard]] bool over_budget() const {
        return max_warnings.has_value() && warnings > *max_warnings;
    }
    // What the process exits with: 0 clean, 1 when there is something to fix.
    [[nodiscard]] int exit_status() const {
        return errors > 0 || over_budget() ? 1 : 0;
    }
};

// What a run lints.
enum class Scope : std::uint8_t {
    // Every source of the project: every rule is reported.
    Project,
    // Some of its sources only: a rule judged over the whole project
    // (`Rule::project`) is not reported, since what it would say is missing
    // may be in a source the run did not lint. Suppressions still apply.
    Sources,
};

// How a run lints.
struct Options {
    Scope scope = Scope::Project;
    // Whether the units' trust reports were asked for, as `check_unit` asks
    // for them. A run without them, such as over an editor's compile, which
    // builds none, does not judge the rules that read one (`Rule::report`).
    bool trust_reports = true;
    // Also state Outcome::not_checked as a finding on each unit
    // (`cppl.lint.not-checked`), for a client whose only output is findings,
    // such as an editor.
    bool state_not_checked = false;
    SourceReader reader = read_source;
};

// The findings of every unit, levelled and suppressed as `config` says, in a
// deterministic order. `root` is the directory relative paths are taken from.
[[nodiscard]] Outcome lint(std::span<const Unit> units, const Config& config, const std::filesystem::path& root,
                           const Options& options = {});

// A path as reports show it: relative to `root` when inside it, with every
// byte a terminal could act on percent-encoded.
[[nodiscard]] std::string shown_path(const std::string& file, const std::filesystem::path& root);

// `%XX` sequences replaced by their bytes; anything else kept as it is.
[[nodiscard]] std::string percent_decoded(std::string_view text);

enum class Format : std::uint8_t {
    Text,
    Json,
    Sarif,
};

[[nodiscard]] std::optional<Format> parse_format(std::string_view text);

// One line a finding, as `file:line:column: level: message [code]`, then the
// totals.
[[nodiscard]] std::string render_text(const Outcome& outcome, const std::filesystem::path& root);
// A `cppl-lint-1` document.
[[nodiscard]] json::Value render_json(const Outcome& outcome, const std::filesystem::path& root);
// A SARIF 2.1.0 log with one run.
[[nodiscard]] json::Value render_sarif(const Outcome& outcome, const std::filesystem::path& root,
                                       std::string_view version);

} // namespace cppl::devtools::lint
