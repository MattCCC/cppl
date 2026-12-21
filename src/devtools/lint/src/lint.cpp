#include "cppl/devtools/lint.hpp"

#include "cppl/devtools/files.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/json/json.hpp"
#include "cppl/source/digest.hpp"
#include "lint_detail.hpp"

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <functional>
#include <map>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

// Levels, suppressions, the warning budget and the order of findings
// (tools/cppl-dev/README.md, "Linting").
namespace cppl::devtools::lint {

namespace {

constexpr std::string_view kConfigFormat = "cppl-lint-config";
constexpr std::int64_t kConfigVersion = 1;
// A suppression is a decision someone must be able to read back; one this long
// is not a reason but a document.
constexpr std::size_t kMaxReason = 1000;

bool fixed(const Rule& rule) {
    return rule.fixed || (rule.origin == Origin::Compiler && rule.level == Level::Error);
}

std::string trimmed(std::string_view value) {
    constexpr std::string_view kSpace = " \t\r";
    const std::size_t first = value.find_first_not_of(kSpace);
    if (first == std::string_view::npos) {
        return {};
    }
    const std::size_t last = value.find_last_not_of(kSpace);
    return std::string(value.substr(first, last - first + 1));
}

bool printable(std::string_view value) {
    return std::ranges::all_of(value, [](char character) {
        const auto byte = static_cast<unsigned char>(character);
        return byte >= 0x20U && byte != 0x7FU;
    });
}

const Rule& known_rule(const std::string& id, std::string_view where) {
    const Rule* rule = find_rule(id);
    if (rule == nullptr) {
        throw Failure(std::string(where) + " names the unknown rule '" + id + "'");
    }
    return *rule;
}

std::string reason_of(const json::Value& entry, std::string_view where) {
    const std::optional<std::string> reason = entry.find_string("reason");
    const std::string kept = reason.has_value() ? trimmed(*reason) : std::string{};
    if (kept.empty()) {
        throw Failure(std::string(where) + " has no reason: every suppression states why");
    }
    if (kept.size() > kMaxReason || !printable(kept)) {
        throw Failure(std::string(where) + " has a reason that is too long or not printable");
    }
    return kept;
}

std::string optional_member(const json::Value& entry, std::string_view key, std::string_view where) {
    const json::Value* found = entry.find(std::string(key));
    if (found == nullptr) {
        return {};
    }
    if (!found->is_string() || !printable(found->as_string())) {
        throw Failure(std::string(where) + ": '" + std::string(key) + "' is not a printable string");
    }
    return found->as_string();
}

// A suppression comment in a source file:
//
//     // cppl-lint: allow <rule> -- <reason>
//
// It covers findings on its own line and on the line after it.
struct Comment {
    std::uint32_t line = 0;
    std::string rule;
    std::string reason;
    // Why it is refused, or empty for a comment that suppresses.
    std::string problem;
    bool used = false;
};

// `text` is what follows the `//` of a comment on line `number`.
std::optional<Comment> comment(std::string_view text, std::uint32_t number) {
    constexpr std::string_view kMark = "cppl-lint:";
    std::string_view rest = text;
    rest.remove_prefix(std::min(rest.find_first_not_of(" \t"), rest.size()));
    if (!rest.starts_with(kMark)) {
        return std::nullopt;
    }
    rest.remove_prefix(kMark.size());
    Comment found;
    found.line = number;
    const std::string body = trimmed(rest);
    constexpr std::string_view kAllow = "allow ";
    constexpr std::string_view kSeparator = " --";
    // The separator ends the line or is followed by a space, so a comment
    // whose reason is missing is told so.
    std::size_t separator = body.find(kSeparator);
    while (separator != std::string::npos && separator + kSeparator.size() < body.size() &&
           body[separator + kSeparator.size()] != ' ' && body[separator + kSeparator.size()] != '\t') {
        separator = body.find(kSeparator, separator + 1);
    }
    if (!body.starts_with(kAllow) || separator == std::string::npos || separator < kAllow.size()) {
        found.problem = "expected '// cppl-lint: allow <rule> -- <reason>'";
        return found;
    }
    found.rule = trimmed(std::string_view(body).substr(kAllow.size(), separator - kAllow.size()));
    found.reason = trimmed(std::string_view(body).substr(separator + kSeparator.size()));
    const Rule* rule = find_rule(found.rule);
    if (rule == nullptr) {
        found.problem = "names the unknown rule '" + found.rule + "'";
    } else if (fixed(*rule)) {
        found.problem = "names '" + found.rule + "', a refusal, which cannot be suppressed";
    } else if (found.reason.empty()) {
        found.problem = "has no reason after ' -- '";
    } else if (found.reason.size() > kMaxReason || !printable(found.reason)) {
        found.problem = "has a reason that is too long or not printable";
    }
    return found;
}

// Only a comment is read: text that looks like one inside a string or raw
// string literal, or inside a `/* */` comment, suppresses nothing.
std::vector<Comment> comments(std::string_view source) {
    std::vector<Comment> out;
    for (const detail::LineComment& written : detail::line_comments(source)) {
        if (std::optional<Comment> found = comment(written.text, written.line)) {
            out.push_back(std::move(*found));
        }
    }
    return out;
}

// The suppression comments of the files findings are in, read once each.
class Comments {
  public:
    explicit Comments(const SourceReader& reader) : reader_(reader) {}

    std::vector<Comment>& of(const std::string& key) {
        auto found = files_.find(key);
        if (found == files_.end()) {
            const std::optional<std::string> source = reader_(key);
            found = files_.emplace(key, source.has_value() ? comments(*source) : std::vector<Comment>{}).first;
        }
        return found->second;
    }

    [[nodiscard]] const std::map<std::string, std::vector<Comment>, std::less<>>& files() const {
        return files_;
    }

  private:
    SourceReader reader_;
    std::map<std::string, std::vector<Comment>, std::less<>> files_;
};

bool path_matches(const Suppression& suppression, const std::string& shown) {
    if (suppression.path.empty()) {
        return true;
    }
    if (suppression.path.ends_with('/')) {
        return shown.starts_with(suppression.path);
    }
    return shown == suppression.path;
}

std::string fingerprint(const Finding& finding, const std::string& shown) {
    source::Hasher hasher;
    hasher.update_field(finding.rule);
    hasher.update_field(shown);
    hasher.update_field(finding.subject);
    hasher.update_field(finding.message);
    return hasher.finish().to_hex();
}

Finding linter_finding(std::string_view rule_id, std::string message, Location where) {
    const Rule& rule = *find_rule(rule_id);
    Finding finding;
    finding.rule = std::string(rule.id);
    finding.level = rule.level;
    finding.message = std::move(message);
    finding.location = std::move(where);
    finding.remediation = std::string(rule.remediation);
    return finding;
}

} // namespace

std::string percent_decoded(std::string_view text) {
    const auto hex = [](char digit) -> int {
        if (digit >= '0' && digit <= '9') {
            return digit - '0';
        }
        if (digit >= 'A' && digit <= 'F') {
            return digit - 'A' + 10;
        }
        if (digit >= 'a' && digit <= 'f') {
            return digit - 'a' + 10;
        }
        return -1;
    };
    std::string out;
    out.reserve(text.size());
    for (std::size_t index = 0; index < text.size(); ++index) {
        if (text[index] == '%' && index + 2 < text.size() && hex(text[index + 1]) >= 0 && hex(text[index + 2]) >= 0) {
            out += static_cast<char>((hex(text[index + 1]) << 4) | hex(text[index + 2]));
            index += 2;
        } else {
            out += text[index];
        }
    }
    return out;
}

std::string shown_path(const std::string& file, const std::filesystem::path& root) {
    if (file.empty()) {
        return {};
    }
    std::string out;
    for (const char character : detail::place(file, root).path) {
        const auto byte = static_cast<unsigned char>(character);
        if (byte < 0x20U || byte == 0x7FU || character == '%') {
            constexpr std::string_view kDigits = "0123456789ABCDEF";
            out += '%';
            out += kDigits[byte >> 4U];
            out += kDigits[byte & 0xFU];
        } else {
            out += character;
        }
    }
    return out;
}

std::optional<std::string> read_source(const std::filesystem::path& file) {
    try {
        return read_text(file);
    } catch (const Failure&) {
        return std::nullopt;
    }
}

Config parse_config(const json::Value& document) {
    if (!document.is_object() || document.find_string("format") != kConfigFormat) {
        throw Failure("not a C++L lint configuration: its 'format' is not '" + std::string(kConfigFormat) + "'");
    }
    const std::optional<double> version = document.find_number("version");
    if (version != static_cast<double>(kConfigVersion)) {
        throw Failure("a lint configuration of a version this cppl-dev does not read");
    }
    for (const auto& [key, value] : document.as_object()) {
        if (key != "format" && key != "version" && key != "rules" && key != "max_warnings" && key != "suppressions") {
            throw Failure("a lint configuration has the unknown member '" + key + "'");
        }
    }
    Config config;
    if (const json::Value* levels = document.find("rules")) {
        if (!levels->is_object()) {
            throw Failure("'rules' of a lint configuration is not an object");
        }
        for (const auto& [id, value] : levels->as_object()) {
            const Rule& rule = known_rule(id, "'rules'");
            const std::optional<Level> level = value.is_string() ? parse_level(value.as_string()) : std::nullopt;
            if (!level.has_value()) {
                throw Failure("'rules' gives '" + id + "' a level that is not 'off', 'note', 'warning' or 'error'");
            }
            if (fixed(rule) && *level != Level::Error) {
                throw Failure("'rules' lowers '" + id + "', a refusal, which stays an error");
            }
            config.levels.insert_or_assign(id, *level);
        }
    }
    if (const json::Value* budget = document.find("max_warnings")) {
        constexpr double kLimit = 1e9;
        if (!budget->is_number() || budget->as_number() < 0 || budget->as_number() > kLimit ||
            std::floor(budget->as_number()) != budget->as_number()) {
            throw Failure("'max_warnings' of a lint configuration is not a whole number from 0");
        }
        config.max_warnings = static_cast<std::size_t>(budget->as_number());
    }
    if (const json::Value* suppressions = document.find("suppressions")) {
        if (!suppressions->is_array()) {
            throw Failure("'suppressions' of a lint configuration is not an array");
        }
        for (const json::Value& entry : suppressions->as_array()) {
            const std::string where = "a suppression";
            if (!entry.is_object()) {
                throw Failure(where + " is not an object");
            }
            for (const auto& [key, value] : entry.as_object()) {
                if (key != "rule" && key != "path" && key != "subject" && key != "reason") {
                    std::string message = where;
                    message.append(" has the unknown member '").append(key).append("'");
                    throw Failure(message);
                }
            }
            Suppression suppression;
            suppression.rule = optional_member(entry, "rule", where);
            const Rule& rule = known_rule(suppression.rule, where);
            if (fixed(rule)) {
                throw Failure(where + " names '" + suppression.rule + "', a refusal, which cannot be suppressed");
            }
            suppression.path = optional_member(entry, "path", where);
            if (suppression.path.starts_with('/') || suppression.path.find("..") != std::string::npos) {
                throw Failure(where + " has a path that is not relative to the project: '" + suppression.path + "'");
            }
            suppression.subject = optional_member(entry, "subject", where);
            suppression.reason = reason_of(entry, where);
            config.suppressions.push_back(std::move(suppression));
        }
    }
    return config;
}

Config load_config(const std::filesystem::path& path) {
    return parse_config(parse_document(read_text(path)));
}

Outcome lint(std::span<const Unit> units, const Config& config, const std::filesystem::path& root,
             const Options& options) {
    Outcome outcome;
    outcome.max_warnings = config.max_warnings;
    for (const Rule& rule : rules()) {
        if ((options.scope == Scope::Sources && rule.project) || (!options.trust_reports && rule.report)) {
            outcome.not_checked.emplace_back(rule.id);
        }
    }
    std::vector<Finding> found = detail::extract(units, outcome);
    if (options.state_not_checked && !outcome.not_checked.empty()) {
        std::string named;
        for (const std::string& rule : outcome.not_checked) {
            named += (named.empty() ? "" : ", ") + rule;
        }
        for (const Unit& unit : units) {
            found.push_back(linter_finding("cppl.lint.not-checked",
                                           "not checked here, so their findings are not shown: " + named,
                                           Location{.file = unit.source, .line = 1, .column = 1}));
        }
    }
    const std::filesystem::path base(detail::file_key(root.string()));

    // A refusal keeps its level; anything else takes the configured one.
    const auto refusal = [](const Finding& finding) {
        const Rule* rule = find_rule(finding.rule);
        return rule == nullptr || rule->fixed || (rule->origin == Origin::Compiler && finding.level == Level::Error);
    };
    const auto configure = [&config, &refusal](Finding& finding) {
        if (const auto level = config.levels.find(finding.rule); level != config.levels.end() && !refusal(finding)) {
            finding.level = level->second;
        }
    };

    Comments sources(options.reader);
    for (const Unit& unit : units) {
        (void)sources.of(detail::file_key(unit.source));
    }
    std::vector<bool> config_used(config.suppressions.size(), false);
    std::vector<Finding> kept;
    for (Finding& finding : found) {
        configure(finding);
        if (finding.level == Level::Off) {
            continue;
        }
        const bool fixed_finding = refusal(finding);
        const std::string shown = shown_path(finding.location.file, base);
        if (!fixed_finding && finding.location.valid()) {
            for (Comment& note : sources.of(detail::file_key(finding.location.file))) {
                const bool covers = note.line == finding.location.line || note.line + 1 == finding.location.line;
                if (covers && note.problem.empty() && note.rule == finding.rule) {
                    note.used = true;
                    if (!finding.suppressed.has_value()) {
                        finding.suppressed = Suppressed{.kind = "in-source", .reason = note.reason};
                    }
                }
            }
        }
        if (!fixed_finding) {
            for (std::size_t index = 0; index < config.suppressions.size(); ++index) {
                const Suppression& suppression = config.suppressions[index];
                if (suppression.rule == finding.rule && path_matches(suppression, shown) &&
                    (suppression.subject.empty() || suppression.subject == finding.subject)) {
                    config_used[index] = true;
                    if (!finding.suppressed.has_value()) {
                        finding.suppressed = Suppressed{.kind = "external", .reason = suppression.reason};
                    }
                }
            }
        }
        kept.push_back(std::move(finding));
    }

    const std::size_t found_end = kept.size();
    for (const auto& [file, notes] : sources.files()) {
        for (const Comment& note : notes) {
            const Location where{.file = file, .line = note.line, .column = 1};
            if (!note.problem.empty()) {
                kept.push_back(
                    linter_finding("cppl.lint.suppression-invalid", "suppression comment " + note.problem, where));
            } else if (!note.used) {
                kept.push_back(linter_finding("cppl.lint.suppression-unused",
                                              "suppression of '" + note.rule + "' matched no finding", where));
            }
        }
    }
    for (std::size_t index = 0; index < config.suppressions.size(); ++index) {
        if (!config_used[index]) {
            const Suppression& suppression = config.suppressions[index];
            Finding finding = linter_finding(
                "cppl.lint.suppression-unused",
                "configured suppression of '" + suppression.rule + "'" +
                    (suppression.path.empty() ? "" : " in '" + suppression.path + "'") +
                    (suppression.subject.empty() ? "" : " for '" + suppression.subject + "'") + " matched no finding",
                Location{});
            finding.subject = suppression.subject;
            kept.push_back(std::move(finding));
        }
    }
    // The findings about suppressions themselves take their configured level too.
    for (std::size_t index = found_end; index < kept.size(); ++index) {
        configure(kept[index]);
    }
    std::erase_if(kept, [&outcome](const Finding& finding) {
        return finding.level == Level::Off || std::ranges::contains(outcome.not_checked, finding.rule);
    });

    // A total order on what a finding says, so the same inputs give the same
    // output byte for byte, whatever order the units were given in.
    using Key = std::tuple<bool, std::string, std::uint32_t, std::uint32_t, std::string, std::string, std::string>;
    std::vector<std::pair<Key, Finding>> ordered;
    ordered.reserve(kept.size());
    for (Finding& finding : kept) {
        std::string shown = shown_path(finding.location.file, base);
        finding.fingerprint = fingerprint(finding, shown);
        if (finding.suppressed.has_value()) {
            ++outcome.suppressed;
        } else if (finding.level == Level::Error) {
            ++outcome.errors;
        } else if (finding.level == Level::Warning) {
            ++outcome.warnings;
        } else if (finding.level == Level::Note) {
            ++outcome.notes;
        }
        Key key{
            !finding.location.valid(), std::move(shown), finding.location.line, finding.location.column, finding.rule,
            finding.subject,           finding.message};
        ordered.emplace_back(std::move(key), std::move(finding));
    }
    std::ranges::stable_sort(ordered, [](const auto& left, const auto& right) { return left.first < right.first; });
    for (auto& [key, finding] : ordered) {
        outcome.findings.push_back(std::move(finding));
    }
    return outcome;
}

} // namespace cppl::devtools::lint
