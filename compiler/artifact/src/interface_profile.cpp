#include "interface_profile.hpp"

#include "cppl/artifact/interface.hpp"
#include "cppl/source/profile.hpp"
#include "interface_text.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
namespace {

using source::MemoryProfile;

// Each value as the format spells it. A spelling not in a table is refused,
// `ordinary` among them: an ordinary compile records no section.
constexpr auto kPolicies = std::to_array<std::pair<MemoryProfile, std::string_view>>(
    {{MemoryProfile::MemorySafe, "memory-safe"}, {MemoryProfile::MemorySafeStrict, "memory-safe-strict"}});
constexpr auto kOutcomes =
    std::to_array<std::pair<SafetyOutcome, std::string_view>>({{SafetyOutcome::Checked, "checked"},
                                                               {SafetyOutcome::Conditional, "conditional"},
                                                               {SafetyOutcome::Unchecked, "unchecked"}});
constexpr auto kScopes =
    std::to_array<std::pair<SafetyScope, std::string_view>>({{SafetyScope::Modular, "modular"},
                                                             {SafetyScope::Executable, "executable"},
                                                             {SafetyScope::SharedLibrary, "shared-library"}});
constexpr auto kAssumptions = std::to_array<std::pair<SafetyAssumption, std::string_view>>(
    {{SafetyAssumption::UnsafeCode, "unsafe-code"},
     {SafetyAssumption::TrustedLaw, "trusted-law"},
     {SafetyAssumption::TrustedMemoryLaw, "trusted-memory-law"},
     {SafetyAssumption::LibraryModel, "library-model"},
     {SafetyAssumption::ImportedContract, "imported-contract"}});
constexpr std::string_view kExternal = "external";
constexpr std::string_view kInternal = "internal";

template <typename Value, std::size_t Size>
std::string_view spelled(const std::array<std::pair<Value, std::string_view>, Size>& table, Value value) {
    for (const auto& [known, spelling] : table) {
        if (known == value) {
            return spelling;
        }
    }
    return {};
}

template <typename Value, std::size_t Size>
std::optional<Value> named(const std::array<std::pair<Value, std::string_view>, Size>& table, std::string_view token) {
    for (const auto& [known, spelling] : table) {
        if (spelling == token) {
            return known;
        }
    }
    return std::nullopt;
}

template <typename Value, std::size_t Size>
std::expected<Value, ParseError> named_field(const std::array<std::pair<Value, std::string_view>, Size>& table,
                                             const Line& line, std::size_t index, std::string_view what) {
    const std::optional<Value> value = named(table, line.fields[index]);
    if (!value.has_value()) {
        return malformed("'" + std::string(line.key()) + "' names " + quoted(line.fields[index]) + ", which is no " +
                             std::string(what) + " this compiler knows",
                         line);
    }
    return *value;
}

std::string definition_line(const SafetyDefinition& definition) {
    return "definition " + encode(definition.symbol) + " " + std::string(spelled(kOutcomes, definition.outcome)) + " " +
           std::string(definition.external ? kExternal : kInternal) + " " + encode(definition.name);
}

std::string assumes_line(const SafetyDependency& dependency) {
    return "assumes " + std::string(spelled(kAssumptions, dependency.kind)) + " " + encode(dependency.subject);
}

std::expected<SafetyDefinition, ParseError> read_definition(const Line& line) {
    auto symbol = text_field(line, 1);
    if (!symbol) {
        return std::unexpected(symbol.error());
    }
    auto outcome = named_field(kOutcomes, line, 2, "outcome");
    if (!outcome) {
        return std::unexpected(outcome.error());
    }
    if (line.fields[3] != kExternal && line.fields[3] != kInternal) {
        return malformed("'definition' names " + quoted(line.fields[3]) + ", which is no linkage", line);
    }
    auto name = text_field(line, 4);
    if (!name) {
        return std::unexpected(name.error());
    }
    return SafetyDefinition{*outcome, line.fields[3] == kExternal, std::move(*symbol), std::move(*name)};
}

} // namespace

std::optional<std::string> safety_problem(const MemorySafetyRecord& record) {
    if (spelled(kPolicies, record.policy).empty()) {
        return "a memory safety record names the ordinary rules, under which none is recorded";
    }
    if (record.baseline == 0) {
        return "a memory safety record names no baseline";
    }
    const bool strict = record.policy == MemoryProfile::MemorySafeStrict;
    if (strict && record.claim == SafetyOutcome::Unchecked) {
        return "a memory-safe-strict claim is Unchecked, which that policy refuses";
    }
    for (const SafetyDefinition& definition : record.definitions) {
        if (definition.symbol.empty() || definition.name.empty()) {
            return "a runtime-bearing definition has no symbol or no name";
        }
        if (strict && definition.outcome == SafetyOutcome::Unchecked) {
            return "under memory-safe-strict, " + quoted(definition.name) +
                   " runs unchecked, which that policy refuses";
        }
        if (definition.outcome > record.claim) {
            return "the claim is stronger than the outcome of " + quoted(definition.name) + ", one of its parts";
        }
        if (definition.external && record.scope != SafetyScope::Executable && record.claim == SafetyOutcome::Checked) {
            return "the claim is Checked, and " + quoted(definition.name) +
                   " is an open entry point, which makes it at most Conditional";
        }
    }
    for (const SafetyDependency& dependency : record.assumes) {
        if (dependency.subject.empty() || spelled(kAssumptions, dependency.kind).empty()) {
            return "a dependency has no subject or no kind";
        }
        if (strict && dependency.kind != SafetyAssumption::TrustedLaw &&
            dependency.kind != SafetyAssumption::ImportedContract) {
            return "under memory-safe-strict, the claim rests on " + quoted(dependency.subject) +
                   ", which that policy refuses";
        }
    }
    return std::nullopt;
}

std::expected<std::string, std::string> safety_text(const Interface& recorded) {
    if (!recorded.memory_safety.has_value()) {
        return std::string{};
    }
    const MemorySafetyRecord& record = *recorded.memory_safety;
    if (const std::optional<std::string> problem = safety_problem(record)) {
        return std::unexpected(*problem);
    }
    std::string text;
    text += "profile " + std::string(spelled(kPolicies, record.policy)) + "\n";
    text += "claim " + std::string(spelled(kOutcomes, record.claim)) + "\n";
    text += "scope " + std::string(spelled(kScopes, record.scope)) + "\n";
    text += "baseline " + std::to_string(record.baseline) + "\n";

    // Ordered by symbol, each once.
    std::vector<SafetyDefinition> definitions = record.definitions;
    std::ranges::sort(definitions, {}, definition_line);
    const auto repeated = std::ranges::unique(definitions);
    definitions.erase(repeated.begin(), repeated.end());
    if (definitions.size() > kMaxSafetyItems) {
        return std::unexpected("more than " + std::to_string(kMaxSafetyItems) + " runtime-bearing definitions");
    }
    for (std::size_t index = 0; index < definitions.size(); ++index) {
        if (index > 0 && definitions[index].symbol == definitions[index - 1].symbol) {
            return std::unexpected("the runtime-bearing definition '" + definitions[index].name +
                                   "' is recorded twice");
        }
        text += definition_line(definitions[index]) + "\n";
    }

    std::vector<std::string> assumes;
    assumes.reserve(record.assumes.size());
    for (const SafetyDependency& dependency : record.assumes) {
        assumes.push_back(assumes_line(dependency));
    }
    std::ranges::sort(assumes);
    const auto duplicates = std::ranges::unique(assumes);
    assumes.erase(duplicates.begin(), duplicates.end());
    if (assumes.size() > kMaxSafetyItems) {
        return std::unexpected("more than " + std::to_string(kMaxSafetyItems) + " dependencies");
    }
    for (const std::string& line : assumes) {
        text += line + "\n";
    }
    return text;
}

std::expected<void, ParseError> parse_safety(Parser& parser, Interface& recorded) {
    auto opening = parser.take_if("profile", 1);
    if (!opening) {
        return std::unexpected(opening.error());
    }
    if (!opening->has_value()) {
        return {};
    }
    const Line& profile_line = **opening;
    MemorySafetyRecord record;
    auto policy = named_field(kPolicies, profile_line, 1, "memory safety policy");
    if (!policy) {
        return std::unexpected(policy.error());
    }
    record.policy = *policy;
    auto claim_line = parser.take("claim", 1);
    if (!claim_line) {
        return std::unexpected(claim_line.error());
    }
    auto claim = named_field(kOutcomes, *claim_line, 1, "claim");
    if (!claim) {
        return std::unexpected(claim.error());
    }
    record.claim = *claim;
    auto scope_line = parser.take("scope", 1);
    if (!scope_line) {
        return std::unexpected(scope_line.error());
    }
    auto scope = named_field(kScopes, *scope_line, 1, "scope");
    if (!scope) {
        return std::unexpected(scope.error());
    }
    record.scope = *scope;
    auto baseline_line = parser.take("baseline", 1);
    if (!baseline_line) {
        return std::unexpected(baseline_line.error());
    }
    auto baseline = number_field(*baseline_line, 1, 1);
    if (!baseline) {
        return std::unexpected(baseline.error());
    }
    record.baseline = *baseline;

    std::string_view previous;
    while (true) {
        auto line = parser.take_if("definition", 4);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            break;
        }
        const Line& definition_text = **line;
        if (record.definitions.size() == kMaxSafetyItems) {
            return malformed("more than " + std::to_string(kMaxSafetyItems) +
                                 " runtime-bearing definitions are recorded",
                             definition_text);
        }
        // Ordered by symbol, so no definition is recorded twice.
        if (!previous.empty() && !(previous < definition_text.fields[1])) {
            return malformed("runtime-bearing definitions are not in canonical order, or one is recorded twice",
                             definition_text);
        }
        previous = definition_text.fields[1];
        auto definition = read_definition(definition_text);
        if (!definition) {
            return std::unexpected(definition.error());
        }
        record.definitions.push_back(std::move(*definition));
    }

    previous = {};
    while (true) {
        auto line = parser.take_if("assumes", 2);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            break;
        }
        const Line& assumes_text = **line;
        if (record.assumes.size() == kMaxSafetyItems) {
            return malformed("more than " + std::to_string(kMaxSafetyItems) + " dependencies are recorded",
                             assumes_text);
        }
        if (auto ordered = in_order(previous, assumes_text, "dependencies"); !ordered) {
            return std::unexpected(ordered.error());
        }
        previous = assumes_text.text;
        auto kind = named_field(kAssumptions, assumes_text, 1, "kind of dependency");
        if (!kind) {
            return std::unexpected(kind.error());
        }
        auto subject = text_field(assumes_text, 2);
        if (!subject) {
            return std::unexpected(subject.error());
        }
        record.assumes.push_back(SafetyDependency{*kind, std::move(*subject)});
    }

    if (const std::optional<std::string> refused = safety_problem(record)) {
        return std::unexpected(ParseError{*refused, profile_line.number});
    }
    recorded.memory_safety = std::move(record);
    return {};
}

} // namespace cppl::artifact::detail
