#include "profile_artifacts.hpp"

#include "cppl/artifact/interface.hpp"
#include "cppl/driver/memory_safety.hpp"
#include "cppl/driver/options.hpp"
#include "interface_io.hpp"

#include <algorithm>
#include <expected>
#include <optional>
#include <string>
#include <utility>

namespace cppl::driver::detail {
namespace {

// The outcome as an interface records it. A Rejected one is never recorded,
// since a Rejected claim writes no interface.
std::optional<artifact::SafetyOutcome> recorded_outcome(Outcome outcome) {
    switch (outcome) {
        case Outcome::Checked:
            return artifact::SafetyOutcome::Checked;
        case Outcome::Conditional:
            return artifact::SafetyOutcome::Conditional;
        case Outcome::Unchecked:
            return artifact::SafetyOutcome::Unchecked;
        case Outcome::Rejected:
            break;
    }
    return std::nullopt;
}

artifact::SafetyScope recorded_scope(Scope scope) {
    switch (scope) {
        case Scope::Executable:
            return artifact::SafetyScope::Executable;
        case Scope::SharedLibrary:
            return artifact::SafetyScope::SharedLibrary;
        case Scope::Modular:
            break;
    }
    return artifact::SafetyScope::Modular;
}

// A program-specific dependency as an interface records it. A checked library
// summary is no dependency, and behavior nothing models rejects the claim.
std::optional<artifact::SafetyAssumption> recorded_assumption(DependencyKind kind) {
    switch (kind) {
        case DependencyKind::UnsafeCode:
            return artifact::SafetyAssumption::UnsafeCode;
        case DependencyKind::TrustedLaw:
            return artifact::SafetyAssumption::TrustedLaw;
        case DependencyKind::TrustedMemoryLaw:
            return artifact::SafetyAssumption::TrustedMemoryLaw;
        case DependencyKind::LibraryModel:
            return artifact::SafetyAssumption::LibraryModel;
        case DependencyKind::ImportedContract:
            return artifact::SafetyAssumption::ImportedContract;
        case DependencyKind::CheckedLibrary:
        case DependencyKind::UnsupportedLibrary:
            break;
    }
    return std::nullopt;
}

std::expected<artifact::SafetyDependency, std::string> recorded_dependency(const Dependency& dependency) {
    const std::optional<artifact::SafetyAssumption> kind = recorded_assumption(dependency.kind);
    if (!kind.has_value()) {
        return std::unexpected(subject_of(dependency) + " is not a dependency an interface records");
    }
    return artifact::SafetyDependency{*kind, subject_of(dependency)};
}

} // namespace

std::expected<artifact::MemorySafetyRecord, std::string> safety_record(const MemorySafety& safety) {
    const Domain& domain = safety.domain;
    const std::optional<artifact::SafetyOutcome> claim = recorded_outcome(safety.claim.outcome);
    if (!safety.decided || !claim.has_value() || domain.policy == Policy::Ordinary) {
        return std::unexpected("no memory-safety claim of this compile was decided that an interface may record");
    }
    artifact::MemorySafetyRecord record;
    record.policy = domain.policy;
    record.claim = *claim;
    record.scope = recorded_scope(domain.scope);
    record.baseline = kBaselineVersion;
    for (const Definition& definition : domain.definitions) {
        const std::optional<artifact::SafetyOutcome> outcome =
            recorded_outcome(judge(domain.policy, definition).outcome);
        if (!outcome.has_value()) {
            return std::unexpected("'" + definition.name + "' is refused, so no claim is recorded");
        }
        record.definitions.push_back(artifact::SafetyDefinition{
            *outcome, definition.external, definition.symbol.empty() ? definition.name : definition.symbol,
            definition.name});
        for (const Dependency& dependency : definition.dependencies) {
            if (judge(domain.policy, dependency).outcome == Outcome::Checked) {
                continue;
            }
            std::expected<artifact::SafetyDependency, std::string> recorded = recorded_dependency(dependency);
            if (!recorded) {
                return std::unexpected(recorded.error());
            }
            record.assumes.push_back(std::move(*recorded));
        }
    }
    for (const Dependency& dependency : domain.declared) {
        std::expected<artifact::SafetyDependency, std::string> recorded = recorded_dependency(dependency);
        if (!recorded) {
            return std::unexpected(recorded.error());
        }
        record.assumes.push_back(std::move(*recorded));
    }
    return record;
}

void judge_imports(const Options& options, Domain& domain) {
    for (const std::string& path : options.import_interfaces) {
        const bool named = std::ranges::any_of(domain.declared, [&path](const Dependency& dependency) {
            return dependency.kind == DependencyKind::ImportedContract && dependency.name == path;
        });
        if (named) {
            continue;
        }
        const std::string subject = "the verification interface '" + path + "'";
        const std::expected<artifact::Interface, std::string> imported = read_interface_file(path);
        if (!imported) {
            domain.exclusions.push_back(Exclusion{
                subject,
                "the policy it was written under cannot be read from it: " + imported.error() + " (RFC 0031 MSP-043)",
                {},
                false});
            continue;
        }
        // An interface with no record was written under the ordinary rules.
        const Policy recorded =
            imported->memory_safety.has_value() ? imported->memory_safety->policy : Policy::Ordinary;
        if (recorded < domain.policy) {
            domain.exclusions.push_back(
                Exclusion{subject,
                          "it was written under '" + std::string(describe(recorded)) + "', weaker than '" +
                              std::string(describe(domain.policy)) +
                              "', the policy that governs this command, and no artifact weakens that policy (RFC "
                              "0031 MSP-043)",
                          {},
                          true});
            continue;
        }
        domain.declared.push_back(Dependency{DependencyKind::ImportedContract, path, {}});
    }
}

} // namespace cppl::driver::detail
