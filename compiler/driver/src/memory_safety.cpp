#include "cppl/driver/memory_safety.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>

// The memory safety profile's policy and claim (memory_safety.hpp). This file
// decides what a claim says, so it is reporting TCB: a rule here that let a
// weaker part pass for a stronger claim would overstate every report built on
// it (TRUST.md TCB-REPORT-006).
namespace cppl::driver {

namespace {

constexpr auto kBaseline = std::to_array<BaselineAssumption>({
    {"logical-kernel",
     "the logical proof kernel and formal core this compiler reports, which checks every logical fact a claim "
     "uses (KERNEL.md)"},
    {"resource-checker",
     "the resource certificate checker (RFC 0031 MSP-048), replaying the compile-local standalone resource "
     "certificate against its bound logical evidence; constructs outside that slice are refused"},
    {"source-to-model",
     "the correspondence from C++ to what is checked: C++ semantics as Clang resolves them, the bridge, the scan "
     "of the runtime domain, elaboration and obligation construction (TRUST.md 7 to 17)"},
    {"erasure", "the erasure check: the runtime program compiled is the program checked (TRUST.md 29)"},
    {"cxx-runtime",
     "the selected C++ standard, target and ABI, and the C++ runtime's startup and teardown as the toolchain "
     "implements them (TRUST.md 30)"},
    {"toolchain",
     "the native compiler, assembler and linker translate the runtime program as C++ specifies (TRUST.md 30)"},
    {"load-time-binding",
     "each symbol is bound when the program is loaded to the implementation the link bound it to: nothing is "
     "preloaded, interposed or substituted (RFC 0032 CLI-030)"},
    {"sequential-execution",
     "nothing runs concurrently with the domain or interferes with its state: no other thread, signal handler or "
     "writer of shared memory (RFC 0031 MSP-032)"},
    {"hardware", "the hardware executes the target's instruction set as specified"},
});

std::size_t index_of(Outcome outcome) {
    return static_cast<std::size_t>(outcome);
}

} // namespace

std::string_view describe(Policy policy) {
    switch (policy) {
        case Policy::Ordinary:
            return "ordinary";
        case Policy::MemorySafe:
            return "memory-safe";
        case Policy::MemorySafeStrict:
            return "memory-safe-strict";
    }
    return "ordinary";
}

std::optional<Policy> policy_named(std::string_view name) {
    if (name == "memory-safe") {
        return Policy::MemorySafe;
    }
    if (name == "memory-safe-strict") {
        return Policy::MemorySafeStrict;
    }
    return std::nullopt;
}

Policy strongest(Policy left, Policy right) {
    return left < right ? right : left;
}

std::string_view describe(Outcome outcome) {
    switch (outcome) {
        case Outcome::Checked:
            return "Checked memory safety";
        case Outcome::Conditional:
            return "Conditional memory safety";
        case Outcome::Unchecked:
            return "Unchecked";
        case Outcome::Rejected:
            return "Rejected";
    }
    return "Rejected";
}

std::string_view key_of(Outcome outcome) {
    switch (outcome) {
        case Outcome::Checked:
            return "checked";
        case Outcome::Conditional:
            return "conditional";
        case Outcome::Unchecked:
            return "unchecked";
        case Outcome::Rejected:
            return "rejected";
    }
    return "rejected";
}

Outcome weaker(Outcome left, Outcome right) {
    return std::max(left, right);
}

std::string_view describe(DefinitionKind kind) {
    switch (kind) {
        case DefinitionKind::Function:
            return "function";
        case DefinitionKind::StaticStorage:
            return "variable of static storage duration";
        case DefinitionKind::ExplicitInstantiation:
            return "explicit instantiation";
        case DefinitionKind::FileScopeAssembly:
            return "namespace-scope assembly";
        case DefinitionKind::Unclassified:
            return "declaration";
    }
    return "declaration";
}

std::string_view describe(DependencyKind kind) {
    switch (kind) {
        case DependencyKind::UnsafeCode:
            return "unsafe code";
        case DependencyKind::TrustedLaw:
            return "trusted law";
        case DependencyKind::TrustedMemoryLaw:
            return "trusted memory law";
        case DependencyKind::CheckedLibrary:
            return "checked library summary";
        case DependencyKind::LibraryModel:
            return "library model";
        case DependencyKind::UnsupportedLibrary:
            return "unmodeled library behavior";
        case DependencyKind::ImportedContract:
            return "imported contract";
    }
    return "dependency";
}

std::string_view describe(Scope scope) {
    switch (scope) {
        case Scope::Modular:
            return "modular";
        case Scope::Executable:
            return "executable";
        case Scope::SharedLibrary:
            return "shared library";
    }
    return "modular";
}

Verdict judge(Policy policy, const Definition& definition) {
    switch (definition.coverage) {
        case Coverage::NotModeled:
            return {Outcome::Rejected, definition.reason, false};
        case Coverage::DeclaredUnsafe:
            if (policy == Policy::MemorySafeStrict) {
                return {Outcome::Rejected,
                        "it is declared unsafe, so its body runs unchecked, and the strict policy admits no unchecked "
                        "execution in its domain (RFC 0031 MSP-027, MSP-044)",
                        true};
            }
            return {Outcome::Unchecked, "it is declared unsafe: a declared boundary whose body runs unchecked", false};
        case Coverage::Checked:
            break;
    }
    // A checked definition's reason says what its coverage relies on beyond
    // its certificate: the termination its verification proved (MEM-060).
    Verdict verdict{Outcome::Checked,
                    "every operation it evaluates is checked" +
                        (definition.reason.empty() ? std::string{} : "; " + definition.reason),
                    false};
    for (const Dependency& dependency : definition.dependencies) {
        Verdict rests = judge(policy, dependency);
        if (rests.outcome > verdict.outcome) {
            rests.reason = "it rests on " + subject_of(dependency) + ": " + rests.reason;
            verdict = std::move(rests);
        }
    }
    return verdict;
}

Verdict judge(Policy policy, const Dependency& dependency) {
    const bool strict = policy == Policy::MemorySafeStrict;
    switch (dependency.kind) {
        case DependencyKind::CheckedLibrary:
            return {Outcome::Checked, "it is checked and bound to the implementation linked", false};
        case DependencyKind::UnsupportedLibrary:
            return {Outcome::Rejected, "nothing models it (RFC 0031 MSP-053)", false};
        case DependencyKind::UnsafeCode:
            if (strict) {
                return {Outcome::Rejected,
                        "it runs unchecked, and the strict policy admits no unchecked execution in its domain (RFC "
                        "0031 MSP-027, MSP-044, MSP-054)",
                        true};
            }
            return {Outcome::Conditional,
                    "it runs unchecked, so what holds after it holds only if that execution is defined (RFC 0031 "
                    "MSP-054)",
                    false};
        case DependencyKind::TrustedLaw:
        case DependencyKind::TrustedMemoryLaw:
            if (strict) {
                return {Outcome::Rejected,
                        "it is a program-specific assumption, which the strict policy does not admit (RFC 0031 "
                        "MSP-044)",
                        true};
            }
            return {Outcome::Conditional, "it is assumed, not proven", false};
        case DependencyKind::LibraryModel:
            if (strict) {
                return {Outcome::Rejected,
                        "it is a manually asserted model, not established against the library linked (RFC 0031 "
                        "MSP-053)",
                        true};
            }
            return {Outcome::Conditional, "it is assumed of the library linked, not checked (RFC 0031 MSP-053)", false};
        case DependencyKind::ImportedContract:
            if (strict) {
                return {Outcome::Rejected,
                        "no binding has shown its implementation to be the one linked (RFC 0031 MSP-043)", true};
            }
            return {Outcome::Conditional,
                    "another unit recorded it, and no binding has shown its implementation to "
                    "be the one linked (RFC 0031 MSP-043)",
                    false};
    }
    return {Outcome::Rejected, "the profile does not classify it", false};
}

std::string subject_of(const Dependency& dependency) {
    const std::string at = dependency.location.is_valid()
                               ? " (" + dependency.location.file + ":" + std::to_string(dependency.location.line) + ")"
                               : std::string{};
    switch (dependency.kind) {
        case DependencyKind::UnsafeCode:
            return dependency.name.empty() ? "the unsafe block" + at
                                           : "the unsafe function '" + dependency.name + "'" + at;
        case DependencyKind::TrustedLaw:
            return "the trusted law '" + dependency.name + "'" + at;
        case DependencyKind::TrustedMemoryLaw:
            return "the trusted law '" + dependency.name + "'" + at + ", which admits a memory proposition";
        case DependencyKind::CheckedLibrary:
            return "the checked summary of '" + dependency.name + "'" + at;
        case DependencyKind::LibraryModel:
            return "the library model '" + dependency.name + "'" + at;
        case DependencyKind::UnsupportedLibrary:
            return "the library behavior '" + dependency.name + "'" + at;
        case DependencyKind::ImportedContract:
            return "the imported contract '" + dependency.name + "'" + at;
    }
    return "'" + dependency.name + "'" + at;
}

Verdict judge_declared(Policy policy, const Dependency& dependency) {
    if (policy != Policy::MemorySafeStrict) {
        return {Outcome::Checked, "it takes effect only through a definition resting on it", false};
    }
    switch (dependency.kind) {
        case DependencyKind::TrustedMemoryLaw:
            return {Outcome::Rejected,
                    subject_of(dependency) +
                        ", is a program-specific memory-safety assumption, which the strict policy does not admit (RFC "
                        "0031 MSP-027, MSP-044)",
                    true};
        // An imported interface is declared here only once it records a
        // policy no weaker than this one (SPEC.md MEM-054); a definition
        // resting on what it records is judged as such.
        case DependencyKind::ImportedContract:
        case DependencyKind::UnsafeCode:
        case DependencyKind::TrustedLaw:
        case DependencyKind::CheckedLibrary:
        case DependencyKind::LibraryModel:
        case DependencyKind::UnsupportedLibrary:
            break;
    }
    return {Outcome::Checked, "it takes effect only through a definition resting on it", false};
}

Claim evaluate(const Domain& domain) {
    Claim claim;
    for (const Definition& definition : domain.definitions) {
        const Outcome outcome = judge(domain.policy, definition).outcome;
        ++claim.definitions.at(index_of(outcome));
        claim.outcome = weaker(claim.outcome, outcome);
        if (definition.external && domain.scope != Scope::Executable) {
            claim.open_entries.push_back(definition.name);
        }
    }
    for (const Dependency& dependency : domain.declared) {
        claim.outcome = weaker(claim.outcome, judge_declared(domain.policy, dependency).outcome);
    }
    if (!domain.exclusions.empty()) {
        claim.outcome = Outcome::Rejected;
    }
    // An open entry point may be called with whatever its caller holds, so
    // what is checked of it holds only on its entry contract, however strict
    // the policy (MSP-042, MSP-044). Only an executable is closed: a modular
    // claim covers what a compile defined and nothing that calls it.
    claim.closed = domain.scope == Scope::Executable;
    if (!claim.open_entries.empty()) {
        claim.outcome = weaker(claim.outcome, Outcome::Conditional);
    }
    return claim;
}

std::span<const BaselineAssumption> baseline() {
    return kBaseline;
}

} // namespace cppl::driver
