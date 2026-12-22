#pragma once

// The memory safety profile's policy, domain and claim (RFC 0031 workstream A:
// MSP-001 to MSP-005, MSP-025 to MSP-027, MSP-038 to MSP-044, MSP-052 to
// MSP-054; SPEC.md 32.9: MEM-034, MEM-037, MEM-038, MEM-039, MEM-040, MEM-041,
// MEM-043, MEM-045).
//
// The policy decides what a claim may rest on, the domain lists what the claim
// covers, and `evaluate` decides the claim. Nothing here checks a resource
// judgment. A definition is covered only where the resource checker accepted
// every operation in it, and no such checker exists yet, so every
// runtime-bearing definition is refused by name until one does (STATUS.md,
// "Memory safety profile"). A checked feature adds a definition whose coverage
// is `Checked`, with the dependencies its certificate names; the policy, the
// domain and the report need no change for it.
//
// Nothing here is consulted outside the profile (MSP-004).

#include "cppl/source/location.hpp"
#include "cppl/source/profile.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver {

// A build's memory safety policy, ordered by strength (MSP-043), which the
// components below the driver read as `source::MemoryProfile`. `Ordinary` is a
// build with no profile, which nothing here changes (MSP-004).
using Policy = source::MemoryProfile;

// The name `--cppl-profile=` selects a policy by: `memory-safe` or
// `memory-safe-strict`. `Ordinary` has none, since no option selects it.
[[nodiscard]] std::string_view describe(Policy policy);
[[nodiscard]] std::optional<Policy> policy_named(std::string_view name);

// The policy that governs where both apply: the stronger. No setting, local or
// imported, weakens a stronger one (MSP-001, MSP-043).
[[nodiscard]] Policy strongest(Policy left, Policy right);

// What a claim establishes (MSP-038), ordered by how much it withholds.
enum class Outcome : std::uint8_t {
    // Every required obligation of the declared closed domain is discharged,
    // and nothing beyond the baseline is assumed.
    Checked,
    // Checked obligations rest on an open entry contract, or on an identified
    // external contract or trust assumption beyond the baseline.
    Conditional,
    // No memory-safety guarantee is established for the affected execution.
    Unchecked,
    // Required evidence or semantic coverage is absent, invalid or
    // inconclusive. The compile fails.
    Rejected,
};

// How a report names an outcome: "Checked memory safety", and a key for the
// machine-readable report: "checked".
[[nodiscard]] std::string_view describe(Outcome outcome);
[[nodiscard]] std::string_view key_of(Outcome outcome);

// The outcome that establishes less. A claim is never stronger than any part
// of it, so a conditional or unchecked part is never promoted by aggregation,
// linking or the reuse of an artifact (MSP-039).
[[nodiscard]] Outcome weaker(Outcome left, Outcome right);

// What makes a declaration part of the runtime domain (MSP-041).
enum class DefinitionKind : std::uint8_t {
    Function,
    StaticStorage,
    ExplicitInstantiation,
    FileScopeAssembly,
    Unclassified,
};

[[nodiscard]] std::string_view describe(DefinitionKind kind);

// How a definition's runtime operations are covered (MSP-002).
enum class Coverage : std::uint8_t {
    // The resource checker accepted every operation of the admitted runtime
    // definition, its implicit ones included, with no certificate assumption.
    Checked,
    // Not modeled: the profile does not check what the definition does, so its
    // memory safety cannot be established (MSP-003). This is not a finding
    // that it is unsafe.
    NotModeled,
    // A function declared `unsafe` (SPEC.md UNSAFE-001): a deliberately
    // declared boundary, whose body runs unchecked (MSP-025).
    DeclaredUnsafe,
};

// What a claim rests on beyond the baseline (MSP-025, MSP-039, MSP-053).
enum class DependencyKind : std::uint8_t {
    // Unchecked execution reached: an unsafe block, or a call of a function
    // declared unsafe. Its effects are unknown, so every fact it could affect
    // is invalidated, and what holds after it holds only if it was defined
    // (MSP-026, MSP-054).
    UnsafeCode,
    // A trusted law, whose proposition is assumed (SPEC.md TRUSTED-001).
    TrustedLaw,
    // A trusted law admitting a memory proposition (SPEC.md TRUSTED-003).
    TrustedMemoryLaw,
    // Category (a): a checked implementation summary, bound to the
    // implementation that is linked (MSP-053, RFC 0032 CLI-030).
    CheckedLibrary,
    // Category (b): a manually asserted or externally supplied model, such as
    // a standard-library model (SPEC.md STDMODEL-018). Assumed, not checked.
    LibraryModel,
    // Category (c): behavior nothing models. Unchecked.
    UnsupportedLibrary,
    // A contract another unit recorded, whose implementation no binding has
    // shown to be the one linked (MSP-043).
    ImportedContract,
};

[[nodiscard]] std::string_view describe(DependencyKind kind);

struct Dependency {
    DependencyKind kind = DependencyKind::UnsafeCode;
    // What it is: a law's or a function's name, an interface's path. Empty
    // for an unsafe block, which is named by where it is.
    std::string name;
    source::SourceLocation location;
};

// How a report names a dependency: "the unsafe block (a.cpp:3)".
[[nodiscard]] std::string subject_of(const Dependency& dependency);

// A runtime-bearing definition of the domain (MSP-041).
struct Definition {
    DefinitionKind kind = DefinitionKind::Function;
    std::string name;
    std::string symbol;
    source::SourceLocation location;
    Coverage coverage = Coverage::NotModeled;
    // For a definition not modeled, what is not: "its runtime operations are
    // not modeled by the profile yet".
    std::string reason;
    // For a definition not covered whose program the lowering admitted and
    // the resource calculus refused, directly or through a function it
    // calls, the rule the refusal names: it is modeled and checked, and the
    // check did not establish its memory safety. Empty where what it does is
    // not modeled (RFC 0031 section 10). Never changes its coverage.
    std::string refused_by;
    // A function of external linkage: an entry point another unit or a
    // foreign caller may call with arguments this unit never checked
    // (MSP-027, MSP-042).
    bool external = false;
    // `main`, where an executable starts.
    bool main = false;
    // A function whose resource contract requires something of its caller
    // (SPEC.md MEM-059): its coverage holds only where every caller meets it,
    // which only a checked caller is shown to (MSP-044).
    bool entry_contract = false;
    // What its coverage rests on beyond the baseline, its own unsafe blocks
    // among them.
    std::vector<Dependency> dependencies;
};

// What a claim covers (MSP-041 to MSP-043).
enum class Scope : std::uint8_t {
    // The definitions of the units compiled, and nothing linked: a modular
    // claim, whose entry points are open (MSP-043).
    Modular,
    // An executable, closed over its roots: `main` and the initialization and
    // teardown of every unit (MSP-042).
    Executable,
    // A shared library: closed over what it defines, with every function it
    // exports an open entry point.
    SharedLibrary,
};

[[nodiscard]] std::string_view describe(Scope scope);

// Something the domain cannot admit that is not one of its definitions: a link
// input no evidence binds, an option the closure cannot account for, an
// artifact the policy cannot validate, a unit that could not be analyzed.
struct Exclusion {
    std::string subject;
    std::string reason;
    source::SourceLocation location;
    // Whether the policy refuses it (the strict policy refusing a declared
    // assumption) rather than the profile's being unable to establish it.
    bool policy = false;
};

// The configuration the standard-library models are bound to in one unit
// (SPEC.md STDOBL-044, STDOBL-063), read from what the unit defines once
// preprocessed as it is compiled, after its own headers. Nothing rests on it
// yet, since no summary of a model is produced: it changes no claim, and a
// configuration no model is bound to is refused only where a model is used.
struct LibraryModels {
    std::string unit;
    // Where the unit shows a configuration the models are bound to: it in a
    // report's words ("c++20, libstdc++ 16"), and the component of a
    // certificate's binding the checker's catalog is selected by
    // ("library-models=c++20/libstdc++-16").
    std::string configuration;
    std::string binding;
    // Where it shows none: why no model applies in the unit, by name.
    std::string refusal;
};

struct Domain {
    Policy policy = Policy::Ordinary;
    // Each policy the build was given, in order; `policy` is the strongest.
    std::vector<Policy> requested;
    Scope scope = Scope::Modular;
    std::vector<Definition> definitions;
    // What the units declare or import that a definition may rest on, whether
    // or not one does: trusted laws, verification interfaces. Each has its
    // effect through a definition that rests on it, and the strict policy
    // refuses a program-specific memory assumption wherever it is declared.
    std::vector<Dependency> declared;
    std::vector<Exclusion> exclusions;
    // The library-model configuration of each unit whose domain was read, in
    // the order the units are compiled.
    std::vector<LibraryModels> libraries;
};

// What one item establishes under a policy, and why.
struct Verdict {
    Outcome outcome = Outcome::Checked;
    std::string reason;
    // Whether the policy refuses what is otherwise understood (a boundary or
    // an assumption), rather than the profile's not modeling it.
    bool policy = false;
};

[[nodiscard]] Verdict judge(Policy policy, const Definition& definition);
[[nodiscard]] Verdict judge(Policy policy, const Dependency& dependency);
// What a dependency declared in the domain does to the claim by being
// declared, apart from any definition resting on it.
[[nodiscard]] Verdict judge_declared(Policy policy, const Dependency& dependency);

struct Claim {
    Outcome outcome = Outcome::Checked;
    // Whether the claim is about a closed domain: an executable whose every
    // input is in the domain. A modular claim and a shared library's are open.
    bool closed = false;
    // The definitions with each outcome, indexed by `Outcome`.
    std::array<std::size_t, 4> definitions{};
    // The open entry points: the external functions of a modular claim, the
    // exported ones of a shared library.
    std::vector<std::string> open_entries;
};

// The claim a domain supports: the weakest of what its definitions, its
// declared dependencies and its exclusions establish, and no stronger than
// Conditional where an entry point is open (MSP-042, MSP-044).
[[nodiscard]] Claim evaluate(const Domain& domain);

// What a build under a profile reports: its domain, and the claim decided of
// it.
struct MemorySafety {
    Domain domain;
    Claim claim;
    // Whether `claim` was decided. It is not where a unit failed before the
    // domain was complete, and then no claim is reported, Checked least of all.
    bool decided = false;
};

// The baseline every claim rests on, versioned and enumerated (MSP-052): what
// is believed of every claim, checked or not, and nothing that is particular
// to a program or a library it calls.
inline constexpr std::uint32_t kBaselineVersion = 1;

struct BaselineAssumption {
    std::string_view identity;
    std::string_view statement;
};

[[nodiscard]] std::span<const BaselineAssumption> baseline();

} // namespace cppl::driver
