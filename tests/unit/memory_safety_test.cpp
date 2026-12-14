// The memory safety profile's policy, domain and claim (RFC 0031 workstream A,
// compiler/driver/src/memory_safety.cpp).
//
// A claim is never stronger than any part of it, the strict policy admits no
// program-specific dependency, an open entry point makes a claim conditional,
// and anything the domain cannot account for rejects it.

#include "cppl/driver/memory_safety.hpp"
#include "cppl/testing/test.hpp"

#include <array>
#include <cstddef>
#include <string>
#include <utility>
#include <vector>

using cppl::driver::Coverage;
using cppl::driver::Definition;
using cppl::driver::Dependency;
using cppl::driver::DependencyKind;
using cppl::driver::Domain;
using cppl::driver::Exclusion;
using cppl::driver::Outcome;
using cppl::driver::Policy;
using cppl::driver::Scope;

namespace {

constexpr std::array kOutcomes{Outcome::Checked, Outcome::Conditional, Outcome::Unchecked, Outcome::Rejected};
constexpr std::array kPolicies{Policy::Ordinary, Policy::MemorySafe, Policy::MemorySafeStrict};

Definition checked_function(std::string name, bool external = false) {
    Definition definition;
    definition.name = std::move(name);
    definition.coverage = Coverage::Checked;
    definition.external = external;
    return definition;
}

Dependency dependency(DependencyKind kind) {
    Dependency result;
    result.kind = kind;
    result.name = "x";
    return result;
}

Domain domain_of(Policy policy, Scope scope, std::vector<Definition> definitions) {
    Domain domain;
    domain.policy = policy;
    domain.requested = {policy};
    domain.scope = scope;
    domain.definitions = std::move(definitions);
    return domain;
}

} // namespace

// SPEC: MEM-034
CPPL_TEST(the_stronger_policy_governs_in_either_order) {
    for (const Policy left : kPolicies) {
        for (const Policy right : kPolicies) {
            const Policy both = cppl::driver::strongest(left, right);
            CPPL_CHECK(both == cppl::driver::strongest(right, left));
            CPPL_CHECK(both >= left);
            CPPL_CHECK(both >= right);
            CPPL_CHECK(both == (left < right ? right : left));
        }
    }
    CPPL_CHECK(cppl::driver::policy_named("memory-safe") == Policy::MemorySafe);
    CPPL_CHECK(cppl::driver::policy_named("memory-safe-strict") == Policy::MemorySafeStrict);
    CPPL_CHECK(!cppl::driver::policy_named("ordinary").has_value());
    CPPL_CHECK(!cppl::driver::policy_named("").has_value());
    CPPL_CHECK(!cppl::driver::policy_named("memory-safe-strict2").has_value());
}

// SPEC: MEM-041
CPPL_TEST(a_claim_is_never_stronger_than_any_part_of_it) {
    for (const Outcome left : kOutcomes) {
        for (const Outcome right : kOutcomes) {
            const Outcome both = cppl::driver::weaker(left, right);
            CPPL_CHECK(both == cppl::driver::weaker(right, left));
            CPPL_CHECK(both >= left);
            CPPL_CHECK(both >= right);
        }
    }
    // A conditional part keeps the claim conditional however many checked
    // parts are joined to it: linking or aggregation promotes nothing.
    std::vector<Definition> definitions{checked_function("g")};
    definitions.back().dependencies.push_back(dependency(DependencyKind::LibraryModel));
    definitions.insert(definitions.end(), 8, checked_function("f"));
    const auto claim = cppl::driver::evaluate(domain_of(Policy::MemorySafe, Scope::Executable, definitions));
    CPPL_CHECK(claim.outcome == Outcome::Conditional);
    CPPL_CHECK_EQ(claim.definitions[static_cast<std::size_t>(Outcome::Checked)], std::size_t{8});
    CPPL_CHECK_EQ(claim.definitions[static_cast<std::size_t>(Outcome::Conditional)], std::size_t{1});
}

// SPEC: MEM-037
CPPL_TEST(a_definition_not_modeled_is_rejected_under_either_policy) {
    Definition unmodeled = checked_function("f");
    unmodeled.coverage = Coverage::NotModeled;
    unmodeled.reason = "its runtime operations are not modeled by the profile yet";
    for (const Policy policy : {Policy::MemorySafe, Policy::MemorySafeStrict}) {
        const auto verdict = cppl::driver::judge(policy, unmodeled);
        CPPL_CHECK(verdict.outcome == Outcome::Rejected);
        CPPL_CHECK(!verdict.policy);
        CPPL_CHECK(verdict.reason.find("not modeled") != std::string::npos);
        const auto claim = cppl::driver::evaluate(domain_of(policy, Scope::Executable, {unmodeled}));
        CPPL_CHECK(claim.outcome == Outcome::Rejected);
    }
}

// SPEC: MEM-038
CPPL_TEST(a_declared_unsafe_boundary_is_unchecked_and_the_strict_policy_refuses_it) {
    Definition boundary = checked_function("raw");
    boundary.coverage = Coverage::DeclaredUnsafe;
    CPPL_CHECK(cppl::driver::judge(Policy::MemorySafe, boundary).outcome == Outcome::Unchecked);
    const auto strict = cppl::driver::judge(Policy::MemorySafeStrict, boundary);
    CPPL_CHECK(strict.outcome == Outcome::Rejected);
    CPPL_CHECK(strict.policy);
}

// SPEC: MEM-038, MEM-039, MEM-040
CPPL_TEST(each_dependency_counts_as_its_category_and_the_strict_policy_admits_none_unresolved) {
    struct Row {
        DependencyKind kind;
        Outcome permissive;
        Outcome strict;
    };
    for (const Row& row : {Row{DependencyKind::UnsafeCode, Outcome::Conditional, Outcome::Rejected},
                           Row{DependencyKind::TrustedLaw, Outcome::Conditional, Outcome::Rejected},
                           Row{DependencyKind::TrustedMemoryLaw, Outcome::Conditional, Outcome::Rejected},
                           Row{DependencyKind::CheckedLibrary, Outcome::Checked, Outcome::Checked},
                           Row{DependencyKind::LibraryModel, Outcome::Conditional, Outcome::Rejected},
                           Row{DependencyKind::UnsupportedLibrary, Outcome::Rejected, Outcome::Rejected},
                           Row{DependencyKind::ImportedContract, Outcome::Conditional, Outcome::Rejected}}) {
        CPPL_CHECK(cppl::driver::judge(Policy::MemorySafe, dependency(row.kind)).outcome == row.permissive);
        CPPL_CHECK(cppl::driver::judge(Policy::MemorySafeStrict, dependency(row.kind)).outcome == row.strict);
        // Through a checked definition, the dependency is the definition's
        // outcome, and the claim's.
        Definition resting = checked_function("f");
        resting.dependencies.push_back(dependency(row.kind));
        CPPL_CHECK(cppl::driver::judge(Policy::MemorySafe, resting).outcome == row.permissive);
        CPPL_CHECK(cppl::driver::judge(Policy::MemorySafeStrict, resting).outcome == row.strict);
        CPPL_CHECK(cppl::driver::evaluate(domain_of(Policy::MemorySafeStrict, Scope::Executable, {resting})).outcome ==
                   row.strict);
    }
}

// SPEC: MEM-039
CPPL_TEST(a_declared_memory_assumption_rejects_a_strict_claim_even_unused) {
    Domain strict = domain_of(Policy::MemorySafeStrict, Scope::Executable, {checked_function("main")});
    strict.declared.push_back(dependency(DependencyKind::TrustedMemoryLaw));
    const auto verdict =
        cppl::driver::judge_declared(Policy::MemorySafeStrict, dependency(DependencyKind::TrustedMemoryLaw));
    CPPL_CHECK(verdict.outcome == Outcome::Rejected);
    CPPL_CHECK(verdict.policy);
    CPPL_CHECK(cppl::driver::evaluate(strict).outcome == Outcome::Rejected);
    // The permissive policy counts it only where a definition rests on it.
    Domain permissive = strict;
    permissive.policy = Policy::MemorySafe;
    CPPL_CHECK(cppl::driver::evaluate(permissive).outcome == Outcome::Checked);
}

// An imported interface is declared only once it records a policy no weaker
// than the one that governs, and then counts only where a definition rests on
// what it records, under either policy; one recorded under a weaker policy is
// excluded before it is declared.
//
// SPEC: MEM-054
CPPL_TEST(a_declared_compatible_interface_counts_only_through_what_rests_on_it) {
    for (const Policy policy : {Policy::MemorySafe, Policy::MemorySafeStrict}) {
        Domain domain = domain_of(policy, Scope::Executable, {checked_function("main")});
        domain.declared.push_back(dependency(DependencyKind::ImportedContract));
        CPPL_CHECK(cppl::driver::judge_declared(policy, dependency(DependencyKind::ImportedContract)).outcome ==
                   Outcome::Checked);
        CPPL_CHECK(cppl::driver::evaluate(domain).outcome == Outcome::Checked);
    }
}

// SPEC: MEM-043
CPPL_TEST(only_an_executable_is_closed_and_an_open_entry_makes_a_claim_conditional) {
    const std::vector<Definition> definitions{checked_function("entry", true), checked_function("helper")};
    const auto executable = cppl::driver::evaluate(domain_of(Policy::MemorySafe, Scope::Executable, definitions));
    CPPL_CHECK(executable.closed);
    CPPL_CHECK(executable.outcome == Outcome::Checked);
    CPPL_CHECK(executable.open_entries.empty());
    for (const Scope scope : {Scope::Modular, Scope::SharedLibrary}) {
        for (const Policy policy : {Policy::MemorySafe, Policy::MemorySafeStrict}) {
            const auto open = cppl::driver::evaluate(domain_of(policy, scope, definitions));
            CPPL_CHECK(!open.closed);
            CPPL_CHECK(open.outcome == Outcome::Conditional);
            CPPL_CHECK(open.open_entries == std::vector<std::string>{"entry"});
            // With no external function, nothing is open to a caller.
            const auto internal = cppl::driver::evaluate(domain_of(policy, scope, {checked_function("helper")}));
            CPPL_CHECK(!internal.closed);
            CPPL_CHECK(internal.outcome == Outcome::Checked);
        }
    }
}

// SPEC: MEM-044
CPPL_TEST(anything_the_domain_cannot_account_for_rejects_the_claim) {
    Domain domain = domain_of(Policy::MemorySafe, Scope::Executable, {checked_function("main")});
    CPPL_CHECK(cppl::driver::evaluate(domain).outcome == Outcome::Checked);
    Exclusion exclusion;
    exclusion.subject = "the link input 'x.o'";
    exclusion.reason = "no evidence binds it";
    domain.exclusions.push_back(exclusion);
    CPPL_CHECK(cppl::driver::evaluate(domain).outcome == Outcome::Rejected);
}

// SPEC: MEM-045
CPPL_TEST(the_baseline_is_versioned_and_names_no_program_assumption) {
    CPPL_CHECK_EQ(cppl::driver::kBaselineVersion, 1U);
    CPPL_CHECK_EQ(cppl::driver::baseline().size(), std::size_t{9});
    for (const auto& assumption : cppl::driver::baseline()) {
        CPPL_CHECK(!assumption.identity.empty());
        CPPL_CHECK(!assumption.statement.empty());
    }
}
