#include "cppl/driver/trust_report.hpp"

#include "cppl/artifact/interface.hpp"
#include "cppl/clang/runtime_domain.hpp"
#include "cppl/driver/memory_safety.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/ids.hpp"
#include "report_json.hpp"
#include "trust_model.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <filesystem>
#include <fstream>
#include <ios>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>

namespace cppl::driver {

namespace {

using detail::location;
using detail::optional_string;
using detail::Writer;

std::string_view claim_kind(obligations::ClaimKind kind) {
    switch (kind) {
        case obligations::ClaimKind::Law:
            return "law";
        case obligations::ClaimKind::Proof:
            return "proof";
        case obligations::ClaimKind::LawInstance:
            return "law_instance";
        case obligations::ClaimKind::Contract:
            return "contract";
        case obligations::ClaimKind::OmittedCase:
            return "omitted_case";
        case obligations::ClaimKind::ImpossiblePath:
            return "impossible_path";
    }
    return "unknown";
}

void trust_model(Writer& json, const TrustSummary& summary) {
    json.begin_object();
    json.key("version");
    json.number(1);
    json.key("proof_authority");
    json.string(detail::kProofAuthority);
    json.key("primitive_axioms");
    json.begin_array();
    for (const auto axiom : detail::kPrimitiveAxioms)
        json.string(axiom);
    json.end_array();
    json.key("layers");
    json.begin_object();
    for (const auto& layer : detail::trust_layers(summary)) {
        json.key(layer.name);
        json.begin_array();
        for (const auto component : layer.components)
            json.string(component);
        json.end_array();
    }
    json.end_object();
    json.end_object();
}

void build_record(Writer& json, const BuildRecord& build) {
    json.begin_object();
    json.key("compiler");
    json.string(build.compiler);
    json.key("source_revision");
    json.string(build.source_revision);
    json.key("source_tag");
    json.string(build.source_tag);
    json.key("source_tree");
    json.string(build.source_tree);
    json.key("compiler_build");
    json.string(build.compiler_build);
    json.key("verification_semantics");
    json.string(build.verification_semantics);
    json.key("verifier_semantics_digest");
    json.string(build.verifier_semantics_digest);
    json.key("kernel");
    json.string(build.kernel);
    json.key("formal_core");
    json.string(build.formal_core);
    json.key("interface_format");
    json.number(build.interface_format);
    json.key("clang");
    json.string(build.clang);
    json.key("runtime_compiler");
    json.string(build.runtime_compiler);
    json.key("language");
    json.string(build.language);
    json.key("target");
    json.string(build.target);
    json.key("semantic_flags");
    json.begin_array();
    for (const std::string& flag : build.semantic_flags) {
        json.string(flag);
    }
    json.end_array();
    json.end_object();
}

void counts(Writer& json, const TrustSummary& summary) {
    const auto claims_where = [&summary](auto predicate) {
        return static_cast<std::uint64_t>(std::ranges::count_if(summary.claims, predicate));
    };
    const auto unused = static_cast<std::uint64_t>(
        std::ranges::count_if(summary.trusted, [](const ReportedAssumption& law) { return !law.used; }));
    const auto rows = std::to_array<std::pair<std::string_view, std::uint64_t>>({
        {"laws_proven", summary.proven},
        {"laws_proven_by_written_proof", summary.proven_by_written_proof},
        {"proof_declarations_proven", summary.proofs_proven},
        {"laws_trusted", summary.trusted.size() + summary.memory_trusted.size()},
        {"function_contracts_proven", summary.contracts_proven},
        {"partial_correctness_contracts_proven", summary.partial_contracts_proven},
        {"function_contracts_imported", summary.imports.size()},
        {"call_preconditions_proven", summary.call_preconditions_proven},
        {"defined_operations_proven", summary.defined_operations_proven},
        {"loop_invariants_proven", summary.loop_invariants_proven},
        {"loop_measures_proven", summary.loop_measures_proven},
        {"recursive_call_measures_proven", summary.call_measures_proven},
        {"omitted_cases_proven", summary.omitted_cases_proven},
        {"impossible_paths_proven", summary.impossible_paths_proven},
        {"unresolved_obligations", summary.unresolved},
        {"trust_dependent_claims", claims_where(obligations::rests_on_trusted_laws)},
        {"unsafe_dependent_claims", claims_where(obligations::rests_on_unsafe_code)},
        {"assumption_free_claims", claims_where(assumption_free)},
        {"unused_trusted_laws", unused + static_cast<std::uint64_t>(std::ranges::count_if(
                                             summary.memory_trusted, [](const auto& law) { return !law.used; }))},
        {"library_model_dependent_claims", claims_where(obligations::rests_on_library_models)},
        {"floating_environment_dependent_claims", claims_where(obligations::rests_on_floating_environment)},
        {"vacuous_contracts", claims_where(&obligations::ClaimClosure::vacuous)},
        {"partial_correctness_contracts", claims_where([](const obligations::ClaimClosure& claim) {
             return claim.kind == obligations::ClaimKind::Contract && !claim.total;
         })},
        {"interface_dependent_claims",
         claims_where([](const obligations::ClaimClosure& claim) { return !claim.imported.empty(); })},
        {"runtime_check_dependent_claims", claims_where(obligations::rests_on_runtime_checks)},
        {"unsafe_regions", summary.unsafe.size()},
        {"runtime_validation_sites", summary.runtime_sites.size()},
    });
    json.begin_object();
    for (const auto& [name, value] : rows) {
        json.key(name);
        json.number(value);
    }
    json.end_object();
}

// A contract of another unit, as the interface that recorded it states it and
// what that unit's proof of it rests on, each kind apart. Every text here was
// read from an interface (TRUST.md TCB-XTU-010).
void imported_record(Writer& json, const obligations::ImportedDependency& imported, bool with_direct) {
    json.begin_object();
    json.key("name");
    json.string(imported.name);
    json.key("symbol");
    json.string(imported.symbol);
    json.key("interface");
    json.string(imported.origin);
    json.key("entry");
    json.string(imported.entry.to_hex());
    json.key("correctness");
    json.string(imported.total ? "total" : "partial");
    if (with_direct) {
        json.key("direct");
        json.boolean(imported.direct);
    }
    json.key("trusted_laws");
    json.begin_array();
    for (const artifact::Premise& premise : imported.premises) {
        json.begin_object();
        json.key("name");
        json.string(premise.name);
        json.key("file");
        json.string(premise.file);
        json.key("line");
        json.number(premise.line);
        json.key("identity");
        json.string(premise.identity.to_hex());
        json.end_object();
    }
    json.end_array();
    json.key("library_models");
    json.begin_array();
    for (const artifact::Model& model : imported.models) {
        json.begin_object();
        json.key("name");
        json.string(model.name);
        json.key("identity");
        json.string(model.identity.to_hex());
        json.end_object();
    }

    json.end_array();
    json.key("unsafe_blocks");
    json.begin_array();
    for (const artifact::UnsafeBlock& block : imported.unsafe) {
        json.begin_object();
        json.key("file");
        json.string(block.file);
        json.key("line");
        json.number(block.line);
        json.key("column");
        json.number(block.column);
        json.end_object();
    }
    json.end_array();
    json.key("runtime_checks");
    json.begin_array();
    for (const artifact::RuntimeCheck& check : imported.runtime) {
        json.begin_object();
        json.key("file");
        json.string(check.file);
        json.key("line");
        json.number(check.line);
        json.key("column");
        json.number(check.column);
        json.key("refinement");
        json.string(check.refinement);
        json.key("predicate");
        json.string(check.predicate);
        json.key("owner");
        json.string(check.owner);
        json.key("probe_offset");
        json.number(check.offset);
        json.end_object();
    }
    json.end_array();
    json.key("contracts");
    json.begin_array();
    for (const artifact::Dependency& dependency : imported.depends) {
        json.begin_object();
        json.key("symbol");
        json.string(dependency.symbol);
        json.key("entry");
        json.string(dependency.entry.to_hex());
        json.end_object();
    }
    json.end_array();
    json.end_object();
}

// One proven claim and everything it rests on (TRUST.md Annex C.2). Whether
// its trusted closure is empty is stated outright, so no consumer has to read
// prose or recompute it to tell (Annex C.5).
void claim_record(Writer& json, const obligations::ClaimClosure& claim) {
    json.begin_object();
    json.key("kind");
    json.string(claim_kind(claim.kind));
    json.key("subject");
    json.string(claim.subject);
    json.key("symbol");
    optional_string(json, claim.symbol);
    json.key("vir_function");
    if (claim.function)
        json.number(claim.function->value);
    else
        json.null();
    json.key("location");
    location(json, claim.location);
    json.key("identity");
    json.string(claim.identity.digest.to_hex());
    json.key("status");
    json.string("PROVEN");
    json.key("correctness");
    if (claim.kind == obligations::ClaimKind::Contract) {
        json.string(claim.total ? "total" : "partial");
    } else {
        json.null();
    }
    // Whether a contract holds vacuously, its body having no path that returns
    // normally (SPEC.md CLASS-002); null for a claim that is not a contract.
    json.key("vacuous");
    if (claim.kind == obligations::ClaimKind::Contract) {
        json.boolean(claim.vacuous);
    } else {
        json.null();
    }
    json.key("assumption_free");
    json.boolean(assumption_free(claim));
    json.key("trusted_closure_empty");
    json.boolean(!obligations::rests_on_trusted_laws(claim));
    json.key("trusted_laws");
    json.begin_array();
    for (const obligations::TrustedPremise& premise : claim.premises) {
        json.begin_object();
        json.key("name");
        json.string(premise.name);
        json.key("location");
        location(json, premise.location);
        json.key("identity");
        json.string(premise.identity.digest.to_hex());
        json.key("direct");
        json.boolean(premise.direct);
        json.end_object();
    }
    for (const auto& use : claim.memory_uses) {
        json.begin_object();
        json.key("name");
        json.string(use.name);
        json.key("identity");
        json.string(use.identity.to_hex());
        json.key("location");
        location(json, use.location);
        json.key("direct");
        json.boolean(use.direct);
        json.key("request");
        json.string(use.request);
        json.end_object();
    }
    json.end_array();
    json.key("unsafe_blocks");
    json.begin_array();
    for (const obligations::UnsafeDependency& dependency : claim.unsafe) {
        json.begin_object();
        json.key("location");
        location(json, dependency.location);
        json.key("direct");
        json.boolean(dependency.direct);
        json.end_object();
    }
    json.end_array();
    json.key("library_models");
    json.begin_array();
    for (const obligations::LibraryDependency& dependency : claim.library) {
        json.begin_object();
        json.key("model");
        json.string(source::describe_model(dependency.model));
        json.key("direct");
        json.boolean(dependency.direct);
        json.end_object();
    }
    json.end_array();
    // The default floating-point environment the claim assumes, if it does,
    // and where it rests on it: in its own contract or body, through a
    // verified call or through an imported contract (SPEC.md FLOAT-004).
    json.key("floating_environment");
    if (obligations::rests_on_floating_environment(claim)) {
        json.begin_object();
        json.key("assumption");
        json.string("default floating-point environment");
        json.key("through");
        json.string(!claim.floating_environment.has_value() ? "imported_contract"
                    : *claim.floating_environment           ? "own_contract_or_body"
                                                            : "verified_call");
        json.end_object();
    } else {
        json.null();
    }
    json.key("runtime_checks");
    json.begin_array();
    for (const obligations::RuntimeCheck& check : claim.runtime) {
        json.begin_object();
        json.key("location");
        location(json, check.location);
        json.key("refinement");
        json.string(check.refinement);
        json.key("predicate");
        json.string(check.predicate);
        json.key("function");
        json.string(check.function);
        json.key("owner");
        json.string(check.owner);
        json.key("probe_offset");
        json.number(check.offset);
        json.key("direct");
        json.boolean(check.direct);
        json.end_object();
    }
    json.end_array();
    json.key("imported_contracts");
    json.begin_array();
    for (const obligations::ImportedDependency& imported : claim.imported) {
        imported_record(json, imported, true);
    }
    json.end_array();
    json.key("proof_dependencies");
    json.begin_array();
    for (const obligations::ClaimUse& use : claim.uses) {
        json.begin_object();
        json.key("kind");
        json.string(claim_kind(use.kind));
        json.key("name");
        json.string(use.name);
        json.key("symbol");
        optional_string(json, use.symbol);
        json.key("location");
        location(json, use.location);
        json.end_object();
    }
    json.end_array();
    json.key("evidence_indices");
    json.begin_array();
    for (const auto index : claim.evidence_indices)
        json.number(index);
    json.end_array();
    json.end_object();
}

void proof_graph(Writer& json, const TrustSummary& summary) {
    json.begin_object();
    json.key("version");
    json.number(1);
    json.key("nodes");
    json.begin_array();
    for (const auto& node : summary.proof_graph) {
        json.begin_object();
        json.key("unit");
        json.string(node.unit);
        json.key("origin");
        json.string(node.origin);
        json.key("subject");
        json.string(node.subject);
        json.key("location");
        location(json, node.location);
        json.key("vir_law");
        if (node.law)
            json.number(*node.law);
        else
            json.null();
        json.key("vir_proof");
        if (node.proof)
            json.number(*node.proof);
        else
            json.null();
        json.key("written_proof");
        optional_string(json, node.written);
        json.key("imported_law");
        optional_string(json, node.imported);
        json.key("status");
        json.string(node.evidence ? "PROVEN" : "TRUSTED");
        json.key("evidence_identity");
        if (node.evidence)
            json.string(node.evidence->to_hex());
        else
            json.null();
        json.key("definitions");
        json.begin_array();
        for (const auto& name : node.definitions)
            json.string(name);
        json.end_array();
        json.end_object();
    }
    json.end_array();
    json.end_object();
}

// A trusted assumption (TRUST.md Annex C.3): what it states, where, and
// whether a proven claim of its unit rests on it. The proposition is the one
// the kernel is given as a premise, in the kernel's notation.
void trusted_laws(Writer& json, const TrustSummary& summary) {
    json.begin_array();
    for (const ReportedAssumption& law : summary.trusted) {
        json.begin_object();
        json.key("name");
        json.string(law.premise.name);
        json.key("location");
        location(json, law.premise.location);
        json.key("identity");
        json.string(law.premise.identity.digest.to_hex());
        json.key("status");
        json.string("TRUSTED");
        json.key("kind");
        json.string("proposition");
        json.key("proposition");
        json.string(kernel::describe(law.premise.proposition));
        json.key("admits");
        json.null();
        json.key("used");
        json.boolean(law.used);
        json.end_object();
    }
    // A memory assumption is consumed only by explicit requests (TRUSTED-010).
    for (const obligations::TrustedMemoryAssumption& law : summary.memory_trusted) {
        json.begin_object();
        json.key("name");
        json.string(law.name);
        json.key("location");
        location(json, law.location);
        json.key("identity");
        json.string(law.identity.digest.to_hex());
        json.key("status");
        json.string("TRUSTED");
        json.key("kind");
        json.string("memory");
        json.key("proposition");
        json.null();
        json.key("admits");
        json.string(law.statement);
        json.key("used");
        json.boolean(law.used);
        json.end_object();
    }
    json.end_array();
}

void unsafe_regions(Writer& json, const TrustSummary& summary) {
    json.begin_array();
    for (const UnsafeBoundary& boundary : summary.unsafe) {
        json.begin_object();
        json.key("status");
        json.string("UNSAFE");
        json.key("kind");
        json.string(boundary.function.empty() ? "block" : "function");
        json.key("location");
        location(json, boundary.location);
        json.key("function");
        optional_string(json, boundary.function);
        json.key("verified_function");
        optional_string(json, boundary.function.empty() ? boundary.owner : std::string{});
        json.end_object();
    }
    json.end_array();
}

void runtime_sites(Writer& json, const TrustSummary& summary) {
    json.begin_array();
    for (const obligations::RuntimeCheck& check : summary.runtime_sites) {
        json.begin_object();
        json.key("status");
        json.string("RUNTIME-CHECKED");
        json.key("location");
        location(json, check.location);
        json.key("refinement");
        json.string(check.refinement);
        json.key("predicate");
        json.string(check.predicate);
        json.key("function");
        json.string(check.function);
        json.key("owner");
        json.string(check.owner);
        json.key("probe_offset");
        json.number(check.offset);
        json.end_object();
    }
    json.end_array();
}

// What a profile build claims of memory safety (RFC 0031 MSP-038, MSP-039,
// MSP-052; SPEC.md MEM-046, STDOBL-063): the policy each part was judged under, the claim, its scope, each
// runtime-bearing definition with its outcome and what it rests on, the open
// entry points, what the units declare, the configuration each unit's library
// models are bound to, and the versioned baseline. Each
// outcome is the one `judge` gives, as the text report's is.
void memory_safety(Writer& json, const MemorySafety& safety) {
    const Domain& domain = safety.domain;
    json.begin_object();
    json.key("policy");
    json.string(describe(domain.policy));
    json.key("requested");
    json.begin_array();
    for (const Policy policy : domain.requested) {
        json.string(describe(policy));
    }
    json.end_array();
    json.key("claim");
    json.string(key_of(safety.claim.outcome));
    json.key("scope");
    json.string(domain.scope == Scope::Modular      ? "modular"
                : domain.scope == Scope::Executable ? "executable"
                                                    : "shared_library");
    json.key("closed");
    json.boolean(safety.claim.closed);
    json.key("definitions");
    json.begin_array();
    for (const Definition& definition : domain.definitions) {
        const Verdict verdict = judge(domain.policy, definition);
        json.begin_object();
        json.key("kind");
        json.string(describe(definition.kind));
        json.key("name");
        json.string(definition.name);
        json.key("symbol");
        optional_string(json, definition.symbol);
        json.key("location");
        location(json, definition.location);
        json.key("coverage");
        json.string(definition.coverage == Coverage::Checked      ? "checked"
                    : definition.coverage == Coverage::NotModeled ? "not_modeled"
                                                                  : "declared_unsafe");
        json.key("outcome");
        json.string(key_of(verdict.outcome));
        json.key("reason");
        json.string(verdict.reason);
        json.key("external");
        json.boolean(definition.external);
        json.key("main");
        json.boolean(definition.main);
        json.key("dependencies");
        json.begin_array();
        for (const Dependency& dependency : definition.dependencies) {
            const Verdict rests = judge(domain.policy, dependency);
            json.begin_object();
            json.key("kind");
            json.string(describe(dependency.kind));
            json.key("subject");
            json.string(subject_of(dependency));
            json.key("location");
            location(json, dependency.location);
            json.key("outcome");
            json.string(key_of(rests.outcome));
            json.end_object();
        }
        json.end_array();
        json.end_object();
    }
    json.end_array();
    json.key("open_entries");
    json.begin_array();
    for (const std::string& entry : safety.claim.open_entries) {
        json.string(entry);
    }
    json.end_array();
    json.key("declared");
    json.begin_array();
    for (const Dependency& dependency : domain.declared) {
        json.begin_object();
        json.key("kind");
        json.string(describe(dependency.kind));
        json.key("subject");
        json.string(subject_of(dependency));
        json.key("outcome");
        json.string(key_of(judge_declared(domain.policy, dependency).outcome));
        json.end_object();
    }
    json.end_array();
    // The configuration the library models are bound to in each unit, or why
    // none is (SPEC.md STDOBL-063).
    json.key("library_models");
    json.begin_array();
    for (const LibraryModels& library : domain.libraries) {
        json.begin_object();
        json.key("unit");
        json.string(library.unit);
        json.key("configuration");
        optional_string(json, library.configuration);
        json.key("binding");
        optional_string(json, library.binding);
        json.key("refusal");
        optional_string(json, library.refusal);
        json.end_object();
    }
    json.end_array();
    json.key("baseline");
    json.begin_object();
    json.key("version");
    json.number(kBaselineVersion);
    json.key("assumptions");
    json.begin_array();
    for (const BaselineAssumption& assumption : baseline()) {
        json.begin_object();
        json.key("identity");
        json.string(assumption.identity);
        json.key("statement");
        json.string(assumption.statement);
        json.end_object();
    }
    json.end_array();
    json.end_object();
    json.end_object();
}

} // namespace

bool assumption_free(const obligations::ClaimClosure& claim) {
    return claim.imported.empty() && !obligations::rests_on_trusted_laws(claim) &&
           !obligations::rests_on_unsafe_code(claim) && !obligations::rests_on_library_models(claim) &&
           !obligations::rests_on_floating_environment(claim);
}

std::string render_trust_report(const TrustSummary& summary, const BuildRecord& build) {
    Writer json;
    json.begin_object();
    json.key("format");
    json.string("cppl-trust-report");
    json.key("version");
    const bool uses_memory =
        std::ranges::any_of(summary.claims, [](const auto& claim) { return !claim.memory_uses.empty(); });
    if (uses_memory)
        json.number(kMemoryUseTrustReportVersion);
    else
        json.number(summary.memory_safety.has_value() ? kProfileTrustReportVersion : kTrustReportVersion);
    json.key("string_encoding");
    json.string("percent");
    json.key("build");
    build_record(json, build);
    json.key("trust_model");
    trust_model(json, summary);
    // FFI-010 applies even when the runtime scan found no foreign calls.
    if (!summary.objective_cpp_units.empty()) {
        json.key("objective_cpp");
        json.begin_object();
        json.key("units");
        json.begin_array();
        for (const auto& unit : summary.objective_cpp_units)
            json.string(unit);
        json.end_array();
        json.key("checked");
        json.begin_array();
        json.string("verified_functions");
        json.string("laws");
        json.string("proof_declarations");
        json.end_array();
        json.key("objective_c");
        json.string("UNVERIFIED");
        json.key("other_functions");
        json.string("UNVERIFIED");
        json.end_object();
    }
    json.key("counts");
    counts(json, summary);
    json.key("claims");
    json.begin_array();
    for (const obligations::ClaimClosure& claim : summary.claims) {
        claim_record(json, claim);
    }
    json.end_array();
    json.key("trusted_laws");
    trusted_laws(json, summary);
    json.key("proof_graph");
    proof_graph(json, summary);
    json.key("imported_contracts");
    json.begin_array();
    for (const obligations::ImportedDependency& imported : summary.imports) {
        imported_record(json, imported, false);
    }
    json.end_array();
    json.key("unsafe_regions");
    unsafe_regions(json, summary);
    json.key("runtime_validation_sites");
    runtime_sites(json, summary);
    json.key("unverified_ffi_boundaries");
    json.string(summary.boundary_scans.empty() ? "not_analysed" : "source_sites");
    json.key("boundary_scans");
    json.begin_array();
    for (const auto& scan : summary.boundary_scans) {
        json.begin_object();
        json.key("unit");
        json.string(scan.unit);
        json.key("scope");
        json.string("non_system_runtime_syntax");
        json.key("complete");
        json.boolean(scan.complete);
        json.key("sites");
        json.begin_array();
        for (const auto& site : scan.sites) {
            json.begin_object();
            json.key("kind");
            json.string(clangbridge::describe(site.kind));
            json.key("status");
            json.string("UNVERIFIED");
            json.key("location");
            location(json, site.location);
            json.key("name");
            optional_string(json, site.name);
            json.key("symbol");
            optional_string(json, site.symbol);
            json.end_object();
        }
        json.end_array();
        json.end_object();
    }
    json.end_array();
    // No solver, plugin or external checker is trusted without evidence the
    // kernel checks (TRUST.md Annex C.4).
    json.key("trusted_solvers");
    json.begin_array();
    json.end_array();
    json.key("directly_trusted_automation");
    json.begin_array();
    json.end_array();
    // Every claim is also relative to the translation from C++ to the core,
    // which is trusted and not verified (TRUST.md 7 to 17, 29).
    json.key("trusted_translation");
    json.begin_object();
    json.key("verified");
    json.boolean(false);
    json.key("components");
    json.begin_array();
    for (const std::string_view component :
         {"clang_semantics", "bridge", "elaboration", "obligation_construction", "erasure_check"}) {
        json.string(component);
    }
    json.end_array();
    json.end_object();
    // An interface's integrity is checked and its origin is not (TRUST.md
    // TCB-XTU-010). That holds of every interface imported, whether or not a
    // claim rests on a contract it records; `imported_contracts` says which do.
    // What this compile relies on of another unit holds of a program only
    // where a link cppl drives binds each record to what it links (SPEC.md
    // BIND-005); a compile never establishes that, and a command that compiled
    // and linked did, under what its link assumes (BIND-007, BIND-008).
    json.key("implementation_binding");
    if (summary.link.has_value() && !summary.imports.empty()) {
        json.string("validated");
    } else {
        json.string(summary.imports.empty() ? "none_relied" : "conditional");
    }
    if (summary.link.has_value()) {
        json.key("link_binding");
        json.begin_object();
        json.key("records_bound");
        json.number(summary.link->records);
        json.key("records_relied_on");
        json.number(summary.link->relied);
        json.key("records_assumed_of_loaded_libraries");
        json.number(summary.link->loaded);
        json.key("unchecked_link_inputs");
        json.string("assumed_not_to_define_a_bound_symbol");
        json.end_object();
    }
    json.key("interface_provenance");
    json.string(summary.imports.empty() && summary.interfaces_imported == 0 ? "none_imported" : "unauthenticated");
    // Only a build under a memory safety profile reports one, and only one
    // whose claim was decided and not Rejected writes a report at all.
    if (summary.memory_safety.has_value() && summary.memory_safety->decided) {
        json.key("memory_safety");
        memory_safety(json, *summary.memory_safety);
    }
    json.end_object();
    return std::move(json).take();
}

std::expected<void, std::string> write_trust_report(const std::string& path, std::string_view text) {
    // Named by its content, so two compiles writing the same report at once
    // write the same bytes to the same partial file.
    const std::filesystem::path destination(path);
    std::filesystem::path partial = destination;
    partial += ".partial-" + source::hash_bytes(text).to_short_hex(16);
    if (!write_scratch_file(partial, text)) {
        return std::unexpected("could not write '" + partial.string() + "'");
    }
    std::error_code error;
    std::filesystem::rename(partial, destination, error);
    if (error) {
        std::filesystem::remove(partial, error);
        return std::unexpected("could not replace '" + path + "'");
    }
    return {};
}

void withdraw_trust_report(const std::string& path) {
    // Only a file that is a report is removed: the option names a path the
    // build chose, and a mistyped one must not cost the file it names.
    std::ifstream stream(path, std::ios::binary);
    if (!stream) {
        return;
    }
    std::string first(kTrustReportPrefix.size(), '\0');
    stream.read(first.data(), static_cast<std::streamsize>(first.size()));
    first.resize(static_cast<std::size_t>(stream.gcount()));
    stream.close();
    if (first != kTrustReportPrefix) {
        return;
    }
    std::error_code error;
    std::filesystem::remove(path, error);
}

} // namespace cppl::driver
