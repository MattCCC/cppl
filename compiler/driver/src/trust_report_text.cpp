#include "trust_report_text.hpp"

#include "cppl/artifact/interface.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/clang/runtime_domain.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/trust_report.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/verifier_semantics.hpp"
#include "memory_safety_report.hpp"
#include "trust_model.hpp"

#include <algorithm>
#include <cstddef>
#include <iostream>
#include <map>
#include <string>
#include <utility>

// The trust report as text, which `--cppl-trust-report` prints (TRUST.md 36).
// The JSON document is rendered from the same summary by trust_report.cpp.
namespace cppl::driver::detail {

namespace {

// A trusted law as the report names it: where it is declared, so the
// assumption can be audited there.
std::string declared_at(const obligations::TrustedPremise& premise) {
    return premise.name + " (" + premise.location.file + ":" + std::to_string(premise.location.line) + ")";
}

std::string declared_at(const obligations::TrustedMemoryAssumption& assumption) {
    return assumption.name + " (" + assumption.location.file + ":" + std::to_string(assumption.location.line) + ")";
}

std::string claim_name(const obligations::ClaimClosure& claim) {
    const std::string where = " (" + claim.location.file + ":" + std::to_string(claim.location.line) + ")";
    switch (claim.kind) {
        case obligations::ClaimKind::Law:
            return "law " + claim.subject + where;
        case obligations::ClaimKind::Proof:
            return "proof " + claim.subject + where;
        case obligations::ClaimKind::LawInstance:
            return "proof " + claim.subject + " of a law instance" + where;
        case obligations::ClaimKind::Contract:
            return "contract of " + claim.subject + where;
        case obligations::ClaimKind::OmittedCase:
            return "omitted " + claim.subject + where;
        case obligations::ClaimKind::ImpossiblePath:
            return "unreachable runtime path " + claim.subject + where;
    }
    return claim.subject + where;
}

// How a trusted law reaches a claim that does not name it itself.
std::string reached_through(obligations::ClaimKind kind) {
    switch (kind) {
        case obligations::ClaimKind::OmittedCase:
            return "through the proof it is written in";
        case obligations::ClaimKind::Contract:
            return "through a proof or verified call it uses";
        case obligations::ClaimKind::Law:
        case obligations::ClaimKind::Proof:
        case obligations::ClaimKind::LawInstance:
        case obligations::ClaimKind::ImpossiblePath:
            return "through a proof it uses";
    }
    return "through what it uses";
}

std::string written_at(const source::SourceLocation& location) {
    return location.file + ":" + std::to_string(location.line) + ":" + std::to_string(location.column);
}

// Keep ordinary locations readable. Where #line makes them ambiguous,
// distinguish *all* occurrences, including the first, the same way in the
// inventory and every dependent claim (RUNTIMECHECK-014).
class SiteNames {
  public:
    explicit SiteNames(const auto& sites) {
        for (const auto& site : sites)
            ++counts_[{site.refinement, position(site)}];
    }

    std::string suffix(const auto& site) const {
        const auto count = counts_.find({site.refinement, position(site)});
        if (count == counts_.end() || count->second < 2)
            return {};
        return " [" + artifact::displayed(site.owner) + ", probe " + std::to_string(site.offset) + "]";
    }

  private:
    static std::string position(const obligations::RuntimeCheck& site) {
        return written_at(site.location);
    }
    static std::string position(const artifact::RuntimeCheck& site) {
        return written_at({site.file, site.line, site.column});
    }
    std::map<std::pair<std::string, std::string>, std::size_t> counts_;
};

// An imported contract as the report names it: the function, the interface that
// recorded it, and that record's identity.
std::string imported_from(const obligations::ImportedDependency& imported) {
    return "contract of " + imported.name + " [" + imported.symbol + "], imported from " + imported.origin +
           ", entry " + imported.entry.to_short_hex(16);
}

// What another unit's proof of an imported contract rests on, each kind apart,
// and what it was itself proven through, so a claim's closure is complete
// however many units it crosses (SPEC.md TUBOUND-006, TRUST.md TCB-PROV-004).
// Every text is the interface's, so it is shown escaped (TRUST.md TCB-XTU-010).
void print_depends(const obligations::ImportedDependency& imported) {
    for (const artifact::Premise& premise : imported.premises) {
        std::cout << "      whose proof rests on trusted law " << artifact::displayed(premise.name) << " ("
                  << artifact::displayed(premise.file) << ":" << premise.line << "), identity "
                  << premise.identity.to_short_hex(16) << "\n";
    }
    for (const artifact::UnsafeBlock& block : imported.unsafe) {
        std::cout << "      whose proof rests on unsafe block (" << artifact::displayed(block.file) << ":" << block.line
                  << ":" << block.column << ")\n";
    }
    for (const artifact::Model& model : imported.models) {
        std::cout << "      whose proof rests on the " << artifact::displayed(model.name) << "\n";
    }
    const SiteNames sites(imported.runtime);
    for (const artifact::RuntimeCheck& check : imported.runtime) {
        std::cout << "      whose proof rests on the validation of " << artifact::displayed(check.refinement) << " ("
                  << artifact::displayed(check.file) << ":" << check.line << ":" << check.column << ")"
                  << sites.suffix(check) << "\n";
    }
    for (const artifact::Dependency& dependency : imported.depends) {
        std::cout << "      which rests on the contract of [" << artifact::displayed(dependency.symbol) << "], entry "
                  << dependency.entry.to_short_hex(16) << "\n";
    }
}

// The proven claims of one kind that rest on nothing, those that rest on at
// least one trusted law, and for claims about runtime code those that rest on
// unsafe code. All are PROVEN; only the first are proven outright (TRUST.md
// 3.2, TCB-REPORT-005).
void print_closure_counts(const TrustSummary& summary, obligations::ClaimKind kind) {
    const auto of_kind = [&summary, kind](auto predicate) {
        return std::ranges::count_if(summary.claims, [kind, &predicate](const obligations::ClaimClosure& claim) {
            return claim.kind == kind && predicate(claim);
        });
    };
    std::cout << "  assumption-free:           " << of_kind(assumption_free) << "\n";
    std::cout << "  relative to trusted laws:  " << of_kind(obligations::rests_on_trusted_laws) << "\n";
    if (kind == obligations::ClaimKind::Contract || kind == obligations::ClaimKind::OmittedCase ||
        kind == obligations::ClaimKind::ImpossiblePath) {
        std::cout << "  relying on unsafe code:    " << of_kind(obligations::rests_on_unsafe_code) << "\n";
        std::cout << "  relying on imported contracts: "
                  << of_kind([](const obligations::ClaimClosure& claim) { return !claim.imported.empty(); }) << "\n";
        std::cout << "  relying on runtime checks: " << of_kind(obligations::rests_on_runtime_checks) << "\n";
    }
}

} // namespace

void print_trust_report(const Options& options, const TrustSummary& summary) {
    std::cout << "C++L Trust Report\n\n";
    // An Objective-C++ unit is checked only where it is C++L, and every count
    // below is of that. Its Objective-C, and each function in it that is not
    // verified, is native code that no claim covers (RFC 0032 CLI-019).
    bool objective_cpp = false;
    for (const Input& input : options.inputs) {
        if (input.language == Language::ObjectiveCpp) {
            objective_cpp = true;
            std::cout << "Objective-C++ unit:          " << input.path
                      << ": only its verified functions, laws and proof declarations are checked; its Objective-C "
                         "and its other functions are native code that no claim below covers\n";
        }
    }
    if (objective_cpp) {
        std::cout << "\n";
    }
    std::cout << "Laws proven:                 " << summary.proven << "\n";
    std::cout << "  by a written proof:        " << summary.proven_by_written_proof << "\n";
    print_closure_counts(summary, obligations::ClaimKind::Law);
    std::cout << "Proof declarations proven:   " << summary.proofs_proven << "\n";
    print_closure_counts(summary, obligations::ClaimKind::Proof);
    const std::size_t trusted_laws = summary.trusted.size() + summary.memory_trusted.size();
    std::cout << "Laws trusted:                " << trusted_laws << "\n";
    for (const ReportedAssumption& assumption : summary.trusted) {
        std::cout << "  assumed:                 " << declared_at(assumption.premise) << ", identity "
                  << assumption.premise.identity.text() << "\n";
    }
    // A memory proposition is assumed like any trusted law, and says what it
    // admits, since that is a capability rather than a proposition.
    for (const obligations::TrustedMemoryAssumption& assumption : summary.memory_trusted) {
        std::cout << "  assumed:                 " << declared_at(assumption) << ", identity "
                  << assumption.identity.text() << ", admits " << assumption.statement << "\n";
    }
    std::cout << "Function contracts proven:   " << summary.contracts_proven << "\n";
    std::cout << "  partial correctness only:  " << summary.partial_contracts_proven << "\n";
    print_closure_counts(summary, obligations::ClaimKind::Contract);
    // Contracts another unit proved, established here only by the interface
    // that recorded them. None is counted as proven above (SPEC.md TUBOUND-006).
    std::cout << "Function contracts imported: " << summary.imports.size() << "\n";
    for (const obligations::ImportedDependency& imported : summary.imports) {
        std::cout << "  imported:                  " << imported_from(imported) << ", "
                  << (imported.total ? "total" : "partial correctness only") << "\n";
        print_depends(imported);
    }
    std::cout << "Call preconditions proven:   " << summary.call_preconditions_proven << "\n";
    std::cout << "Defined operations proven:   " << summary.defined_operations_proven << "\n";
    std::cout << "Loop invariants proven:      " << summary.loop_invariants_proven << "\n";
    std::cout << "Loop measures proven:        " << summary.loop_measures_proven << "\n";
    std::cout << "Recursive call measures proven: " << summary.call_measures_proven << "\n";
    std::cout << "Omitted cases proven:        " << summary.omitted_cases_proven << "\n";
    print_closure_counts(summary, obligations::ClaimKind::OmittedCase);
    std::cout << "Impossible paths proven:     " << summary.impossible_paths_proven << "\n";
    print_closure_counts(summary, obligations::ClaimKind::ImpossiblePath);
    std::cout << "Unresolved obligations:      " << summary.unresolved << "\n\n";

    // Each claim that is proven only relative to trusted laws, with every one
    // of them (TRUST.md TCB-REPORT-002, 36.2), and each trusted law nothing
    // rests on, which an audit can remove without changing any result.
    const auto relative = std::ranges::count_if(summary.claims, obligations::rests_on_trusted_laws);
    std::cout << "Trust-dependent claims:      " << relative << "\n";
    for (const obligations::ClaimClosure& claim : summary.claims) {
        if (!obligations::rests_on_trusted_laws(claim)) {
            continue;
        }
        std::cout << "  " << claim_name(claim) << ", identity " << claim.identity.text() << "\n";
        for (const obligations::TrustedPremise& premise : claim.premises) {
            std::cout << "    rests on " << declared_at(premise) << ", "
                      << (premise.direct ? "named directly" : reached_through(claim.kind)) << "\n";
        }
        for (const auto& use : claim.memory_uses)
            std::cout << "    rests on " << use.request << " (" << use.location.file << ":" << use.location.line
                      << "), identity " << use.identity.to_short_hex(16) << ", "
                      << (use.direct ? "named directly" : reached_through(claim.kind)) << "\n";
        // Another unit's trusted laws, which its proof of a contract this claim
        // was proven through rests on (SPEC.md TUBOUND-006, TRUST.md TCB-PROV-004).
        for (const obligations::ImportedDependency& imported : claim.imported) {
            for (const artifact::Premise& premise : imported.premises) {
                std::cout << "    rests on " << artifact::displayed(premise.name) << " ("
                          << artifact::displayed(premise.file) << ":" << premise.line << "), identity "
                          << premise.identity.to_short_hex(16) << ", through the imported " << imported_from(imported)
                          << "\n";
            }
        }
    }
    // Each contract proven with an unsafe block's effects left unknown holds
    // only if that block is sound, which nothing checked, so it stays listed
    // however much else about the function is proven (TRUST.md TCB-REPORT-005).
    const auto reliant = std::ranges::count_if(summary.claims, obligations::rests_on_unsafe_code);
    std::cout << "Unsafe-dependent claims:     " << reliant << "\n";
    for (const obligations::ClaimClosure& claim : summary.claims) {
        if (!obligations::rests_on_unsafe_code(claim)) {
            continue;
        }
        std::cout << "  " << claim_name(claim) << ", identity " << claim.identity.text() << "\n";
        for (const obligations::UnsafeDependency& dependency : claim.unsafe) {
            std::cout << "    rests on unsafe block (" << written_at(dependency.location) << "), "
                      << (dependency.direct ? "in its own body" : "through a verified call it makes") << "\n";
        }
        for (const obligations::ImportedDependency& imported : claim.imported) {
            for (const artifact::UnsafeBlock& block : imported.unsafe) {
                std::cout << "    rests on unsafe block (" << artifact::displayed(block.file) << ":" << block.line
                          << ":" << block.column << "), through the imported " << imported_from(imported) << "\n";
            }
        }
    }
    // Every proven claim is enumerable, not only counted: the ones above rest
    // on trusted laws or unsafe code, and these rest on nothing at all (TRUST.md
    // 36.1, 36.2). One proven through a contract of another unit is never among
    // them; it is listed under Interface-dependent claims (SPEC.md TUBOUND-014).
    std::cout << "Assumption-free claims:      " << std::ranges::count_if(summary.claims, assumption_free) << "\n";
    for (const obligations::ClaimClosure& claim : summary.claims) {
        if (assumption_free(claim)) {
            std::cout << "  " << claim_name(claim) << ", identity " << claim.identity.text() << "\n";
        }
    }
    const auto unused = std::ranges::count_if(summary.trusted, [](const ReportedAssumption& law) { return !law.used; });
    std::cout << "Unused trusted laws:         "
              << unused + std::ranges::count_if(summary.memory_trusted, [](const auto& law) { return !law.used; })
              << "\n";
    for (const ReportedAssumption& assumption : summary.trusted) {
        if (!assumption.used) {
            std::cout << "  unused:                  " << declared_at(assumption.premise) << "\n";
        }
    }
    for (const obligations::TrustedMemoryAssumption& assumption : summary.memory_trusted) {
        if (!assumption.used)
            std::cout << "  unused:                  " << declared_at(assumption)
                      << ", no memory request names this Law\n";
    }
    // Each claim proven with a standard container's operations taken from its
    // model holds only if the library the program runs with behaves as the
    // model states, which nothing checked (SPEC.md STDMODEL-018, TRUST.md
    // 28.1). It is PROVEN relative to that, never assumption-free. A model
    // another unit's proof used arrives with the contract recorded for it,
    // however many units away (TCB-LIB-010, SPEC.md TUBOUND-006).
    const auto library_reliant = std::ranges::count_if(summary.claims, obligations::rests_on_library_models);
    std::cout << "Library-model-dependent claims: " << library_reliant << "\n";
    for (const obligations::ClaimClosure& claim : summary.claims) {
        if (!obligations::rests_on_library_models(claim)) {
            continue;
        }
        std::cout << "  " << claim_name(claim) << ", identity " << claim.identity.text() << "\n";
        for (const obligations::LibraryDependency& dependency : claim.library) {
            std::cout << "    rests on the " << source::describe_model(dependency.model) << " model, "
                      << (dependency.direct ? "in its own contract or body" : "through a verified call it makes")
                      << "\n";
        }
        // The models another unit's proof used: a model is a model wherever the
        // proof that rests on it was made (SPEC.md TUBOUND-006).
        for (const obligations::ImportedDependency& imported : claim.imported) {
            for (const artifact::Model& model : imported.models) {
                if (model == obligations::floating_environment_model()) {
                    continue;
                }
                std::cout << "    rests on the " << artifact::displayed(model.name) << ", identity "
                          << model.identity.to_short_hex(16) << ", through the imported " << imported_from(imported)
                          << "\n";
            }
        }
    }
    std::cout << "\n";
    // Each claim on floating values holds only where every floating operation
    // it evaluates runs in the default floating-point environment, which no
    // unit can establish: it is assumed beside the claim, never proven (SPEC.md
    // FLOAT-004). One another unit's proof assumed arrives with its contract.
    const auto floating_reliant = std::ranges::count_if(summary.claims, obligations::rests_on_floating_environment);
    std::cout << "Floating-point-environment-dependent claims: " << floating_reliant << "\n";
    for (const obligations::ClaimClosure& claim : summary.claims) {
        if (!obligations::rests_on_floating_environment(claim)) {
            continue;
        }
        std::cout << "  " << claim_name(claim) << ", identity " << claim.identity.text() << "\n";
        std::cout << "    assumes the default floating-point environment (rounding to nearest, ties to even; "
                     "subnormals neither flushed nor read as zero; no exception trapped), "
                  << (!claim.floating_environment.has_value() ? "through an imported contract"
                      : *claim.floating_environment           ? "in its own contract or body"
                                                              : "through a verified call it makes")
                  << "\n";
    }
    std::cout << "\n";
    // Each contract whose body has no path that returns normally: `ensures`
    // is owed on normal return only, so it is owed on no path and holds
    // vacuously (SPEC.md CLASS-002, 33). It is PROVEN, and says nothing of
    // what the function returns, which a count of contracts proven would not
    // show. A body with a path that returns is not listed, whether or not
    // that path can be reached: that it cannot is not proven.
    const auto vacuous = std::ranges::count_if(summary.claims, &obligations::ClaimClosure::vacuous);
    std::cout << "Contracts holding vacuously: " << vacuous << "\n";
    for (const obligations::ClaimClosure& claim : summary.claims) {
        if (claim.vacuous) {
            std::cout << "  " << claim_name(claim) << ", identity " << claim.identity.text() << "\n";
            std::cout << "    ensures holds vacuously: no path of its body returns normally\n";
        }
    }
    // Each contract that holds only if its function returns, named, since a
    // count alone would not say which (SPEC.md CORRECT-006).
    const auto partial = std::ranges::count_if(summary.claims, [](const obligations::ClaimClosure& claim) {
        return claim.kind == obligations::ClaimKind::Contract && !claim.total;
    });
    std::cout << "Partial-correctness contracts: " << partial << "\n";
    for (const obligations::ClaimClosure& claim : summary.claims) {
        if (claim.kind == obligations::ClaimKind::Contract && !claim.total) {
            std::cout << "  " << claim_name(claim) << ", identity " << claim.identity.text() << "\n";
        }
    }
    // Each claim proven through a contract another unit proved holds only if
    // the interface that recorded that proof is faithful to it, which nothing
    // in this unit checked (SPEC.md TUBOUND-006, TRUST.md 31, TCB-XTU-005).
    const auto interfaced = std::ranges::count_if(
        summary.claims, [](const obligations::ClaimClosure& claim) { return !claim.imported.empty(); });
    std::cout << "Interface-dependent claims:  " << interfaced << "\n";
    for (const obligations::ClaimClosure& claim : summary.claims) {
        if (claim.imported.empty()) {
            continue;
        }
        std::cout << "  " << claim_name(claim) << ", identity " << claim.identity.text() << "\n";
        for (const obligations::ImportedDependency& imported : claim.imported) {
            std::cout << "    rests on the " << imported_from(imported) << ", "
                      << (imported.direct ? "called in its own body" : "through a verified call it makes") << "\n";
            print_depends(imported);
        }
    }
    // A verification interface's integrity is checked; where it came from is
    // not. Every imported record is believed on the build's word alone, so no
    // claim resting on one is assumption-free, and nothing in this report says
    // an interface is authentic (SPEC.md TUBOUND-012, TUBOUND-014, TRUST.md
    // TCB-XTU-010).
    if (summary.imports.empty() && summary.interfaces_imported == 0) {
        std::cout << "Interface provenance:        no verification interface was imported\n";
    } else if (summary.imports.empty()) {
        // Imported, and nothing rests on them: their provenance is no less
        // unauthenticated for that, and no claim depends on it.
        const bool one = summary.interfaces_imported == 1;
        std::cout << "Interface provenance:        unauthenticated; " << summary.interfaces_imported
                  << (one ? " imported verification interface" : " imported verification interfaces")
                  << ", and no claim rests on a contract " << (one ? "it records" : "they record")
                  << " (TRUST.md TCB-XTU-010)\n";
    } else {
        std::cout << "Interface provenance:        unauthenticated; " << summary.imports.size()
                  << " imported contracts are believed on the build's word (TRUST.md TCB-XTU-010)\n";
    }
    // A record is bound to the object that defines its function, and what a
    // compile relies on holds of a program only once a link cppl drives checks
    // that it links that object (SPEC.md BIND-005).
    if (summary.imports.empty()) {
        std::cout << "Implementation binding:      no imported contract is relied on\n";
    } else if (summary.link.has_value()) {
        std::cout << "Implementation binding:      validated; " << summary.imports.size()
                  << " imported contracts are relied on, each bound to an input this command links, under what its "
                     "link binding report assumes (SPEC.md BIND-004, BIND-007, BIND-008)\n";
    } else {
        std::cout << "Implementation binding:      conditional; " << summary.imports.size()
                  << " imported contracts are relied on pending link validation: each holds of the program only "
                     "where a cppl link checks that it links the object or library the record is bound to (SPEC.md "
                     "BIND-005)\n";
    }
    // Each claim about a body holding a validation expression, or proven
    // through the contract of one, with every such site, its own or a verified
    // callee's. The claim is PROVEN; what it rests on is that the program
    // performs each validation as its lowering states, and what a validation
    // establishes at its site is RUNTIME-CHECKED, never a universal proof
    // (SPEC.md RUNTIMECHECK-012, RUNTIMECHECK-014, TRUST.md TCB-REPORT-004). A
    // validation is not an assumption, so such a claim may also be
    // assumption-free (SPEC.md INTERACT-023). A refinement crossing proven from
    // path facts is proven statically and is no site (RUNTIMECHECK-010).
    const auto checked = std::ranges::count_if(summary.claims, obligations::rests_on_runtime_checks);
    const SiteNames sites(summary.runtime_sites);
    std::cout << "Runtime-check-dependent claims: " << checked << "\n";
    for (const obligations::ClaimClosure& claim : summary.claims) {
        if (!obligations::rests_on_runtime_checks(claim)) {
            continue;
        }
        std::cout << "  " << claim_name(claim) << ", identity " << claim.identity.text() << "\n";
        for (const obligations::RuntimeCheck& check : claim.runtime) {
            std::cout << "    rests on the validation of " << check.refinement << " (" << written_at(check.location)
                      << ")" << sites.suffix(check) << ", "
                      << (check.direct ? "in its own body"
                                       : "in " + check.function + ", through a verified call it makes")
                      << "\n";
        }
        for (const obligations::ImportedDependency& imported : claim.imported) {
            const SiteNames external(imported.runtime);
            for (const artifact::RuntimeCheck& check : imported.runtime) {
                std::cout << "    rests on the validation of " << artifact::displayed(check.refinement) << " ("
                          << artifact::displayed(check.file) << ":" << check.line << ":" << check.column << ")"
                          << external.suffix(check) << ", through the imported " << imported_from(imported) << "\n";
            }
        }
    }
    // Where the program's guarantees stop, whether or not a proven claim
    // reaches it: an unsafe block outside every verified body still runs.
    std::cout << "Unsafe regions:              " << summary.unsafe.size() << "\n";
    for (const UnsafeBoundary& boundary : summary.unsafe) {
        if (!boundary.function.empty()) {
            std::cout << "  unsafe function:         " << boundary.function << " (" << written_at(boundary.location)
                      << ")\n";
        } else if (!boundary.owner.empty()) {
            std::cout << "  unsafe block:            " << written_at(boundary.location) << ", in verified function "
                      << boundary.owner << "\n";
        } else {
            std::cout << "  unsafe block:            " << written_at(boundary.location) << "\n";
        }
    }
    // Every validation expression of a verified body of this unit: what each
    // establishes of the value it tests is RUNTIME-CHECKED, established for
    // that value by executing the test, never proven of every value (SPEC.md
    // RUNTIMECHECK-008, RUNTIMECHECK-014, TRUST.md TCB-REPORT-004).
    std::cout << "Runtime validation sites:    " << summary.runtime_sites.size() << "\n";
    for (const obligations::RuntimeCheck& check : summary.runtime_sites) {
        std::cout << "  RUNTIME-CHECKED:           " << written_at(check.location) << ", validates a value against "
                  << check.refinement << ", where " << check.predicate << ", in verified function " << check.function
                  << sites.suffix(check) << "\n";
    }
    std::cout << "Unverified FFI boundaries:   "
              << (summary.boundary_scans.empty() ? "not analysed" : "possible sites in non-system runtime syntax")
              << "\n";
    for (const auto& scan : summary.boundary_scans) {
        std::cout << "  " << artifact::displayed(scan.unit) << (scan.complete ? "" : " (incomplete scan)") << "\n";
        for (const auto& site : scan.sites) {
            std::cout << "    UNVERIFIED " << clangbridge::describe(site.kind) << " " << artifact::displayed(site.name)
                      << " " << written_at(site.location) << "\n";
        }
    }
    std::cout << "\n";
    if (!summary.proof_graph.empty()) {
        std::cout << "Checked evidence (SHA-256):\n";
        for (std::size_t index = 0; index < summary.proof_graph.size(); ++index) {
            const auto& node = summary.proof_graph[index];
            if (node.evidence)
                std::cout << "    [" << index << "] " << node.evidence->to_hex() << " " << node.origin << " "
                          << artifact::displayed(node.subject) << " " << written_at(node.location) << "\n";
        }
        for (const auto& claim : summary.claims) {
            std::cout << "  " << claim.identity.digest.to_hex() << " " << artifact::displayed(claim.subject);
            for (const auto index : claim.evidence_indices)
                std::cout << " [" << index << "]";
            std::cout << "\n";
        }
    }
    std::cout << "Trusted solvers:             0\n";
    std::cout << "Core proof authority:        " << kProofAuthority << "\n";
    std::cout << "Primitive kernel axioms:     " << kPrimitiveAxioms.size() << "\n";
    for (const auto axiom : kPrimitiveAxioms)
        std::cout << "  " << axiom << "\n";
    for (const auto& layer : trust_layers(summary)) {
        std::cout << "TCB " << layer.name << ":";
        for (const auto component : layer.components)
            std::cout << " " << component;
        std::cout << "\n";
    }
    std::cout << "Trusted external axioms:     " << trusted_laws << "\n";
    // Every claim above is also relative to the translation from C++ to the
    // core, which is trusted and not verified (TRUST.md 7 to 17, 29).
    std::cout << "Trusted translation:         not verified: C++ semantics as Clang resolves them, the bridge, "
                 "elaboration, obligation construction and the erasure check\n\n";
    std::cout << "Kernel version:              " << kernel::kKernelVersion << "\n";
    std::cout << "Formal core version:         " << kernel::kFormalCoreVersion << "\n";
    std::cout << "Compiler version:            " << CPPL_VERSION << "\n";
    std::cout << "Verification semantics:      " << obligations::kVerificationSemanticsVersion << "\n";
    source::Digest verifier;
    verifier.bytes = kVerifierSemanticsDigest;
    std::cout << "Verifier-semantics digest:   " << verifier.to_hex() << "\n";
    std::cout << "Clang:                       " << clangbridge::clang_version() << "\n";
    std::cout << "C++ mode:                    " << (options.standard.empty() ? "compiler default" : options.standard)
              << "\n";
    // Under a memory safety profile, the claim it makes, apart from every
    // count above: a memory-safety claim is never inferred from proven
    // propositions (RFC 0031 MSP-040).
    if (summary.memory_safety.has_value()) {
        std::cout << "\n";
        print_memory_safety(*summary.memory_safety, std::cout);
    }
}

} // namespace cppl::driver::detail
