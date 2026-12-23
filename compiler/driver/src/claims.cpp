#include "claims.hpp"

#include "coverage.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/portable.hpp"
#include "cppl/driver/buffer_compile.hpp"
#include "cppl/driver/trust_report.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/vir/module.hpp"
#include "pipeline.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

namespace {

// Every obligation of a verified body, in the order verified.
std::vector<std::size_t> owned_by(const obligations::ContractVerification& contract, std::size_t count) {
    std::set<std::size_t> owned;
    for (const obligations::VerificationCondition& condition : contract.conditions) {
        owned.insert(condition.obligation);
    }
    if (!contract.partial && !contract.abstract) {
        owned.insert(contract.obligation);
        for (const obligations::ReturnPath& path : contract.paths) {
            owned.insert(path.obligation);
            for (const obligations::CallVerification& call : path.calls) {
                for (const obligations::CallPrecondition& precondition : call.preconditions) {
                    owned.insert(precondition.obligation);
                }
            }
        }
    }
    owned.erase(owned.lower_bound(count), owned.end());
    return {owned.begin(), owned.end()};
}

std::size_t first_obligation(const ClaimRecord& claim) {
    return claim.obligations.empty() ? std::numeric_limits<std::size_t>::max() : claim.obligations.front();
}

} // namespace

// The inventory already binds the checked document to the generated VIR
// obligations in order. Never join on a display ID, subject or source line.
std::optional<std::vector<ProofNode>> proof_graph(const std::string& unit, const obligations::Program& program,
                                                  const artifact::EvidenceDocument& checked) {
    std::vector<ProofNode> nodes;
    nodes.reserve(checked.obligations.size());
    for (const auto& entry : checked.obligations) {
        auto& node = nodes.emplace_back();
        node.unit = unit;
        node.origin = entry.origin;
        node.subject = entry.subject;
        node.location = {entry.location.file, entry.location.line, entry.location.column};
        if (entry.proof) {
            auto identity = artifact::evidence_identity(program.context, entry);
            if (!identity)
                return std::nullopt;
            node.evidence = identity->digest;
            node.definitions = std::move(identity->definitions);
        }
    }
    if (nodes.size() < program.obligations.size())
        return std::nullopt;
    std::size_t index = 0;
    for (const auto& goal : program.obligations) {
        auto& node = nodes[index++];
        if (goal.law)
            node.law = goal.law->value;
        if (goal.written_in)
            node.proof = goal.written_in->value;
        if (const auto* written = program.proof_for(goal)) {
            node.proof = written->id.value;
            node.written = written->name;
        } else if (const auto* imported = program.recorded_law(goal)) {
            node.imported = imported->source;
        } else if (!goal.schema_origin.empty()) {
            node.imported = goal.schema_origin;
        }
    }
    for (const auto& written : program.proofs) {
        if (!written.law || written.closes_law)
            continue;
        if (index >= nodes.size())
            return std::nullopt;
        auto& node = nodes[index++];
        node.law = written.law->value;
        node.proof = written.id.value;
        node.written = written.name;
    }
    if (index != nodes.size())
        return std::nullopt;
    return nodes;
}

std::vector<ClaimRecord> claims_of(const obligations::Program& program, const vir::Module& module,
                                   const std::vector<obligations::ObligationResult>& results,
                                   const obligations::TrustClosure& closure) {
    std::vector<ClaimRecord> claims;

    for (const obligations::ContractVerification& contract : program.contracts) {
        // Another unit's contract is no claim of this one (SPEC.md TUBOUND-006).
        if (contract.imported.has_value()) {
            continue;
        }
        ClaimRecord claim;
        claim.kind = obligations::ClaimKind::Contract;
        claim.subject = contract.name;
        claim.obligations = owned_by(contract, results.size());
        if (claim.obligations.empty()) {
            continue;
        }
        const auto function = std::ranges::find(module.functions, contract.function, &vir::Function::id);
        claim.location = function != module.functions.end() ? function->range.begin
                                                            : results[claim.obligations.front()].obligation.range.begin;
        claim.partial = !contract.total;
        // An abstract function's contract is what its overrides are checked
        // against, never a claim, so it has no status (SPEC.md CLASS-016).
        if (!contract.abstract) {
            const auto proven =
                std::ranges::find_if(closure.claims, [&contract](const obligations::ClaimClosure& candidate) {
                    return candidate.kind == obligations::ClaimKind::Contract && candidate.symbol == contract.symbol &&
                           candidate.subject == contract.name;
                });
            claim.status =
                proven != closure.claims.end() ? obligations::Status::Proven : obligations::Status::Unresolved;
            if (proven != closure.claims.end()) {
                claim.identity = proven->identity.digest.to_hex();
                claim.partial = !proven->total;
                claim.vacuous = proven->vacuous;
            }
        }
        claims.push_back(std::move(claim));
    }

    // A law or a proof is the claim its own obligation states.
    std::map<std::uint32_t, std::size_t> laws;
    std::map<std::uint32_t, std::size_t> proofs;
    for (std::size_t index = 0; index < results.size(); ++index) {
        const obligations::Obligation& obligation = results[index].obligation;
        const bool law = obligation.origin == obligations::Origin::LawProposition;
        if (!law && obligation.origin != obligations::Origin::ProofProposition) {
            continue;
        }
        if (law && obligation.law.has_value()) {
            laws.emplace(obligation.law->value, claims.size());
        }
        if (!law && obligation.proof.has_value()) {
            proofs.emplace(obligation.proof->value, claims.size());
        }
        ClaimRecord claim;
        claim.kind = law ? obligations::ClaimKind::Law : obligations::ClaimKind::Proof;
        claim.subject = obligation.subject;
        claim.location = obligation.range.begin;
        claim.status = results[index].verdict.status();
        claim.identity = obligation.id.digest.to_hex();
        claim.obligations.push_back(index);
        claims.push_back(std::move(claim));
    }
    // A proof of one instance of a law has no obligation: the kernel checked it
    // where it was built, and the closure lists those it accepted.
    for (const obligations::ClaimClosure& accepted : closure.claims) {
        if (accepted.kind != obligations::ClaimKind::LawInstance) {
            continue;
        }
        const auto written = std::ranges::find_if(program.proofs, [&accepted](const obligations::WrittenProof& proof) {
            return !proof.closes_law && proof.name == accepted.subject && proof.range.begin == accepted.location;
        });
        if (written != program.proofs.end()) {
            proofs.emplace(written->id.value, claims.size());
        }
        ClaimRecord claim;
        claim.kind = accepted.kind;
        claim.subject = accepted.subject;
        claim.location = accepted.location;
        claim.status = obligations::Status::Proven;
        claim.identity = accepted.identity.digest.to_hex();
        claims.push_back(std::move(claim));
    }

    // A case a written proof omits belongs to the claim that proof is for.
    for (std::size_t index = 0; index < results.size(); ++index) {
        const obligations::Obligation& obligation = results[index].obligation;
        if (!obligation.written_in.has_value()) {
            continue;
        }
        auto claim = proofs.find(obligation.written_in->value);
        if (claim == proofs.end()) {
            const auto proof = std::ranges::find(module.proofs, *obligation.written_in, &vir::Proof::id);
            if (proof == module.proofs.end() || !proof->law.has_value()) {
                continue;
            }
            claim = laws.find(proof->law->value);
            if (claim == laws.end()) {
                continue;
            }
        }
        claims[claim->second].obligations.push_back(index);
    }

    std::ranges::stable_sort(claims, {}, first_obligation);
    return claims;
}

void record_claims(const PipelineRequest& request, const obligations::Program& program, const vir::Module& module,
                   const std::vector<obligations::ObligationResult>& results, PipelineOutcome& outcome) {
    outcome.claims = claims_of(program, module, results, outcome.counters.closure);
    if (request.record_coverage) {
        outcome.coverage = coverage_of(program, module, results, outcome.counters.closure);
    }
}

} // namespace cppl::driver::detail
