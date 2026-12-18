// Exercise the real driver publication boundary, not a second implementation.
#include "../../compiler/driver/src/evidence_io.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/testing/test.hpp"
#include "cppl/vir/ids.hpp"

#include <optional>
#include <utility>
#include <vector>

namespace {
namespace k = cppl::kernel;
namespace o = cppl::obligations;
namespace d = cppl::driver::detail;

struct Fixture {
    o::Program program;
    std::vector<o::ObligationResult> results;
    std::vector<std::optional<k::ProofTerm>> accepted;

    void add(o::Obligation obligation, k::ProofTerm proof, std::vector<o::TrustedPremise> premises = {}) {
        auto checked = k::check(program.context, o::relative_to(premises, obligation.goal), proof, {});
        CPPL_CHECK(checked.has_value());
        auto verdict = o::Verdict::proven(program.context, *checked, obligation, std::move(premises));
        CPPL_CHECK(verdict.is_proven());
        program.obligations.push_back(obligation);
        results.push_back({std::move(obligation), std::move(verdict), "test"});
        accepted.emplace_back(std::move(proof));
    }
    o::TrustedPremise declare() {
        o::Obligation law;
        law.subject = "explicit_assumption";
        law.law = cppl::vir::LawId{7};
        law.trusted = true;
        law.range.begin = {"test.cpp", 1, 1};
        law.goal = k::Proposition::falsity();
        program.obligations.push_back(law);
        results.push_back({law, o::Verdict::trusted(law), "trusted"});
        accepted.emplace_back(std::nullopt);
        return {*law.law, law.subject, law.id, law.range.begin, law.goal, true};
    }
    void add_relative(const o::TrustedPremise& premise, bool written) {
        o::Obligation claim;
        claim.subject = "relative_claim";
        claim.origin = o::Origin::ProofProposition;
        claim.goal = k::Proposition::falsity();
        auto term = k::ProofTerm::implication_introduction(premise.proposition,
                                                           k::ProofTerm::hypothesis(k::HypothesisIndex{0}));
        if (written) {
            claim.evidence = term;
            claim.assumptions = {premise};
        }
        add(std::move(claim), std::move(term), {premise});
    }
    void require_both(bool allowed) const {
        CPPL_CHECK(d::record_replay_inventory(program, results).has_value() == allowed);
        CPPL_CHECK(d::record_evidence(program, results, accepted).has_value() == allowed);
    }
};

Fixture outright() {
    Fixture f;
    o::Obligation goal;
    goal.subject = "reflexive";
    const k::IntType integer{32, k::Signedness::Signed};
    goal.goal = k::Proposition::equality(k::Type::integer(32, k::Signedness::Signed), k::Term::literal(integer, 1),
                                         k::Term::literal(integer, 1));
    f.add(std::move(goal), k::ProofTerm::reflexivity());
    return f;
}
} // namespace

CPPL_TEST(transferring_proofs_keeps_the_same_claims_and_trust) {
    auto f = outright();
    const auto premise = f.declare();
    f.add_relative(premise, true);
    const auto copied = d::record_evidence(f.program, f.results, f.accepted);
    const auto transferred = d::record_evidence(f.program, f.results, std::move(f.accepted));
    CPPL_CHECK(copied && transferred);
    if (copied && transferred) {
        CPPL_CHECK(cppl::artifact::write_evidence(*copied) == cppl::artifact::write_evidence(*transferred));
        CPPL_CHECK(d::recheck_recorded_evidence(*transferred).has_value());
    }
}

// SPEC: TRUSTED-004, TRUSTED-005. A valid verdict from before a
// substitution cannot authorize the altered inventory or evidence.
CPPL_TEST(a_trusted_declaration_cannot_hide_a_proof_dependency) {
    Fixture unit;
    unit.declare();
    unit.require_both(true);
    cppl::diagnostics::Engine original;
    const auto accepted = cppl::automation::verify(unit.program, original);
    CPPL_CHECK(!original.has_errors());
    CPPL_CHECK(accepted.size() == 1);
    CPPL_CHECK(accepted.front().verdict.is_trusted());
    auto& assumption = unit.program.obligations.front();
    assumption.uses.push_back({"undeclared", {}, false});
    unit.results.front().obligation = assumption;
    unit.require_both(false);
    cppl::diagnostics::Engine invalid;
    const auto refused = cppl::automation::verify(unit.program, invalid);
    CPPL_CHECK(invalid.has_errors());
    CPPL_CHECK(refused.size() == 1);
    CPPL_CHECK(refused.front().verdict.status() == o::Status::Unresolved);
    CPPL_CHECK(refused.front().strategy.empty());
}

CPPL_TEST(publication_rechecks_the_exact_serialized_proof) {
    auto f = outright();
    f.require_both(true);
    f.accepted[0] = k::ProofTerm::hypothesis(k::HypothesisIndex{0});
    CPPL_CHECK(!d::record_evidence(f.program, f.results, f.accepted));
    CPPL_CHECK(!d::record_evidence(f.program, f.results, std::move(f.accepted)));
    CPPL_CHECK(d::record_replay_inventory(f.program, f.results).has_value());
}
CPPL_TEST(publication_rejects_substituted_obligation_metadata) {
    auto f = outright();
    f.results[0].obligation.range.begin.line = 99;
    f.require_both(false);
    f.results[0].obligation = f.program.obligations[0];
    f.results[0].obligation.binder_names = {"substituted"};
    f.require_both(false);
}
CPPL_TEST(publication_requires_declared_and_generated_premises) {
    Fixture legitimate;
    legitimate.add_relative(legitimate.declare(), true);
    legitimate.require_both(true);

    Fixture automatic;
    automatic.add_relative(automatic.declare(), false);
    automatic.require_both(false);

    Fixture forged;
    auto premise = forged.declare();
    premise.name = "not_the_declared_name";
    forged.add_relative(premise, true);
    forged.require_both(false);

    Fixture relocated;
    premise = relocated.declare();
    premise.location.line = 2;
    relocated.add_relative(premise, true);
    relocated.require_both(false);

    Fixture duplicate;
    premise = duplicate.declare();
    (void)duplicate.declare();
    duplicate.add_relative(premise, true);
    duplicate.require_both(false);
}
CPPL_TEST(publication_preserves_the_written_proof_authority) {
    auto f = outright();
    const auto proof = k::ProofTerm::reflexivity();
    f.program.obligations[0].evidence = proof;
    f.results[0].obligation.evidence = proof;
    f.require_both(true);
    // This proof also proves the same proposition, but was not the written
    // evidence. Publication cannot substitute it merely because it checks.
    const auto& goal = f.program.obligations[0].goal;
    auto alternative = k::ProofTerm::implication_elimination(
        k::Proposition::implication(goal, goal),
        k::ProofTerm::implication_introduction(goal, k::ProofTerm::hypothesis(k::HypothesisIndex{0})), proof);
    CPPL_CHECK(k::check(f.program.context, goal, alternative, {}).has_value());
    f.accepted[0] = std::move(alternative);
    CPPL_CHECK(!d::record_evidence(f.program, f.results, f.accepted));
}
