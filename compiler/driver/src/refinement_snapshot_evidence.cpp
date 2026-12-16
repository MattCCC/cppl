#include "cppl/artifact/interface.hpp"
#include "cppl/erasure/erase.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "refinement_snapshot.hpp"

#include <string_view>

namespace cppl::driver::detail::refinement_snapshot {

void Writer::write(const kernel::IntType& x) {
    record("KIntType", x.width, x.signedness);
}

void Writer::write(const kernel::ValueType& x) {
    record("KValueType", x.identity, x.projections);
}

void Writer::write(const kernel::IndexedType& x) {
    record("KIndexedType", x.element, x.extent);
}

void Writer::write(const kernel::FloatType& x) {
    record("KFloatType", x.format);
}

void Writer::write(const kernel::Type& x) {
    record("KType", x.node);
}

void Writer::write(const kernel::Var& x) {
    record("KVar", x.index.value);
}

void Writer::write(const kernel::Literal& x) {
    record("KLiteral", x.type, x.value);
}

void Writer::write(const kernel::Call& x) {
    record("KCall", x.callee.value, x.arguments);
}

void Writer::write(const kernel::Prim& x) {
    record("KPrim", x.op, x.type, x.arguments);
}

void Writer::write(const kernel::Projection& x) {
    record("KProjection", x.domain, x.index, x.arguments);
}

void Writer::write(const kernel::Element& x) {
    record("KElement", x.domain, x.arguments);
}

void Writer::write(const kernel::FloatLiteral& x) {
    record("KFloatLiteral", x.format, x.bits);
}

void Writer::write(const kernel::FloatPrim& x) {
    record("KFloatPrim", x.op, x.type, x.arguments);
}

void Writer::write(const kernel::Term& x) {
    record("KTerm", x.node);
}

void Writer::write(const kernel::Eq& x) {
    record("KEq", x.type, x.lhs, x.rhs);
}

void Writer::write(const kernel::Forall& x) {
    record("KForall", x.binder, (*x.body));
}

void Writer::write(const kernel::Implies& x) {
    record("KImplies", (*x.premise), (*x.conclusion));
}

void Writer::write(const kernel::And& x) {
    record("KAnd", (*x.left), (*x.right));
}

void Writer::write(const kernel::Or& x) {
    record("KOr", (*x.left), (*x.right));
}

void Writer::write(const kernel::Falsity&) {
    record("KFalsity");
}

void Writer::write(const kernel::Exists& x) {
    record("KExists", x.binder, (*x.body));
}

void Writer::write(const kernel::Proposition& x) {
    record("KProp", x.node);
}

void Writer::write(const kernel::FarkasSum& x) {
    record("KFarkas", x.multipliers);
}

void Writer::write(const kernel::IntegerSplit& x) {
    record("KSplit", x.terms, x.constant, (*x.at_most_zero), (*x.at_least_one));
}

void Writer::write(const kernel::DisjunctionCases& x) {
    record("KDisjunctionCases", x.disjunction, (*x.first), (*x.second));
}

void Writer::write(const kernel::ArithmeticCertificate& x) {
    record("KCertificate", x.node);
}

void Writer::write(const kernel::Reflexivity&) {
    record("KRefl");
}

void Writer::write(const kernel::ForallIntroduction& x) {
    record("KAllI", x.binder, (*x.body));
}

void Writer::write(const kernel::ForallElimination& x) {
    record("KAllE", (*x.quantified), (*x.evidence), x.argument);
}

void Writer::write(const kernel::Hypothesis& x) {
    record("KHyp", x.index.value);
}

void Writer::write(const kernel::ImplicationIntroduction& x) {
    record("KImpI", (*x.premise), (*x.body));
}

void Writer::write(const kernel::ImplicationElimination& x) {
    record("KImpE", (*x.implication), (*x.evidence), (*x.premise));
}

void Writer::write(const kernel::EqualityElimination& x) {
    record("KEqE", x.type, x.lhs, x.rhs, (*x.motive), (*x.equality), (*x.evidence));
}

void Writer::write(const kernel::ConditionalElimination& x) {
    record("KCondE", x.type, x.condition, x.when_true, x.when_false, (*x.motive), (*x.true_case), (*x.false_case));
}

void Writer::write(const kernel::ArithmeticFact& x) {
    record("KArithmeticFact", x.proposition, (*x.evidence));
}

void Writer::write(const kernel::LinearArithmetic& x) {
    record("KLinear", x.facts, x.certificate);
}

void Writer::write(const kernel::ConjunctionIntroduction& x) {
    record("KAndI", (*x.left), (*x.right));
}

void Writer::write(const kernel::ConjunctionElimination& x) {
    record("KAndE", (*x.conjunction), (*x.evidence), x.right);
}

void Writer::write(const kernel::DisjunctionIntroduction& x) {
    record("KOrI", (*x.evidence), x.right);
}

void Writer::write(const kernel::DisjunctionElimination& x) {
    record("KOrE", (*x.disjunction), (*x.evidence), (*x.left_case), (*x.right_case));
}

void Writer::write(const kernel::FalsityElimination& x) {
    record("KFalseE", (*x.evidence));
}

void Writer::write(const kernel::UnsignedInduction& x) {
    record("KInd", x.binder, (*x.base), (*x.step));
}

void Writer::write(const kernel::ExistentialIntroduction& x) {
    record("KExI", x.binder, x.witness, (*x.body), (*x.evidence));
}

void Writer::write(const kernel::ExistentialElimination& x) {
    record("KExE", (*x.existential), (*x.evidence), (*x.consequence));
}

void Writer::write(const kernel::FloatFact& x) {
    record("KFloatFact", x.row, x.types);
}

void Writer::write(const kernel::IntFact& x) {
    record("KIntFact", x.row, x.types);
}

void Writer::write(const kernel::ProofTerm& x) {
    record("KProof", x.node);
}

void Writer::write(const kernel::Definition& x) {
    record("KDefinition", x.id.value, x.name, x.parameters, x.result, x.body);
}

void Writer::write(const obligations::TrustedPremise& x) {
    record("OPremise", x.law.value, x.name, x.identity.digest, x.location, x.proposition, x.direct);
}

void Writer::write(const obligations::ProofUse& x) {
    record(x.law ? "OLawUse" : "OProofUse", x.name, x.location);
}

void Writer::write(const obligations::Obligation& x) {
    record("OObligation", x.id.digest, x.origin, x.subject, x.law, x.proof, x.trusted, x.goal, x.range, x.evidence,
           x.assumptions, x.uses, x.refusal, x.explanation, x.binder_names);
}

void Writer::write(const obligations::PathClaim& x) {
    record("OPathClaim", x.obligation, x.proof, x.evidence, x.arguments, x.argument_types, x.location);
}

void Writer::write(const obligations::WrittenProof& x) {
    record("OWrittenProof", x.id.value, x.name, x.law, x.goal, x.closes_law, x.assumptions, x.uses, x.term, x.range);
}

void Writer::write(const obligations::RecordedLaw& x) {
    record("ORecordedLaw", x.law.value, x.source, x.assumptions, x.term);
}

void Writer::write(const obligations::RefinementPredicate& x) {
    record("ORefinement", x.name, x.parameters, x.predicate, x.identity, x.statement, x.unvalidatable,
           x.index_requirements, x.verification_carrier);
}

void Writer::write(const obligations::TrustedMemoryAssumption& x) {
    record("OMemoryAssumption", x.name, x.identity.digest, x.location, x.statement);
}

void Writer::write(const obligations::GuardedDefinition& x) {
    record("OGuarded", x.function, x.name, x.definition.value, x.parameters, x.precondition, x.statement,
           x.characterized);
}

void Writer::write(const obligations::Characterization& x) {
    record("OCharacterization", x.function, x.contract);
}

void Writer::write(const obligations::Program::ObservedWrittenCheck& x) {
    record("OObservedWritten", x.definitions, x.proof, x.accepted);
}

void Writer::write(const obligations::Program::ObservedAuxiliaryCheck& x) {
    record("OObservedAuxiliary", x.definitions, x.origin, x.goal, x.proof, x.location, x.accepted);
}

void Writer::write(const obligations::ValidationSite& x) {
    record("OValidation", x.refinement, x.predicate, x.location);
}

void Writer::write(const obligations::CallPrecondition& x) {
    record("OCallPrecondition", x.obligation, x.reasoning_goal);
}

void Writer::write(const obligations::CallVerification& x) {
    record("OCall", x.callee.value, x.callee_name, x.arguments, x.value, x.result, x.postcondition, x.preconditions,
           x.conditions);
}

void Writer::write(const obligations::PathCondition& x) {
    record("OPathCondition", x.actual, x.abstract, x.calls);
}

void Writer::write(const obligations::ReturnPath& x) {
    record("OReturnPath", x.conditions, x.calls, x.returned_value, x.obligation, x.reasoning_goal);
}

void Writer::write(const obligations::VerificationCondition& x) {
    record("OCondition", x.obligation, x.callees);
}

void Writer::write(const obligations::LibrarySummary& x) {
    record("OLibrary", x.symbol, x.name, x.library, x.parameters, x.result, x.preconditions, x.postcondition);
}

void Writer::write(const obligations::Application& x) {
    record("OApplication", x.callee, x.result, x.arguments);
}

void Writer::write(const obligations::Applications& x) {
    record("OApplications", x.applied, x.premises);
}

void Writer::write(const artifact::Premise& x) {
    record("APremise", x.identity, x.name, x.file, x.line);
}

void Writer::write(const artifact::Model& x) {
    record("AModel", x.identity, x.name);
}

void Writer::write(const artifact::UnsafeBlock& x) {
    record("AUnsafe", x.file, x.line, x.column);
}

void Writer::write(const artifact::RuntimeCheck& x) {
    record("ARuntimeCheck", x.file, x.line, x.column, x.refinement, x.predicate);
}

void Writer::write(const artifact::Dependency& x) {
    record("ADependency", x.symbol, x.entry);
}

void Writer::write(const artifact::Entry& x) {
    record("AEntry", x.symbol, x.name, x.statement, x.contract, x.correctness, x.linkage, x.object, x.exported,
           x.premises, x.models, x.unsafe, x.runtime, x.depends);
}

void Writer::write(const obligations::ImportedContract& x) {
    record("OImportedContract", x.origin, x.entry, x.premises, x.models, x.unsafe, x.depends, x.runtime);
}

void Writer::write(const obligations::ContractVerification& x) {
    record("OContract", x.name, x.symbol, x.description, x.imported, x.parameters, x.preconditions, x.postcondition,
           x.owed_at_return, x.precondition_applications, x.postcondition_applications, x.result, x.returned_value,
           x.named_value, x.theorem, x.paths, x.obligation, x.conditions, x.unsafe_regions, x.unmeasured_loops,
           x.partial_callees, x.recursion, x.library_models, x.validations, x.function.value, x.entry_values,
           x.floating, x.partial, x.total, x.abstract, x.returns, x.identity, x.statement, x.interface_statement);
}

void Writer::write(const obligations::Program& x) {
    // Evidence another unit recorded has a program record of its own, so a
    // reader that knows only a unit's own proofs refuses it rather than missing
    // where a law's proof came from.
    const auto program = [&x, this](std::string_view tag, const auto&... recorded) {
        record(tag, x.context.definitions(), x.obligations, x.guarded, x.shaped, x.characterized,
               x.characterized_preconditions, x.uncharacterized, x.memory_assumptions, x.proofs, x.contracts,
               x.refinements, x.library, x.path_claims, x.refused_proofs, x.replay_written_checks,
               x.replay_auxiliary_checks, recorded...);
    };
    if (x.recorded_laws.empty()) {
        program("OProgram");
    } else {
        program("OProgramWithRecordedLaws", x.recorded_laws);
    }
}

void Writer::write(const obligations::Verdict& x) {
    record("OVerdict", x.status(), x.reason(), x.premises());
}

void Writer::write(const obligations::ObligationResult& x) {
    record("OResult", x.obligation, x.verdict, x.strategy, x.counterexample);
}

void Writer::write(const obligations::UnsafeDependency& x) {
    record("OUnsafeDependency", x.location, x.direct);
}

void Writer::write(const obligations::RuntimeCheck& x) {
    record("ORuntimeCheck", x.location, x.refinement, x.predicate, x.function, x.direct);
}

void Writer::write(const obligations::ImportedDependency& x) {
    record("OImportedDependency", x.name, x.symbol, x.origin, x.entry, x.total, x.premises, x.models, x.unsafe,
           x.depends, x.direct, x.runtime);
}

void Writer::write(const obligations::LibraryDependency& x) {
    record("OLibraryDependency", x.model, x.direct);
}

void Writer::write(const obligations::ClaimUse& x) {
    record("OClaimUse", x.kind, x.name, x.location);
}

void Writer::write(const obligations::ClaimClosure& x) {
    record("OClaimClosure", x.kind, x.subject, x.location, x.identity.digest, x.premises, x.unsafe, x.total, x.imported,
           x.symbol, x.library, x.runtime, x.uses, x.vacuous, x.floating_environment);
}

void Writer::write(const obligations::TrustClosure& x) {
    record("OTrustClosure", x.claims, x.assumptions, x.memory_assumptions, x.imports, x.runtime_sites, x.faults);
}

void Writer::write(const erasure::Report& x) {
    record("ErasureReport", x.erased_spans, x.erased_bytes, x.lowered_spans, x.lowered_bytes, x.only_deletions,
           x.spans_erased, x.directives_kept, x.lines_preserved, x.columns_preserved, x.lowerings_canonical);
}

void Writer::write(const frontend::RuntimeLowering& x) {
    record("RuntimeLowering", x.span, x.text);
}

void Writer::write(const ErasurePlan& x) {
    record("ErasurePlan", x.erased, x.directives, x.lowerings);
}

void Writer::write(const AbiPair& x) {
    record("AbiPair", x.symbol, x.analysis_linkage, x.runtime_linkage, x.analysis, x.runtime);
}

} // namespace cppl::driver::detail::refinement_snapshot
