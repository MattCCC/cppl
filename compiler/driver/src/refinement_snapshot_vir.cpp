#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"
#include "refinement_snapshot.hpp"

#include <string_view>

namespace cppl::driver::detail::refinement_snapshot {

void Writer::write(const vir::IntType& x) {
    record("VInt", x.width, x.is_signed);
}

void Writer::write(const vir::BoolType&) {
    record("VBool");
}

void Writer::write(const vir::PropositionType&) {
    record("VProp");
}

void Writer::write(const vir::VoidType&) {
    record("VVoid");
}

void Writer::write(const vir::FloatType& x) {
    record("VFloat", x.width);
}

void Writer::write(const vir::ValueType& x) {
    record("VValue", x.projections);
}

void Writer::write(const vir::Refinement& x) {
    record("VRefinement", x.name, x.arguments, x.identity, x.bindings);
}

void Writer::write(const vir::Enumerator& x) {
    record("VEnumerator", x.name, x.value);
}

void Writer::write(const vir::Representation& x) {
    record("VRepresentation", x.identity, x.name, x.enumerators, x.kind, x.components, x.rejection);
}

void Writer::write(const vir::Type& x) {
    record("VType", x.node, x.refinements, x.representation);
}

void Writer::write(const vir::PlaceRoot& x) {
    record("VPlaceRoot", x.kind, x.id, x.version);
}

void Writer::write(const vir::PlaceStep& x) {
    record("VPlaceStep", x.kind, x.index, x.symbol);
}

void Writer::write(const vir::Place& x) {
    record("VPlace", x.root, x.path, x.spelling);
}

void Writer::write(const vir::Parameter& x) {
    record("VParameter", x.name, x.type, x.passing);
}

void Writer::write(const vir::ParameterRef& x) {
    record("VParameterRef", x.parameter, x.name);
}

void Writer::write(const vir::IntLiteral& x) {
    record("VIntLiteral", x.value);
}

void Writer::write(const vir::CallEffect& x) {
    record("VCallEffect", x.argument, x.version, x.declared);
}

void Writer::write(const vir::Call& x) {
    record("VCall", x.callee.usr, x.callee_name, x.arguments, x.effects, x.library, x.validation, x.dispatch,
           x.formal_membership, x.dependent_equality);
}

void Writer::write(const vir::Binary& x) {
    record("VBinary", x.op, x.operands, x.every_operand);
}

void Writer::write(const vir::Negation& x) {
    record("VNegation", x.operands);
}

void Writer::write(const vir::Conditional& x) {
    record("VConditional", x.operands);
}

void Writer::write(const vir::PlaceVersion& x) {
    record("VPlaceVersion", x.version, x.place, x.operands, x.declared);
}

void Writer::write(const vir::PlaceRef& x) {
    record("VPlaceRef", x.version, x.place);
}

void Writer::write(const vir::Loop& x) {
    record("VLoop", x.loop, x.heads, x.places, x.invariants, x.measures, x.operands);
}

void Writer::write(const vir::Iterate& x) {
    record("VIterate", x.loop, x.operands);
}

void Writer::write(const vir::Projection& x) {
    record("VProjection", x.index, x.operands);
}

void Writer::write(const vir::Element& x) {
    record("VElement", x.operands);
}

void Writer::write(const vir::FormalEquality& x) {
    record("VFormalEquality", x.operand_type, x.operands);
}

void Writer::write(const vir::Universal& x) {
    record("VUniversal", x.binders, x.body);
}

void Writer::write(const vir::Implication& x) {
    record("VImplication", x.operands);
}

void Writer::write(const vir::Connective& x) {
    record("VConnective", x.kind, x.operands);
}

void Writer::write(const vir::ReturnState& x) {
    record("VReturnState", x.operands);
}

void Writer::write(const vir::UnknownVersion& x) {
    record("VUnknownVersion", x.version, x.place, x.value_type, x.operands, x.confined);
}

void Writer::write(const vir::ElementBound& x) {
    record("VElementBound", x.extent, x.operands);
}

void Writer::write(const vir::PathContradiction& x) {
    record("VPathContradiction", x.proof, x.evidence, x.operands, x.omitted);
}

void Writer::write(const vir::CaseSplit::Arm& x) {
    record("VCaseArm", x.descriptor, x.label, x.location);
}

void Writer::write(const vir::CaseSplit& x) {
    record("VCaseSplit", x.product, x.residual, x.discriminators, x.arms, x.operands);
}

void Writer::write(const vir::UnsafeRegion& x) {
    record("VUnsafeRegion", x.operands);
}

void Writer::write(const vir::Minus& x) {
    record("VMinus", x.operands);
}

void Writer::write(const vir::Conversion& x) {
    record("VConversion", x.operands, x.written, x.stored, x.enumerated);
}

void Writer::write(const vir::Aggregate& x) {
    record("VAggregate", x.operands);
}

void Writer::write(const vir::ExceptionalExit& x) {
    record("VExceptionalExit", x.operands);
}

void Writer::write(const vir::ExceptionalEdge& x) {
    record("VExceptionalEdge", x.operands);
}

void Writer::write(const vir::Existential& x) {
    record("VExistential", x.binders, x.body);
}

void Writer::write(const vir::InitializedRead& x) {
    record("VInitializedRead", x.operands, x.site);
}

void Writer::write(const vir::EntryValue& x) {
    record("VEntryValue", x.operands);
}

void Writer::write(const vir::Floating& x) {
    record("VFloating", x.op, x.bits, x.operands);
}

void Writer::write(const vir::Expr& x) {
    record("VExpr", x.id.value, x.type, x.provenance.range, x.node);
}

void Writer::write(const vir::Capability& x) {
    record("VCapability", x.kind, x.origin, x.place, x.extent, x.nullable, x.location, x.trusted_law);
}

void Writer::write(const vir::Contract& x) {
    record("VContract", x.preconditions, x.capabilities, x.postcondition, x.range, x.measures, x.measure_range);
}

void Writer::write(const vir::Function::Dispatch& x) {
    record("VDispatch", x.abstract, x.overridden, x.receiver, x.receiver_maps);
}

void Writer::write(const vir::Function& x) {
    record("VFunction", x.id.value, x.symbol.usr, x.qualified_name, x.parameters, x.result, x.purity, x.contract,
           x.redeclared_contracts, x.returned_value, x.definition, x.dispatch, x.constructed, x.object_premises,
           x.defined_elsewhere, x.external_linkage, x.linkage_name, x.library_models, x.range);
}

void Writer::write(const vir::Law& x) {
    record("VLaw", x.id.value, x.name, x.parameters, x.proposition, x.premise, x.range, x.proposition_range,
           x.premise_range, x.trusted, x.dependent_parameters);
}

void Writer::write(const vir::MemoryAssumption& x) {
    record("VMemoryAssumption", x.name, x.parameters, x.premise, x.capabilities, x.range, x.dependent_parameters);
}

void Writer::write(const vir::ProofRef& x) {
    record("VProofRef", x.proof.value);
}

void Writer::write(const vir::HypothesisRef& x) {
    record("VHypothesisRef", x.assumption);
}

void Writer::write(const vir::TrustedLawRef& x) {
    record("VTrustedLawRef", x.law.value);
}

void Writer::write(const vir::LawRef& x) {
    record("VLawRef", x.law.value);
}

void Writer::write(const vir::Reference& x) {
    record("VReference", x.node, x.name);
}

void Writer::write(const vir::ReflexivityStep&) {
    record("VReflStep");
}

void Writer::write(const vir::ExactStep& x) {
    record("VExactStep", x.evidence, x.arguments);
}

void Writer::write(const vir::ApplyStep& x) {
    record("VApplyStep", x.evidence, x.arguments);
}

void Writer::write(const vir::AssumeStep& x) {
    record("VAssumeStep", x.name, x.proposition);
}

void Writer::write(const vir::RewriteStep& x) {
    record("VRewriteStep", x.evidence, x.arguments);
}

void Writer::write(const vir::ContradictionStep& x) {
    record("VContradictionStep", x.evidence, x.arguments);
}

void Writer::write(const vir::CaseArm& x) {
    record("VProofCaseArm", x.descriptor, x.label, x.omitted, x.steps, x.location);
}

void Writer::write(const vir::CasesStep& x) {
    record("VCasesStep", x.subject, x.arms);
}

void Writer::write(const vir::ProductStep& x) {
    record("VProductStep", x.subject, x.steps);
}

void Writer::write(const vir::InductionStep& x) {
    record("VInductionStep", x.level, x.subject, x.type, x.automatic, x.zero, x.successor, x.zero_location,
           x.successor_location);
}

void Writer::write(const vir::LetStep& x) {
    record("VLetStep", x.name, x.proposition, x.evidence, x.arguments, x.body);
}

void Writer::write(const vir::ProofStep& x) {
    record("VProofStep", x.node, x.location);
}

void Writer::write(const vir::Proof& x) {
    record("VProof", x.id.value, x.name, x.law, x.parameters, x.proposition, x.steps, x.range, x.dependent_parameters);
}

void Writer::write(const vir::RefinementDeclaration& x) {
    record("VRefinementDecl", x.name, x.base, x.indices, x.predicate, x.range, x.predicate_range, x.identity);
}

void Writer::write(const vir::Module& x) {
    record("VModule", x.functions, x.laws, x.memory_assumptions, x.proofs, x.refinements);
}

} // namespace cppl::driver::detail::refinement_snapshot
