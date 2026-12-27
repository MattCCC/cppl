#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/source/representation.hpp"
#include "refinement_snapshot.hpp"

#include <ios>
#include <optional>
#include <string_view>

namespace cppl::driver::detail::refinement_snapshot {

void Writer::write(const source::SourceLocation& x) {
    record("Location", x.file, x.line, x.column);
}

void Writer::write(const source::ByteSpan& x) {
    record("ByteSpan", x.offset, x.length);
}

void Writer::write(const source::SourceRange& x) {
    record("Range", x.begin, x.span);
}

void Writer::write(const source::Component& x) {
    record("Component", x.name, x.declaration, x.accessible);
}

void Writer::write(const source::LibraryCall& x) {
    record("LibraryCall", x.container, x.operation, x.projection);
}

void Writer::write(const source::BoundIndex& x) {
    if (x.operation == source::IndexOperation::GuardedCall) {
        record("GuardedIndexCall", x.slot, x.width, x.is_signed, x.boolean, x.callee, x.operands);
        return;
    }
    record("BoundIndex", x.slot, x.parameter, x.width, x.is_signed, x.boolean, x.operation, x.literal, x.operands);
}

void Writer::write(const clangbridge::Refinement& x) {
    record("CRefinement", x.name, x.arguments, x.identity, x.bindings);
}

void Writer::write(const clangbridge::Enumerator& x) {
    record("CEnumerator", x.name, x.value);
}

void Writer::write(const clangbridge::Representation& x) {
    record("CRepresentation", x.identity, x.name, x.enumerators, x.kind, x.components, x.rejection);
}

void Writer::write(const clangbridge::Type& x) {
    record("CType", x.kind, x.width, x.is_signed, x.spelling, x.refinements, x.representation, x.projections,
           x.bit_width);
}

void Writer::write(const clangbridge::ParameterRef& x) {
    record("CParameterRef", x.index, x.name);
}

void Writer::write(const clangbridge::IntLiteral& x) {
    record("CIntLiteral", x.value);
}

void Writer::write(const clangbridge::CallEffect& x) {
    record("CCallEffect", x.argument, x.version, x.declared);
}

void Writer::write(const clangbridge::Call& x) {
    record("CCall", x.callee_usr, x.callee_name, x.arguments, x.effects, x.library, x.validation, x.default_argument,
           x.dispatch, x.formal_membership, x.dependent_equality);
}

void Writer::write(const clangbridge::Binary& x) {
    record("CBinary", x.op, x.operands);
}

void Writer::write(const clangbridge::Negation& x) {
    record("CNegation", x.operands);
}

void Writer::write(const clangbridge::Minus& x) {
    record("CMinus", x.operands);
}

void Writer::write(const clangbridge::Conversion& x) {
    record("CConversion", x.operands, x.written, x.stored, x.enumerated);
}

void Writer::write(const clangbridge::Projection& x) {
    record("CProjection", x.index, x.operands);
}

void Writer::write(const clangbridge::Element& x) {
    record("CElement", x.operands);
}

void Writer::write(const clangbridge::Aggregate& x) {
    record("CAggregate", x.operands);
}

void Writer::write(const clangbridge::FormalEquality& x) {
    record("CFormalEquality", x.operand_type, x.operands);
}

void Writer::write(const clangbridge::Universal& x) {
    record("CUniversal", x.binders, x.body);
}

void Writer::write(const clangbridge::Existential& x) {
    record("CExistential", x.binders, x.body);
}

void Writer::write(const clangbridge::Implication& x) {
    record("CImplication", x.operands);
}

void Writer::write(const clangbridge::Connective& x) {
    record("CConnective", x.kind, x.operands);
}

void Writer::write(const clangbridge::Conditional& x) {
    record("CConditional", x.operands);
}

void Writer::write(const clangbridge::PlaceStep& x) {
    record("CPlaceStep", x.kind, x.index, x.symbol);
}

void Writer::write(const clangbridge::PlaceRoot& x) {
    record("CPlaceRoot", x.kind, x.id, x.version);
}

void Writer::write(const clangbridge::Place& x) {
    record("CPlace", x.root, x.path, x.spelling);
}

void Writer::write(const clangbridge::ElementBound& x) {
    record("CElementBound", x.extent, x.operands);
}

void Writer::write(const clangbridge::Capability& x) {
    record("CCapability", x.kind, x.pointer, x.extent, x.nullable, x.location);
}

void Writer::write(const clangbridge::PlaceVersion& x) {
    record("CPlaceVersion", x.version, x.place, x.operands, x.declared);
}

void Writer::write(const clangbridge::PlaceRef& x) {
    record("CPlaceRef", x.version, x.place);
}

void Writer::write(const clangbridge::Loop& x) {
    record("CLoop", x.loop, x.heads, x.places, x.invariants, x.measures, x.operands);
}

void Writer::write(const clangbridge::Iterate& x) {
    record("CIterate", x.loop, x.operands);
}

void Writer::write(const clangbridge::PathContradiction& x) {
    record("CPathContradiction", x.marker, x.operands);
}

void Writer::write(const clangbridge::CaseSplit& x) {
    record("CCaseSplit", x.marker, x.arms, x.operands);
}

void Writer::write(const clangbridge::UnsafeRegion& x) {
    record("CUnsafeRegion", x.marker, x.operands);
}

void Writer::write(const clangbridge::CaseBinder& x) {
    record("CCaseBinder", x.marker, x.arm, x.index);
}

void Writer::write(const clangbridge::ReturnState& x) {
    record("CReturnState", x.operands);
}

void Writer::write(const clangbridge::UnknownVersion& x) {
    record("CUnknownVersion", x.version, x.place, x.value_type, x.operands, x.confined);
}

void Writer::write(const clangbridge::ExceptionalExit& x) {
    record("CExceptionalExit", x.operands);
}

void Writer::write(const clangbridge::ThrowingSite& x) {
    record("CThrowingSite", x.callee_usr, x.callee, x.construct, x.location);
}

void Writer::write(const clangbridge::ExceptionalEdge& x) {
    // EXPR-002, EXCEPT-001. The wire encodes the kind by the site list.
    // Check this even for resolved expressions outside the elaborated body.
    using Kind = clangbridge::ExceptionalEdge::Kind;
    const Kind expected = x.sites.empty() ? Kind::OperandOrder : Kind::Exception;
    if (x.kind != expected || x.operands.size() != 2) {
        out_.setstate(std::ios::failbit);
        return;
    }
    record("CExceptionalEdge", x.sites, x.operands);
}

void Writer::write(const clangbridge::Unsupported& x) {
    record("CUnsupported", x.reason);
}

void Writer::write(const clangbridge::Floating& x) {
    record("CFloating", x.op, x.bits, x.operands);
}

void Writer::write(const clangbridge::InitializedRead& x) {
    record("CInitializedRead", x.operands, x.site);
}

void Writer::write(const clangbridge::EntryValue& x) {
    record("CEntryValue", x.operands);
}

void Writer::write(const clangbridge::Expr& x) {
    record("CExpr", x.type, x.location, x.node);
}

void Writer::write(const clangbridge::Parameter& x) {
    record("CParameter", x.name, x.type, x.passing);
}

void Writer::write(const clangbridge::TemplateArgument& x) {
    record("CTemplateArgument", x.kind, x.integral, x.spelling);
}

void Writer::write(const clangbridge::Diagnostic& x) {
    record("CDiagnostic", x.severity, x.category, x.message, x.location);
}

void Writer::write(const clangbridge::Override& x) {
    record("COverride", x.usr, x.qualified_name, x.location, x.overridden);
}

void Writer::write(const clangbridge::TranslationUnit& x) {
    record("CTranslationUnit", x.functions, x.overrides, x.diagnostics, x.has_errors, x.target, x.abi_runtime_digest);
}

void Writer::write(const clangbridge::CaseSplit::Arm& x) {
    record("CCaseArm", x.label, x.binders);
}

void Writer::write(const clangbridge::Function::Dispatch& x) {
    record("CDispatch", x.abstract, x.overridden, x.receiver, x.receiver_maps);
}

void Writer::write(const clangbridge::Function::ExposedCall& x) {
    record("CExposedCall", x.callee_usr, x.callee, x.local, x.location, x.construct, x.try_line, x.initialized);
}

void Writer::write(const clangbridge::Function::SplitSubject& x) {
    record("CSplitSubject", x.marker, x.type);
}

void Writer::write(const clangbridge::Function::GhostError& x) {
    record("CGhostError", x.message, x.note, x.location);
}

void Writer::write(const clangbridge::Function::GhostCall& x) {
    record("CGhostCall", x.callee_usr, x.callee, x.ghost, x.location);
}

void Writer::write(const clangbridge::Function& x) {
    record("CFunction", x.usr, x.name, x.qualified_name, x.parameters, x.result, x.location, x.has_body,
           x.analysis_offset, x.external_linkage, x.linkage_name, x.vague_linkage, x.primary_usr, x.template_arguments,
           x.returned_value, x.capabilities, x.body_rejection, x.written_effect, x.hidden_state, x.member_rejection,
           x.dispatch, x.constructed, x.object_premises, x.destructed, x.exposed_calls, x.unsafe_throwing,
           x.throwing_sites, x.initialized_members, x.loop_invariants, x.path_contradictions, x.path_splits,
           x.unsafe_regions, x.ghost_errors, x.ghost_calls, x.library_models, x.resource_program.has_value(),
           x.resource_refusal.has_value(), x.abi_snapshot);
}

} // namespace cppl::driver::detail::refinement_snapshot
