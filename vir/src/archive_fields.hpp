#pragma once

#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"

#include <type_traits>
#include <variant>

namespace cppl::vir::archive_detail {

// Archive schemas 1 and 2. An alternative's position is its tag. Refuse a
// changed variant at compile time, including reordering of existing tags.
static_assert(std::is_same_v<decltype(Type::node),
                             std::variant<IntType, BoolType, PropositionType, ValueType, VoidType, FloatType>>);
static_assert(
    std::is_same_v<
        decltype(Expr::node),
        std::variant<ParameterRef, IntLiteral, Call, Binary, Negation, Conditional, PlaceVersion, PlaceRef, Loop,
                     Iterate, Projection, Element, FormalEquality, Universal, Implication, Connective, ReturnState,
                     UnknownVersion, ElementBound, PathContradiction, CaseSplit, UnsafeRegion, Minus, Conversion,
                     Aggregate, ExceptionalExit, ExceptionalEdge, Existential, InitializedRead, EntryValue, Floating>>);
static_assert(std::is_same_v<decltype(Reference::node), std::variant<ProofRef, HypothesisRef, TrustedLawRef, LawRef>>);
static_assert(std::is_same_v<decltype(ProofStep::node),
                             std::variant<ReflexivityStep, ExactStep, ApplyStep, AssumeStep, RewriteStep,
                                          ContradictionStep, CasesStep, ProductStep, InductionStep, LetStep>>);

// Check the number of fields independently of the member list. Adding a
// member to an aggregate must force a decision on archive compatibility.
struct AnyMember {
    template <class T> operator T() const;
};

template <class T, class Visitor> void visit_fields(T& x, Visitor& visitor) {
    using U = std::remove_const_t<T>;
    const auto fields = [&visitor](auto&... members) {
        static_assert(std::is_aggregate_v<U>);
        static_assert(
            !requires { U{(static_cast<void>(members), AnyMember{})..., AnyMember{}}; },
            "new VIR field requires archive version review");
        (visitor(members), ...);
    };
    if constexpr (std::is_same_v<U, source::SourceLocation>)
        fields(x.file, x.line, x.column);
    else if constexpr (std::is_same_v<U, source::ByteSpan>)
        fields(x.offset, x.length);
    else if constexpr (std::is_same_v<U, source::SourceRange>)
        fields(x.begin, x.span);
    else if constexpr (std::is_same_v<U, source::LibraryCall>)
        fields(x.container, x.operation, x.projection);
    else if constexpr (std::is_same_v<U, source::Component>)
        fields(x.name, x.declaration, x.accessible);
    else if constexpr (std::is_same_v<U, source::BoundIndex>) {
        // Keep the existing tags byte-identical. Only the new operation
        // has a USR. Structured binding enforces exhaustive field review.
        auto& [slot, parameter, width, sign, boolean, op, literal, operands, callee] = x;
        visitor(slot);
        visitor(parameter);
        visitor(width);
        visitor(sign);
        visitor(boolean);
        visitor(op);
        visitor(literal);
        visitor(operands);
        if (op == source::IndexOperation::GuardedCall)
            visitor(callee);
    } else if constexpr (std::is_same_v<U, source::Digest>)
        fields(x.bytes);
    else if constexpr (std::is_same_v<U, FunctionId> || std::is_same_v<U, LawId> || std::is_same_v<U, ProofId> ||
                       std::is_same_v<U, ExprId> || std::is_same_v<U, IntLiteral>)
        fields(x.value);
    else if constexpr (std::is_same_v<U, SymbolId>)
        fields(x.usr);
    else if constexpr (std::is_same_v<U, IntType>)
        fields(x.width, x.is_signed);
    else if constexpr (std::is_same_v<U, FloatType>)
        fields(x.width);
    else if constexpr (std::is_same_v<U, VoidType> || std::is_same_v<U, BoolType> ||
                       std::is_same_v<U, PropositionType> || std::is_same_v<U, ReflexivityStep>)
        fields();
    else if constexpr (std::is_same_v<U, Refinement>)
        fields(x.name, x.arguments, x.identity, x.bindings);
    else if constexpr (std::is_same_v<U, Enumerator>)
        fields(x.name, x.value);
    else if constexpr (std::is_same_v<U, Representation>)
        fields(x.identity, x.name, x.enumerators, x.kind, x.components, x.rejection);
    else if constexpr (std::is_same_v<U, ValueType>)
        fields(x.projections);
    else if constexpr (std::is_same_v<U, Type>)
        fields(x.node, x.refinements, x.representation);
    else if constexpr (std::is_same_v<U, PlaceStep>)
        fields(x.kind, x.index, x.symbol);
    else if constexpr (std::is_same_v<U, PlaceRoot>)
        fields(x.kind, x.id, x.version);
    else if constexpr (std::is_same_v<U, Place>)
        fields(x.root, x.path, x.spelling);
    else if constexpr (std::is_same_v<U, Capability>)
        fields(x.kind, x.origin, x.place, x.extent, x.nullable, x.location, x.trusted_law);
    else if constexpr (std::is_same_v<U, Provenance>)
        fields(x.range);
    else if constexpr (std::is_same_v<U, ParameterRef>)
        fields(x.parameter, x.name);
    else if constexpr (std::is_same_v<U, CallEffect>)
        fields(x.argument, x.version, x.declared);
    else if constexpr (std::is_same_v<U, Call>)
        fields(x.callee, x.callee_name, x.arguments, x.effects, x.library, x.validation, x.dispatch,
               x.formal_membership, x.dependent_equality);
    else if constexpr (std::is_same_v<U, Binary>)
        fields(x.op, x.operands, x.every_operand);
    else if constexpr (std::is_same_v<U, Negation> || std::is_same_v<U, Minus> || std::is_same_v<U, Element> ||
                       std::is_same_v<U, Aggregate> || std::is_same_v<U, Implication> ||
                       std::is_same_v<U, Conditional> || std::is_same_v<U, ReturnState> ||
                       std::is_same_v<U, UnsafeRegion> || std::is_same_v<U, ExceptionalExit> ||
                       std::is_same_v<U, ExceptionalEdge> || std::is_same_v<U, EntryValue>)
        fields(x.operands);
    else if constexpr (std::is_same_v<U, Conversion>)
        fields(x.operands, x.written, x.stored, x.enumerated);
    else if constexpr (std::is_same_v<U, Projection>)
        fields(x.index, x.operands);
    else if constexpr (std::is_same_v<U, FormalEquality>)
        fields(x.operand_type, x.operands);
    else if constexpr (std::is_same_v<U, Universal> || std::is_same_v<U, Existential>)
        fields(x.binders, x.body);
    else if constexpr (std::is_same_v<U, InitializedRead>)
        fields(x.operands, x.site);
    else if constexpr (std::is_same_v<U, Connective>)
        fields(x.kind, x.operands);
    else if constexpr (std::is_same_v<U, PlaceVersion>)
        fields(x.version, x.place, x.operands, x.declared);
    else if constexpr (std::is_same_v<U, PlaceRef>)
        fields(x.version, x.place);
    else if constexpr (std::is_same_v<U, ElementBound>)
        fields(x.extent, x.operands);
    else if constexpr (std::is_same_v<U, Loop>)
        fields(x.loop, x.heads, x.places, x.invariants, x.measures, x.operands);
    else if constexpr (std::is_same_v<U, Iterate>)
        fields(x.loop, x.operands);
    else if constexpr (std::is_same_v<U, UnknownVersion>)
        fields(x.version, x.place, x.value_type, x.operands, x.confined);
    else if constexpr (std::is_same_v<U, PathContradiction>)
        fields(x.proof, x.evidence, x.operands, x.omitted);
    else if constexpr (std::is_same_v<U, CaseSplit::Arm>)
        fields(x.descriptor, x.label, x.location);
    else if constexpr (std::is_same_v<U, CaseSplit>)
        fields(x.product, x.residual, x.discriminators, x.arms, x.operands);
    else if constexpr (std::is_same_v<U, Floating>)
        fields(x.op, x.bits, x.operands);
    else if constexpr (std::is_same_v<U, Expr>)
        fields(x.id, x.type, x.provenance, x.node);
    else if constexpr (std::is_same_v<U, Parameter>)
        fields(x.name, x.type, x.passing);
    else if constexpr (std::is_same_v<U, Contract>)
        fields(x.preconditions, x.capabilities, x.postcondition, x.range, x.measures, x.measure_range);
    else if constexpr (std::is_same_v<U, MemoryUse>)
        fields(x.requested, x.arguments);
    else if constexpr (std::is_same_v<U, Function::Dispatch>)
        fields(x.abstract, x.overridden, x.receiver, x.receiver_maps);
    else if constexpr (std::is_same_v<U, Function>)
        fields(x.id, x.symbol, x.qualified_name, x.parameters, x.result, x.purity, x.contract, x.redeclared_contracts,
               x.returned_value, x.definition, x.dispatch, x.constructed, x.object_premises, x.defined_elsewhere,
               x.external_linkage, x.linkage_name, x.interface_type, x.library_models, x.memory_uses, x.range);
    else if constexpr (std::is_same_v<U, Law>)
        fields(x.id, x.name, x.parameters, x.proposition, x.premise, x.range, x.proposition_range, x.premise_range,
               x.trusted, x.dependent_parameters);
    else if constexpr (std::is_same_v<U, MemoryAssumption>)
        fields(x.name, x.parameters, x.premise, x.capabilities, x.range, x.dependent_parameters);
    else if constexpr (std::is_same_v<U, ProofRef>)
        fields(x.proof);
    else if constexpr (std::is_same_v<U, HypothesisRef>)
        fields(x.assumption);
    else if constexpr (std::is_same_v<U, TrustedLawRef> || std::is_same_v<U, LawRef>)
        fields(x.law);
    else if constexpr (std::is_same_v<U, Reference>)
        fields(x.node, x.name);
    else if constexpr (std::is_same_v<U, ExactStep> || std::is_same_v<U, ApplyStep> || std::is_same_v<U, RewriteStep> ||
                       std::is_same_v<U, ContradictionStep>)
        fields(x.evidence, x.arguments);
    else if constexpr (std::is_same_v<U, AssumeStep>)
        fields(x.name, x.proposition);
    else if constexpr (std::is_same_v<U, CasesStep>)
        fields(x.subject, x.arms);
    else if constexpr (std::is_same_v<U, ProductStep>)
        fields(x.subject, x.steps);
    else if constexpr (std::is_same_v<U, InductionStep>)
        fields(x.level, x.subject, x.type, x.automatic, x.zero, x.successor, x.zero_location, x.successor_location,
               x.predecessor);
    else if constexpr (std::is_same_v<U, LetStep>)
        fields(x.name, x.proposition, x.evidence, x.arguments, x.body);
    else if constexpr (std::is_same_v<U, ProofStep>)
        fields(x.node, x.location);
    else if constexpr (std::is_same_v<U, CaseArm>)
        fields(x.descriptor, x.label, x.omitted, x.steps, x.location);
    else if constexpr (std::is_same_v<U, Proof>)
        fields(x.id, x.name, x.law, x.parameters, x.proposition, x.steps, x.range, x.dependent_parameters);
    else if constexpr (std::is_same_v<U, RefinementDeclaration>)
        fields(x.name, x.base, x.indices, x.predicate, x.range, x.predicate_range, x.identity);
    else if constexpr (std::is_same_v<U, Module>)
        fields(x.functions, x.laws, x.memory_assumptions, x.proofs, x.refinements);
    else
        static_assert(!std::is_same_v<U, U>, "missing archive record");
}

} // namespace cppl::vir::archive_detail
