// Full native kernel regression. This is intentionally independent of Coq.
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <variant>

using namespace cppl::kernel;

int main() try {
    Context context;
    CoreLimits limits;
    const auto type = IntType{8, Signedness::Signed};
    const auto literal = Term::literal(type, 1);
    const auto sum = Term::primitive(PrimOp::AddWrap, type, {literal, literal});
    const auto select = Term::primitive(PrimOp::Select, type, {Term::literal(kBoolean, 1), literal, literal});
    limits.max_normalization_steps = 0;
    assert(normalize(context, literal, limits));
    const auto refused = normalize(context, select, limits);
    assert(!refused && refused.error().kind == CoreErrorKind::NormalizationBudgetExhausted);
    assert(!normalize(context, sum, limits));
    limits.max_normalization_steps = 1;
    const auto exact = normalize(context, select, limits);
    assert(exact && *exact == literal);
    const auto nested = Term::primitive(PrimOp::Select, type, {Term::literal(kBoolean, 1), select, literal});
    assert(!normalize(context, nested, limits));
    limits.max_normalization_steps = std::numeric_limits<std::uint64_t>::max();
    const auto normal = normalize(context, sum, limits);
    assert(normal && *normal == Term::literal(type, 2));
    // normalize_impl charges once; the Reader charges its root and both children.
    limits.max_normalization_steps = 3;
    assert(!normalize(context, sum, limits));
    limits.max_normalization_steps = 4;
    assert(normalize(context, sum, limits) == Term::literal(type, 2));
    const auto product =
        Term::primitive(PrimOp::MulWrap, type, {Term::variable(VarIndex{0}), Term::variable(VarIndex{1})});
    assert(!normalize(context, product, limits));
    limits.max_normalization_steps = 5;
    limits.max_monomial_degree = 1;
    assert(!normalize(context, product, limits));
    limits.max_monomial_degree = 2;
    assert(normalize(context, product, limits) == product);

    // The definition substitutes Var 1 with the first argument, after
    // evaluating every argument left to right with the shared counter.
    const Type I{type};
    assert(context.define({DefId{0}, "first", {I, I}, I, Term::variable(VarIndex{1})}));
    const auto seven = Term::literal(type, 7);
    assert(context.define({DefId{1}, "seven", {}, I, seven}));
    const auto call = Term::call(DefId{0}, {Term::call(DefId{1}, {}), Term::literal(type, 9)});
    limits.max_term_depth = 3;
    limits.max_normalization_steps = 1;
    assert(!normalize(context, call, limits));
    limits.max_normalization_steps = 2;
    assert(normalize(context, call, limits) == seven);
    limits.max_term_depth = 1;
    assert(!normalize(context, call, limits));
    limits.max_term_depth = 0;
    limits.max_normalization_steps = 0;
    assert(normalize(context, seven, limits) == seven);
    limits.max_term_depth = std::numeric_limits<std::uint32_t>::max();
    const auto invalid_type = type_of(context, {}, literal, limits);
    const auto invalid_norm = normalize(context, literal, limits);
    assert(!invalid_type && invalid_type.error().kind == CoreErrorKind::DepthLimitExceeded);
    assert(!invalid_norm && invalid_norm.error().kind == CoreErrorKind::DepthLimitExceeded);

    // Quotient by -1 enters the same polynomial reader as subtraction;
    // its extra three charges follow the normalizer's own entry charge.
    CoreLimits primitive_limits;
    primitive_limits.max_normalization_steps = 3;
    const auto variable = Term::variable(VarIndex{0});
    const auto quotient = Term::primitive(PrimOp::Quotient, type, {variable, Term::literal(type, -1)});
    assert(!normalize(context, quotient, primitive_limits));
    primitive_limits.max_normalization_steps = 4;
    assert(normalize(context, quotient, primitive_limits) ==
           Term::primitive(PrimOp::SubWrap, type, {Term::literal(type, 0), variable}));

    // IEEE literal dispatch, including a finite cell calculation and the
    // special division-by-zero case. Neither uses the polynomial reader.
    const auto f32 = FloatFormat::Binary32;
    const auto ftype = Type::floating(f32);
    const auto one = Term::float_literal(f32, 0x3f800000U);
    const auto zero = Term::float_literal(f32, 0);
    primitive_limits.max_normalization_steps = 1;
    assert(normalize(context, Term::float_primitive(FloatOp::FAdd, ftype, {one, one}), primitive_limits) ==
           Term::float_literal(f32, 0x40000000U));
    assert(normalize(context, Term::float_primitive(FloatOp::FDiv, ftype, {one, zero}), primitive_limits) ==
           Term::float_literal(f32, 0x7f800000U));

    // Actual Builder: reuse the same value slot across two facts, preserving
    // the row positions used by the Farkas certificate.
    CoreLimits builder_limits;
    const std::array<Type, 1> locals{I};
    const std::array<Proposition, 2> equal_facts{Proposition::equality(I, variable, Term::literal(type, 0)),
                                                 Proposition::equality(I, variable, Term::literal(type, 1))};
    const auto system = arithmetic_system(context, equal_facts, Proposition::falsity(), builder_limits, locals);
    assert(system && system->variables.size() == 1 && system->constraints.size() == 6);
    const ArithmeticCertificate certificate{FarkasSum{{{2, 1}, {5, 1}}}};
    assert(refutes(*system, certificate, builder_limits));

    // Opposite Boolean comparisons produce a two-row contradiction after the
    // two machine bound rows; the source normalizer may turn >= into Not(<).
    const Type boolean_type{kBoolean};
    const auto less = Term::primitive(PrimOp::Less, type, {variable, literal});
    const auto ge = Term::primitive(PrimOp::GreaterEqual, type, {variable, literal});
    const auto yes = Term::literal(kBoolean, 1);
    const std::array<Proposition, 2> comparison_facts{Proposition::equality(boolean_type, less, yes),
                                                      Proposition::equality(boolean_type, ge, yes)};
    const auto comparisons =
        arithmetic_system(context, comparison_facts, Proposition::falsity(), builder_limits, locals);
    assert(comparisons && comparisons->variables.size() == 1 && comparisons->constraints.size() == 4);
    const ArithmeticCertificate comparison_certificate{FarkasSum{{{2, 1}, {3, 1}}}};
    assert(refutes(*comparisons, comparison_certificate, builder_limits));

    // Recursive Builder paths: conversion into @Z retains the source range.
    // These are actual Builder row positions, also exercised in Coq.
    const Type Ztype{kMathInteger};
    const auto to_z = Term::primitive(PrimOp::Convert, kMathInteger, {variable});
    const std::array<Proposition, 1> conversion_facts{
        Proposition::equality(Ztype, to_z, Term::literal(kMathInteger, -129))};
    const auto converted = arithmetic_system(context, conversion_facts, Proposition::falsity(), builder_limits, locals);
    assert(converted && converted->variables.size() == 2 && converted->constraints.size() == 6);
    const ArithmeticCertificate conversion_certificate{FarkasSum{{{0, 1}, {3, 1}, {4, 1}}}};
    assert(refutes(*converted, conversion_certificate, builder_limits));

    // Narrowing must introduce a third, wrap, variable rather than treating
    // the machine conversion as an integer equality.
    const std::array<Type, 1> wide_locals{Type::integer(16, Signedness::Signed)};
    const auto narrowed_term = Term::primitive(PrimOp::Convert, type, {variable});
    const std::array<Proposition, 1> narrow_facts{Proposition::equality(I, narrowed_term, Term::literal(type, 0))};
    const auto narrowed = arithmetic_system(context, narrow_facts, Proposition::falsity(), builder_limits, wide_locals);
    assert(narrowed && narrowed->variables.size() == 3 && narrowed->constraints.size() == 8);
    assert(narrowed->variables[2].role == VariableRole::Wrap);

    // The pair is registered once before recursive value translation. For
    // dividend 4, quotient by 3 cannot be zero: the identity and the upper
    // remainder bound, together with the two facts, already contradict.
    const auto three = Term::literal(type, 3);
    const auto divided = Term::primitive(PrimOp::Quotient, type, {variable, three});
    const std::array<Proposition, 2> division_facts{Proposition::equality(I, divided, Term::literal(type, 0)),
                                                    Proposition::equality(I, variable, Term::literal(type, 4))};
    const auto division = arithmetic_system(context, division_facts, Proposition::falsity(), builder_limits, locals);
    assert(division && division->variables.size() == 3 && division->constraints.size() == 14);
    assert(division->disjunctions.size() == 2);
    const ArithmeticCertificate division_certificate{FarkasSum{{{6, 1}, {8, 1}, {10, 3}, {13, 1}}}};
    assert(refutes(*division, division_certificate, builder_limits));

    // Registration in the opposite order must sort the identity's sparse
    // coefficients, not lose a member or create a second division pair.
    const auto rest = Term::primitive(PrimOp::Remainder, type, {variable, three});
    const std::array<Proposition, 1> remainder_facts{Proposition::equality(I, rest, literal)};
    const auto remainder = arithmetic_system(context, remainder_facts, Proposition::falsity(), builder_limits, locals);
    assert(remainder && remainder->variables.size() == 3 && remainder->constraints.size() == 12);
    assert(remainder->disjunctions.size() == 2);
    assert(remainder->variables[0].term == rest && remainder->variables[1].term == divided);

    const std::array<Type, 2> two_locals{I, I};
    const auto unknown = Term::primitive(PrimOp::Remainder, type, {variable, Term::variable(VarIndex{1})});
    const std::array<Proposition, 1> unknown_facts{Proposition::equality(I, unknown, literal)};
    const auto unknown_system =
        arithmetic_system(context, unknown_facts, Proposition::falsity(), builder_limits, two_locals);
    assert(unknown_system && unknown_system->variables.size() == 4 && unknown_system->constraints.size() == 10);
    assert(unknown_system->disjunctions.size() == 6);

    // Register the second monomial first, then reuse it after registering
    // the first. The expression's map must iterate slots 0 and 1, not 1 and 0.
    const std::array<Type, 2> z_locals{Ztype, Ztype};
    const auto z_var0 = Term::variable(VarIndex{0});
    const auto z_var1 = Term::variable(VarIndex{1});
    const auto z_sum = Term::primitive(PrimOp::AddWrap, kMathInteger, {z_var0, z_var1});
    const std::array<Proposition, 3> reversed_registration_facts{
        Proposition::equality(Ztype, z_var1, Term::literal(kMathInteger, 0)),
        Proposition::equality(Ztype, z_sum, Term::literal(kMathInteger, 1)),
        Proposition::equality(Ztype, z_var0, Term::literal(kMathInteger, 0))};
    const auto reversed_registration =
        arithmetic_system(context, reversed_registration_facts, Proposition::falsity(), builder_limits, z_locals);
    assert(reversed_registration && reversed_registration->variables.size() == 2 &&
           reversed_registration->constraints.size() == 6);
    assert(reversed_registration->variables[0].term == z_var1 && reversed_registration->variables[1].term == z_var0);
    const LinearConstraint sum_row{{{0, 1}, {1, 1}}, -1};
    assert(reversed_registration->constraints[2] == sum_row);
    const ArithmeticCertificate registration_certificate{FarkasSum{{{0, 1}, {3, 1}, {4, 1}}}};
    assert(refutes(*reversed_registration, registration_certificate, builder_limits));

    // check_under: a hypothesis introduced under an outer binder is shifted
    // exactly once when used under an inner binder. A sibling sees the
    // restored context, including after a nested introduction returns.
    const auto outer_atom = Proposition::equality(I, variable, variable);
    const auto outer_var = Term::variable(VarIndex{1});
    const auto lifted_atom = Proposition::equality(I, outer_var, outer_var);
    const auto lifted_goal = Proposition::for_all(
        I, Proposition::implication(outer_atom,
                                    Proposition::for_all(I, Proposition::conjunction(lifted_atom, outer_atom))));
    const auto lifted_proof = ProofTerm::forall_introduction(
        I, ProofTerm::implication_introduction(
               outer_atom, ProofTerm::forall_introduction(
                               I, ProofTerm::conjunction_introduction(ProofTerm::hypothesis(HypothesisIndex{0}),
                                                                      ProofTerm::reflexivity()))));
    CoreLimits frame_limits;
    assert(check(context, lifted_goal, lifted_proof, frame_limits));
    const auto wrong_lift = ProofTerm::forall_introduction(
        I, ProofTerm::implication_introduction(
               outer_atom, ProofTerm::forall_introduction(
                               I, ProofTerm::conjunction_introduction(ProofTerm::hypothesis(HypothesisIndex{0}),
                                                                      ProofTerm::hypothesis(HypothesisIndex{0})))));
    assert(!check(context, lifted_goal, wrong_lift, frame_limits));

    const auto sibling_goal =
        Proposition::for_all(I, Proposition::conjunction(Proposition::implication(outer_atom, outer_atom), outer_atom));
    const auto sibling_proof = ProofTerm::forall_introduction(
        I, ProofTerm::conjunction_introduction(
               ProofTerm::implication_introduction(outer_atom, ProofTerm::hypothesis(HypothesisIndex{0})),
               ProofTerm::reflexivity()));
    const auto leaked_hypothesis = ProofTerm::forall_introduction(
        I, ProofTerm::conjunction_introduction(
               ProofTerm::implication_introduction(outer_atom, ProofTerm::hypothesis(HypothesisIndex{0})),
               ProofTerm::hypothesis(HypothesisIndex{0})));
    assert(check(context, sibling_goal, sibling_proof, frame_limits));
    const auto leaked = check(context, sibling_goal, leaked_hypothesis, frame_limits);
    assert(!leaked && leaked.error().kind == RejectionKind::MalformedProofTerm);

    // An equality-elimination motive uses a different, temporary binder. Its
    // validation must not shift the outer premise seen by the next sibling.
    const auto other_int = IntType{16, Signedness::Unsigned};
    const Type other_type{other_int};
    const auto other_literal = Term::literal(other_int, 7);
    const auto other_goal = Proposition::equality(other_type, other_literal, other_literal);
    const auto other_motive = Proposition::equality(other_type, variable, variable);
    const auto transport_goal =
        Proposition::for_all(I, Proposition::implication(outer_atom, Proposition::conjunction(other_goal, outer_atom)));
    const auto transport_proof = ProofTerm::forall_introduction(
        I, ProofTerm::implication_introduction(
               outer_atom, ProofTerm::conjunction_introduction(
                               ProofTerm::equality_elimination(other_type, other_literal, other_literal, other_motive,
                                                               ProofTerm::reflexivity(), ProofTerm::reflexivity()),
                               ProofTerm::hypothesis(HypothesisIndex{0}))));
    assert(check(context, transport_goal, transport_proof, frame_limits));
    // Public Acceptance owns the exact goal. Destroy or overwrite the input
    // after check returns and require the retained payload to be unchanged.
    auto mutable_goal = transport_goal;
    auto published = check(context, mutable_goal, transport_proof, frame_limits);
    assert(published && published->proposition() == transport_goal);
    assert(&published->proposition() != &mutable_goal);
    const auto* original_binder = std::get_if<Forall>(&mutable_goal.node);
    const auto* accepted_binder = std::get_if<Forall>(&published->proposition().node);
    if (original_binder == nullptr || accepted_binder == nullptr)
        return EXIT_FAILURE;
    assert(original_binder->body.operator->() != accepted_binder->body.operator->());
    mutable_goal = Proposition::falsity();
    assert(published->proposition() == transport_goal);
    assert(!check(context, mutable_goal, transport_proof, frame_limits));
    const auto published_copy = published;
    assert(published_copy && published_copy->proposition() == transport_goal);
    assert(std::get<Forall>(published_copy->proposition().node).body.operator->() !=
           std::get<Forall>(published->proposition().node).body.operator->());
    // All non-enumerated float opcodes must be rejected by both normalizers.
    for (unsigned tag = 16; tag < 256; ++tag) {
        for (const auto f : {FloatFormat::Binary32, FloatFormat::Binary64}) {
            const auto ann = Type::floating(f);
            const auto op = static_cast<FloatOp>(tag);
            const auto leaf = normalize_float_primitive(op, ann, {});
            assert(!leaf && leaf.error().kind == CoreErrorKind::MalformedPrimitive);
            const auto full = normalize(context, Term::float_primitive(op, ann, {}), frame_limits);
            assert(!full && full.error().kind == CoreErrorKind::MalformedPrimitive);
        }
    }
    // Public entry refuses the nonincrementable depth limit.
    frame_limits.max_term_depth = std::numeric_limits<std::uint32_t>::max();
    assert(!check(context, transport_goal, transport_proof, frame_limits));
} catch (...) {
    static_cast<void>(std::fputs("Unexpected exception in native kernel budget checks\n", stderr));
    return EXIT_FAILURE;
}
