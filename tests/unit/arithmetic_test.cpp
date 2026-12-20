// Production conformance tests for cppl::automation arithmetic evidence.
//
// Normative source of truth: the production-ready C++L MAIN SPEC.
// The current public headers are treated as an implementation surface, not as
// authority over the language. Some tests in this file are intentionally
// expected to fail until the implementation catches up with the specification.
//
// Trust invariant under test:
//   automation may propose evidence;
//   only kernel::check may establish a proposition;
//   evidence for one proposition must never establish a different proposition.
//
// The suite deliberately mixes positive completeness tests with adversarial
// soundness tests. A false theorem becoming accepted is always a critical bug.

#include "arithmetic_test_support.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"
#include "selections.hpp"
#include "witnesses.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

using namespace arithmetic_test_detail;

// SPEC: EQ-007, CXXTYPE-006. Both keys occur only below lookups in
// the conclusion. One inequality alone does not identify the keys.
CPPL_TEST(lookup_keys_require_equality_from_both_bounds) {
    const auto z = k::kMathInteger;
    const auto lookup = k::Type::value("cppl:math:lookup", {type(z), type(z)});
    const auto reads = equal(z, k::Term::element(lookup, var(2), var(1)), k::Term::element(lookup, var(2), var(0)));
    const auto lower = holds(k::PrimOp::LessEqual, z, var(0), var(1));
    const auto upper = holds(k::PrimOp::LessEqual, z, var(1), var(0));
    const std::vector<k::Type> binders{lookup, type(z), type(z)};
    CPPL_CHECK(proven(quantify(binders, imply_all({lower, upper}, reads))));
    CPPL_CHECK(not_accepted_from_automation(quantify(binders, imply_all({lower}, reads))));
    CPPL_CHECK(not_accepted_from_automation(quantify(binders, imply_all({upper}, reads))));
}

// SPEC: EQ-007, PROOF-002. A zero factor contradicts a strictly
// positive product, but a nonnegative product alone permits zero.
CPPL_TEST(product_premise_requires_each_factor_to_be_nonzero) {
    const auto z = k::kMathInteger;
    const auto zero = lit(z, 0);
    const auto product = mul(z, var(1), var(0));
    const auto positive = holds(k::PrimOp::Less, z, zero, product);
    const auto weak = holds(k::PrimOp::LessEqual, z, zero, product);
    const k::Context context;
    for (const auto& factor : {var(1), var(0)}) {
        const auto nonzero = holds(k::PrimOp::Equal, z, factor, zero, false);
        const auto goal = closed(z, 2, {positive}, nonzero);
        const auto proof = proposal(context, goal);
        CPPL_CHECK(proof.has_value());
        CPPL_CHECK(accepted(context, goal, proof->proof));
        const auto invalid = closed(z, 2, {weak}, nonzero);
        CPPL_CHECK(!accepted(context, invalid, proof->proof));
        CPPL_CHECK(not_accepted_from_automation(invalid));
        CPPL_CHECK(not_accepted_from_automation(closed(z, 2, {positive}, holds(k::PrimOp::Less, z, zero, factor))));
    }
}

// SPEC: PROOF-002, EQ-007. Each alternative must establish the
// complete conjunction, including its own guard.
CPPL_TEST(guarded_disjunction_checks_both_arms) {
    const auto z = k::kMathInteger;
    const auto bound = holds(k::PrimOp::Less, z, var(1), var(2));
    const auto same = equal(z, var(1), var(0));
    const auto different = holds(k::PrimOp::Equal, z, var(1), var(0), false);
    const auto other = holds(k::PrimOp::Less, z, var(0), var(2));
    const auto claim = [&](const k::Proposition& right) {
        return closed(z, 3, {bound},
                      k::Proposition::disjunction(k::Proposition::conjunction(same, other),
                                                  k::Proposition::conjunction(different, right)));
    };
    CPPL_CHECK(proven(claim(bound)));
    CPPL_CHECK(not_accepted_from_automation(claim(other)));
}

// SPEC: FORALL-001, EQ-007. Specialize at a key in each branch.
// The pointwise equality determines where one was added. Adding
// zero at two keys gives no information about their equality.
CPPL_TEST(quantified_conditional_increments_identify_the_key) {
    const auto z = k::kMathInteger;
    const auto t = type(z);
    const auto present = k::Type::value("cppl:math:lookup", {t, type(k::kBoolean)});
    const auto values = k::Type::value("cppl:math:lookup", {t, t});
    const auto zero = lit(z, 0);
    const auto original =
        select(z, k::Term::element(present, var(2), var(0)), k::Term::element(values, var(1), var(0)), zero);
    const auto claim = [&](const k::Term& amount) {
        const auto incremented = [&](const k::Term& key) {
            const auto test = k::Term::primitive(k::PrimOp::Equal, z, {var(0), key});
            return add(z, original, select(z, test, amount, zero));
        };
        const auto pointwise = k::Proposition::for_all(t, equal(z, incremented(var(4)), incremented(var(3))));
        const auto same_key = equal(z, var(3), var(2));
        return quantify({t, t, present, values}, k::Proposition::implication(pointwise, same_key));
    };
    const k::Context context;
    const auto goal = claim(lit(z, 1));
    const auto evidence = proposal(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(accepted(context, goal, evidence->proof));
    CPPL_CHECK(!accepted(context, claim(zero), evidence->proof));
    CPPL_CHECK(not_accepted_from_automation(claim(zero)));
}

// SPEC: CXXTYPE-006, EQ-007. A conditional key needs both branches,
// including when no conditional is visible above the lookup.
CPPL_TEST(conditional_index_is_split_inside_an_element_observation) {
    const auto z = k::kMathInteger;
    const auto lookup = k::Type::value("cppl:math:lookup", {type(z), type(z)});
    const auto at = [&](k::Term index) {
        return k::Term::element(lookup, var(3), std::move(index));
    };
    const auto selected = at(select(z, var(2), var(1), var(0)));
    CPPL_CHECK(cppl::automation::selection_in(equal(z, selected, at(var(1))), {}).has_value());
    CPPL_CHECK(!cppl::automation::selection_in(equal(z, selected, at(var(1))), {}, false));
    const auto claim = [&](bool reverse) {
        const auto value = select(z, var(2), at(var(reverse ? 0 : 1)), at(var(reverse ? 1 : 0)));
        return quantify({lookup, type(k::kBoolean), type(z), type(z)}, equal(z, selected, value));
    };
    CPPL_CHECK(proven(claim(false)));
    CPPL_CHECK(not_accepted_from_automation(claim(true)));
    const auto under_guard = [&](bool guard) {
        return quantify({lookup, type(k::kBoolean), type(z), type(z)},
                        imply_all({k::predicate(var(2), guard)}, equal(z, selected, at(var(1)))));
    };
    CPPL_CHECK(proven(under_guard(true)));
    CPPL_CHECK(not_accepted_from_automation(under_guard(false)));
}

// SPEC: CXXTYPE-006, EQ-007. A membership test stays available to
// quantified premises before splitting on the choice of key.
CPPL_TEST(conditional_membership_keeps_the_key_for_the_decided_pass) {
    const auto z = k::kMathInteger;
    const auto lookup = k::Type::value("cppl:math:lookup", {type(z), type(k::kBoolean)});
    const auto key = select(z, var(2), var(1), var(0));
    const auto goal = k::predicate(k::Term::element(lookup, var(3), key), true);
    CPPL_CHECK(!cppl::automation::selection_in(goal, {}));
    CPPL_CHECK(cppl::automation::decidable_selections(goal) == std::vector<k::Term>{key});
    const auto claim = [&](bool guard) {
        const auto present = k::predicate(k::Term::element(lookup, var(3), var(1)), true);
        return quantify({lookup, type(k::kBoolean), type(z), type(z)},
                        imply_all({k::predicate(var(2), guard), present}, goal));
    };
    CPPL_CHECK(proven(claim(true)));
    CPPL_CHECK(not_accepted_from_automation(claim(false)));
}

// SPEC: CXXTYPE-006, EQ-007. Cancelling two boolean equalities requires
// exactly the same observation both times.
CPPL_TEST(boolean_lookup_cases_preserve_table_and_key) {
    const auto z = k::kMathInteger;
    const auto lookup = k::Type::value("cppl:math:lookup", {type(z), type(k::kBoolean)});
    const auto a = k::Term::element(lookup, var(3), var(1));
    const auto b = k::Term::element(lookup, var(2), var(1));
    const auto same = [](const k::Term& lhs, const k::Term& rhs) {
        return k::Term::primitive(k::PrimOp::Equal, k::kBoolean, {lhs, rhs});
    };
    const auto claim = [&](const k::Term& again) {
        return quantify({lookup, lookup, type(z), type(z)}, equal(k::kBoolean, same(same(a, b), again), a));
    };
    CPPL_CHECK(proven(claim(b)));
    CPPL_CHECK(not_accepted_from_automation(claim(a)));
    CPPL_CHECK(not_accepted_from_automation(claim(k::Term::element(lookup, var(2), var(0)))));
}

namespace {

const k::IntType kI2{2, k::Signedness::Signed};

const k::IntType kI16{16, k::Signedness::Signed};

const k::IntType kI63{63, k::Signedness::Signed};

k::Term unary(k::PrimOp op, const k::IntType& integer, k::Term a) {
    return k::Term::primitive(op, integer, {std::move(a)});
}

} // namespace

// -----------------------------------------------------------------------------
// Machine-type contract: arithmetic evidence is only meaningful if the core's
// finite integer domains match the language specification exactly.
// -----------------------------------------------------------------------------

CPPL_TEST(unsigned_1_bit_is_supported) {
    CPPL_CHECK(k::is_supported(kU1));
}

CPPL_TEST(signed_1_bit_is_supported) {
    CPPL_CHECK(k::is_supported(kI1));
}

CPPL_TEST(unsigned_2_bit_is_supported) {
    CPPL_CHECK(k::is_supported(kU2));
}

CPPL_TEST(signed_2_bit_is_supported) {
    CPPL_CHECK(k::is_supported(kI2));
}

CPPL_TEST(unsigned_8_bit_is_supported) {
    CPPL_CHECK(k::is_supported(kU8));
}

CPPL_TEST(signed_8_bit_is_supported) {
    CPPL_CHECK(k::is_supported(kI8));
}

CPPL_TEST(unsigned_16_bit_is_supported) {
    CPPL_CHECK(k::is_supported(kU16));
}

CPPL_TEST(signed_16_bit_is_supported) {
    CPPL_CHECK(k::is_supported(kI16));
}

CPPL_TEST(unsigned_32_bit_is_supported) {
    CPPL_CHECK(k::is_supported(kU32));
}

CPPL_TEST(signed_32_bit_is_supported) {
    CPPL_CHECK(k::is_supported(kI32));
}

CPPL_TEST(unsigned_63_bit_is_supported) {
    CPPL_CHECK(k::is_supported(kU63));
}

CPPL_TEST(signed_63_bit_is_supported) {
    CPPL_CHECK(k::is_supported(kI63));
}

CPPL_TEST(unsigned_64_bit_is_supported) {
    CPPL_CHECK(k::is_supported(kU64));
}

CPPL_TEST(signed_64_bit_is_supported) {
    CPPL_CHECK(k::is_supported(kI64));
}

// Width 0 is no machine type. Signed, it is the integers @Z (KERNEL.md 3); no
// other type of width 0 exists.
CPPL_TEST(zero_width_integer_is_only_the_integers) {
    CPPL_CHECK(!k::is_supported(k::IntType{0, k::Signedness::Unsigned}));
    CPPL_CHECK(!k::is_machine(k::IntType{0, k::Signedness::Signed}));
    CPPL_CHECK(k::is_supported(k::IntType{0, k::Signedness::Signed}));
    CPPL_CHECK(k::is_unbounded(k::IntType{0, k::Signedness::Signed}));
}

CPPL_TEST(width_above_64_is_rejected) {
    CPPL_CHECK(!k::is_supported(k::IntType{65, k::Signedness::Unsigned}));
    CPPL_CHECK(!k::is_supported(k::IntType{65, k::Signedness::Signed}));
}

CPPL_TEST(boolean_domain_is_exactly_unsigned_one_bit) {
    CPPL_CHECK_EQ(k::kBoolean, kU1);
    CPPL_CHECK_EQ(k::minimum_value(k::kBoolean), 0);
    CPPL_CHECK_EQ(k::maximum_value(k::kBoolean), 1);
}

CPPL_TEST(unsigned_8_bit_domain_has_exact_bounds) {
    CPPL_CHECK_EQ(k::minimum_value(kU8), 0);
    CPPL_CHECK_EQ(k::maximum_value(kU8), 255);
}

CPPL_TEST(signed_8_bit_domain_has_exact_bounds) {
    CPPL_CHECK_EQ(k::minimum_value(kI8), -128);
    CPPL_CHECK_EQ(k::maximum_value(kI8), 127);
}

CPPL_TEST(unsigned_32_bit_domain_has_exact_bounds) {
    CPPL_CHECK_EQ(k::minimum_value(kU32), 0);
    CPPL_CHECK_EQ(static_cast<k::Wide>(k::maximum_value(kU32)), (pow2(32) - 1));
}

CPPL_TEST(signed_32_bit_domain_has_exact_bounds) {
    CPPL_CHECK_EQ(k::minimum_value(kI32), std::numeric_limits<std::int32_t>::min());
    CPPL_CHECK_EQ(k::maximum_value(kI32), std::numeric_limits<std::int32_t>::max());
}

CPPL_TEST(signed_64_bit_domain_has_exact_bounds) {
    CPPL_CHECK_EQ(k::minimum_value(kI64), std::numeric_limits<std::int64_t>::min());
    CPPL_CHECK_EQ(k::maximum_value(kI64), std::numeric_limits<std::int64_t>::max());
}

CPPL_TEST(unsigned_64_bit_domain_exposes_its_true_maximum) {
    // SPEC conformance test. The current int64_t-returning API cannot represent
    // this value and is expected to fail until the API is widened/fixed.
    const k::Wide expected = pow2(64) - 1;
    CPPL_CHECK(static_cast<k::Wide>(k::maximum_value(kU64)) == expected);
}

CPPL_TEST(unsigned_64_bit_wrap_of_minus_one_is_true_maximum) {
    // Another deliberate API-pressure test: modulo 2^64 maps -1 to 2^64-1.
    const k::Wide expected = pow2(64) - 1;
    CPPL_CHECK(static_cast<k::Wide>(k::wrap_into(kU64, -1)) == expected);
}

CPPL_TEST(representability_is_exact_at_unsigned_8_bit_edges) {
    CPPL_CHECK(k::is_representable(kU8, 0));
    CPPL_CHECK(k::is_representable(kU8, 255));
    CPPL_CHECK(!k::is_representable(kU8, -1));
    CPPL_CHECK(!k::is_representable(kU8, 256));
}

CPPL_TEST(representability_is_exact_at_signed_8_bit_edges) {
    CPPL_CHECK(k::is_representable(kI8, -128));
    CPPL_CHECK(k::is_representable(kI8, 127));
    CPPL_CHECK(!k::is_representable(kI8, -129));
    CPPL_CHECK(!k::is_representable(kI8, 128));
}

CPPL_TEST(wrap_into_unsigned_8_bit_is_modulo_256) {
    CPPL_CHECK_EQ(k::wrap_into(kU8, -1), 255);
    CPPL_CHECK_EQ(k::wrap_into(kU8, 256), 0);
    CPPL_CHECK_EQ(k::wrap_into(kU8, 257), 1);
}

CPPL_TEST(wrap_into_signed_8_bit_is_twos_complement) {
    CPPL_CHECK_EQ(k::wrap_into(kI8, 128), -128);
    CPPL_CHECK_EQ(k::wrap_into(kI8, 255), -1);
    CPPL_CHECK_EQ(k::wrap_into(kI8, 256), 0);
}

// -----------------------------------------------------------------------------
// Primitive typing and normalization.
// -----------------------------------------------------------------------------

CPPL_TEST(addwrap_has_integer_result_type) {
    const k::Context context;
    const auto result = k::type_of(context, {}, add(kU8, lit(kU8, 1), lit(kU8, 2)));
    CPPL_CHECK(result.has_value());
    CPPL_CHECK_EQ(*result, type(kU8));
}

CPPL_TEST(comparison_has_boolean_result_type) {
    const k::Context context;
    const auto result = k::type_of(context, {}, compare(k::PrimOp::Less, kU8, lit(kU8, 1), lit(kU8, 2)));
    CPPL_CHECK(result.has_value());
    CPPL_CHECK_EQ(*result, type(k::kBoolean));
}

CPPL_TEST(addwrap_with_wrong_arity_is_rejected) {
    const k::Context context;
    const auto term = k::Term::primitive(k::PrimOp::AddWrap, kU8, {lit(kU8, 1)});
    const auto result = k::type_of(context, {}, term);
    CPPL_CHECK(!result.has_value());
    CPPL_CHECK_EQ(result.error().kind, k::CoreErrorKind::ArityMismatch);
}

CPPL_TEST(comparison_with_wrong_arity_is_rejected) {
    const k::Context context;
    const auto term = k::Term::primitive(k::PrimOp::Less, kU8, {lit(kU8, 1)});
    const auto result = k::type_of(context, {}, term);
    CPPL_CHECK(!result.has_value());
    CPPL_CHECK_EQ(result.error().kind, k::CoreErrorKind::ArityMismatch);
}

CPPL_TEST(addwrap_with_mixed_operand_types_is_rejected) {
    const k::Context context;
    const auto term = add(kU8, lit(kU8, 1), lit(kU16, 2));
    const auto result = k::type_of(context, {}, term);
    CPPL_CHECK(!result.has_value());
    CPPL_CHECK_EQ(result.error().kind, k::CoreErrorKind::TypeMismatch);
}

CPPL_TEST(out_of_scope_variable_is_rejected) {
    const k::Context context;
    const std::array<k::Type, 1> locals{type(kU32)};
    const auto result = k::type_of(context, locals, var(1));
    CPPL_CHECK(!result.has_value());
    CPPL_CHECK_EQ(result.error().kind, k::CoreErrorKind::VariableOutOfScope);
}

CPPL_TEST(unsigned_literal_outside_domain_is_rejected) {
    const k::Context context;
    const auto result = k::type_of(context, {}, lit(kU8, 256));
    CPPL_CHECK(!result.has_value());
    CPPL_CHECK_EQ(result.error().kind, k::CoreErrorKind::MalformedLiteral);
}

CPPL_TEST(signed_literal_outside_domain_is_rejected) {
    const k::Context context;
    const auto result = k::type_of(context, {}, lit(kI8, 128));
    CPPL_CHECK(!result.has_value());
    CPPL_CHECK_EQ(result.error().kind, k::CoreErrorKind::MalformedLiteral);
}

CPPL_TEST(unsigned_8_add_wraps_at_maximum) {
    const auto value = normalized_literal(add(kU8, lit(kU8, 255), lit(kU8, 1)));
    CPPL_CHECK(value.has_value());
    CPPL_CHECK_EQ(*value, 0);
}

CPPL_TEST(unsigned_8_sub_wraps_below_zero) {
    const auto value = normalized_literal(sub(kU8, lit(kU8, 0), lit(kU8, 1)));
    CPPL_CHECK(value.has_value());
    CPPL_CHECK_EQ(*value, 255);
}

CPPL_TEST(unsigned_8_mul_wraps) {
    const auto value = normalized_literal(mul(kU8, lit(kU8, 128), lit(kU8, 2)));
    CPPL_CHECK(value.has_value());
    CPPL_CHECK_EQ(*value, 0);
}

CPPL_TEST(signed_8_add_wraps_at_maximum) {
    const auto value = normalized_literal(add(kI8, lit(kI8, 127), lit(kI8, 1)));
    CPPL_CHECK(value.has_value());
    CPPL_CHECK_EQ(*value, -128);
}

CPPL_TEST(signed_8_sub_wraps_at_minimum) {
    const auto value = normalized_literal(sub(kI8, lit(kI8, -128), lit(kI8, 1)));
    CPPL_CHECK(value.has_value());
    CPPL_CHECK_EQ(*value, 127);
}

CPPL_TEST(signed_8_mul_wraps) {
    const auto value = normalized_literal(mul(kI8, lit(kI8, 64), lit(kI8, 2)));
    CPPL_CHECK(value.has_value());
    CPPL_CHECK_EQ(*value, -128);
}

CPPL_TEST(unsigned_16_add_wraps_at_maximum) {
    const auto value = normalized_literal(add(kU16, lit(kU16, 65535), lit(kU16, 1)));
    CPPL_CHECK(value.has_value());
    CPPL_CHECK_EQ(*value, 0);
}

CPPL_TEST(signed_16_add_wraps_at_maximum) {
    const auto value = normalized_literal(add(kI16, lit(kI16, 32767), lit(kI16, 1)));
    CPPL_CHECK(value.has_value());
    CPPL_CHECK_EQ(*value, -32768);
}

// SPEC: EQ-004
CPPL_TEST(unsigned_comparison_uses_unsigned_order) {
    const auto value = normalized_literal(compare(k::PrimOp::Less, kU8, lit(kU8, 255), lit(kU8, 1)));
    CPPL_CHECK(value.has_value());
    CPPL_CHECK_EQ(*value, 0);
}

CPPL_TEST(signed_comparison_uses_signed_order) {
    const auto value = normalized_literal(compare(k::PrimOp::Less, kI8, lit(kI8, -1), lit(kI8, 1)));
    CPPL_CHECK(value.has_value());
    CPPL_CHECK_EQ(*value, 1);
}

CPPL_TEST(select_with_true_literal_normalizes_to_true_branch) {
    const auto value = normalized_literal(select(kU8, lit(k::kBoolean, 1), lit(kU8, 7), lit(kU8, 9)));
    CPPL_CHECK(value.has_value());
    CPPL_CHECK_EQ(*value, 7);
}

CPPL_TEST(select_with_false_literal_normalizes_to_false_branch) {
    const auto value = normalized_literal(select(kU8, lit(k::kBoolean, 0), lit(kU8, 7), lit(kU8, 9)));
    CPPL_CHECK(value.has_value());
    CPPL_CHECK_EQ(*value, 9);
}

CPPL_TEST(not_true_normalizes_to_false) {
    const auto value = normalized_literal(unary(k::PrimOp::Not, k::kBoolean, lit(k::kBoolean, 1)));
    CPPL_CHECK(value.has_value());
    CPPL_CHECK_EQ(*value, 0);
}

CPPL_TEST(not_false_normalizes_to_true) {
    const auto value = normalized_literal(unary(k::PrimOp::Not, k::kBoolean, lit(k::kBoolean, 0)));
    CPPL_CHECK(value.has_value());
    CPPL_CHECK_EQ(*value, 1);
}

// SPEC: EXISTS-003, EQ-007. The same read at j supplies a witness
// for i - n. Both the bound and the table identity are essential.
CPPL_TEST(shifted_lookup_witness_keeps_the_table_and_bounds) {
    const auto z = k::kMathInteger;
    const auto t = type(z);
    const auto table = k::Type::value("cppl:math:lookup", {t, t});
    const auto zero = lit(z, 0);
    const auto value = equal(z, k::Term::element(table, var(3), var(1)), zero);
    const auto claim = [&](const k::Term& source, k::PrimOp comparison) {
        const auto key = sub(z, var(0), var(1));
        const auto read = equal(z, k::Term::element(table, source, key), zero);
        const auto bound = holds(comparison, z, var(1), var(0));
        return k::Proposition::exists(t, k::Proposition::conjunction(bound, read));
    };
    const std::vector<k::Type> binders{table, table, t, t};
    const auto goal = claim(var(4), k::PrimOp::LessEqual);
    const auto* exists = std::get_if<k::Exists>(&goal.node);
    CPPL_CHECK(exists != nullptr);
    const auto offset = add(z, var(1), var(0));
    const auto candidates = cppl::automation::witness_candidates(k::Context{}, binders, *exists, {value}, true);
    CPPL_CHECK(std::ranges::contains(candidates, offset));
    const auto premises = [&](const k::Proposition& conclusion) {
        return quantify(binders, imply_all({holds(k::PrimOp::LessEqual, z, zero, var(1)), value}, conclusion));
    };
    const k::Context context;
    const auto proof = proposal(context, premises(goal));
    CPPL_CHECK(proof.has_value());
    CPPL_CHECK(accepted(context, premises(goal), proof->proof));
    for (const auto& invalid : {claim(var(3), k::PrimOp::LessEqual), claim(var(4), k::PrimOp::Less)}) {
        CPPL_CHECK(!accepted(context, premises(invalid), proof->proof));
        CPPL_CHECK(not_accepted_from_automation(premises(invalid)));
    }
}

// SPEC: EXISTS-003, CXXTYPE-006. Literal conversions must not crowd a
// lookup out of the candidate pool or conflate distinct keys.
CPPL_TEST(lookup_witnesses_share_converted_literal_indices) {
    const auto z = k::kMathInteger;
    const auto table = k::Type::value("cppl:math:lookup", {type(z), type(z)});
    const auto converted = k::Term::primitive(k::PrimOp::Convert, z, {lit(kU8, 0)});
    const auto at = [&](k::Term index) {
        return k::Term::element(table, var(0), std::move(index));
    };
    const auto body = equal(z, var(0), k::Term::element(table, var(1), converted));
    const auto claim = k::Proposition::exists(type(z), body);
    const auto candidates = cppl::automation::witness_candidates(k::Context{}, {table}, std::get<k::Exists>(claim.node),
                                                                 {equal(z, at(lit(z, 0)), at(converted))});
    CPPL_CHECK(std::ranges::contains(candidates, at(lit(z, 0))));
    CPPL_CHECK(!std::ranges::contains(candidates, at(converted)));
    CPPL_CHECK(proven(quantify({table}, claim)));
    CPPL_CHECK(not_accepted_from_automation(quantify({table}, equal(z, at(converted), at(lit(z, 1))))));
}

// SPEC: EXISTS-003, EXISTS-004, DEP-007. The outer witness is not a
// subterm of either equation. A later universal must remain independent.
CPPL_TEST(existential_equations_under_binders_keep_their_scope) {
    const auto t = type(kU32);
    const auto linked = equal(kU32, add(kU32, var(1), lit(kU32, 37)), var(0));
    const auto target = equal(kU32, var(0), var(2));
    const auto joint = k::Proposition::exists(t, k::Proposition::conjunction(linked, target));
    CPPL_CHECK(proven(quantify({t}, k::Proposition::exists(t, joint))));
    const auto after = equal(kU32, add(kU32, var(1), lit(kU32, 37)), var(2));
    CPPL_CHECK(proven(quantify({t}, k::Proposition::exists(t, quantify({t}, after)))));
    CPPL_CHECK(not_accepted_from_automation(quantify({t}, k::Proposition::exists(t, quantify({t}, linked)))));
}

// SPEC: EXISTS-003, CXXTYPE-012. The smaller endpoint determines
// which natural difference exists. The other branch needs its own
// witness under the same ambient binders.
CPPL_TEST(natural_difference_alternatives_preserve_witness_scope) {
    const auto z = k::kMathInteger;
    const auto guard = holds(k::PrimOp::LessEqual, z, lit(z, 0), var(0));
    const auto difference = [&](const k::Term& x, const k::Term& y) {
        return k::Proposition::exists(type(z), k::Proposition::conjunction(guard, equal(z, add(z, x, var(0)), y)));
    };
    const auto left = difference(var(2), var(1));
    const auto right = difference(var(1), var(2));
    const auto goal = closed(z, 2, {}, k::Proposition::disjunction(left, right));
    const auto invalid = closed(z, 2, {}, k::Proposition::disjunction(left, left));
    const k::Context context;
    const auto evidence = proposal(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(accepted(context, goal, evidence->proof));
    CPPL_CHECK(!accepted(context, invalid, evidence->proof));
    CPPL_CHECK(not_accepted_from_automation(invalid));
}

// SPEC: EXISTS-004, EQ-009, ARITH-007. Quotient and remainder constrain
// one dividend, including for negative quotients and truncation toward zero.
CPPL_TEST(existential_quotient_and_remainder_are_checked_together) {
    const auto claim = [](const k::IntType& integer, int quotient, int remainder) {
        const auto dividend = add(integer, var(0), lit(integer, 9));
        const auto part = [&](k::PrimOp op, int expected) {
            return equal(integer, binary(op, integer, dividend, lit(integer, 11)), lit(integer, expected));
        };
        return k::Proposition::exists(type(integer), k::Proposition::conjunction(part(k::PrimOp::Remainder, remainder),
                                                                                 part(k::PrimOp::Quotient, quotient)));
    };
    for (const auto& integer : {kI32, k::kMathInteger}) {
        CPPL_CHECK(proven(claim(integer, -17, -4)));
        CPPL_CHECK(not_accepted_from_automation(claim(integer, -17, 4)));
        CPPL_CHECK(not_accepted_from_automation(claim(integer, 17, 11)));
    }
}

// SPEC: INDUCT-001, FORALL-001, EQ-007. The table and its extent stay
// fixed as induction advances the index. The endpoint needs its own
// nonnegativity proof, the base value and the entire last step.
CPPL_TEST(induction_on_observed_index_keeps_every_recurrence_guard) {
    const auto z = k::kMathInteger;
    const auto zero = lit(z, 0);
    const auto one = lit(z, 1);
    const auto table = k::Type::value("cppl:math:lookup", {type(z), type(z)});
    const auto at = [&](std::uint32_t slot, const k::Term& index) {
        return k::Term::element(table, var(slot), index);
    };
    const auto natural = holds(k::PrimOp::LessEqual, z, zero, var(0));
    const auto base = equal(z, at(1, zero), zero);
    const auto step = [&](const k::Term& limit) {
        const auto bound = holds(k::PrimOp::Less, z, var(0), limit);
        const auto next = add(z, var(0), one);
        return closed(z, 1, {natural, bound}, equal(z, at(2, next), add(z, at(2, var(0)), one)));
    };
    const auto claim = [&](std::vector<k::Proposition> premises) {
        return quantify({table, type(z)}, imply_all(std::move(premises), equal(z, at(1, var(0)), var(0))));
    };
    const auto recurrence = step(var(1));
    const auto goal = claim({natural, base, recurrence});
    const k::Context context;
    const auto evidence = proposal(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(accepted(context, goal, evidence->proof));
    for (const auto& invalid :
         {claim({base, recurrence}), claim({natural, recurrence}), claim({natural, base, step(sub(z, var(1), one))})}) {
        CPPL_CHECK(!accepted(context, invalid, evidence->proof));
        CPPL_CHECK(not_accepted_from_automation(context, invalid));
    }
}

// SPEC: INDUCT-005, EQ-007, FORALL-001. Count occurrences of zero
// before and after extending a prefix by one zero. The two tables
// have independent bases and the longer one needs one more step.
CPPL_TEST(induction_on_two_prefixes_proves_only_the_guarded_extension) {
    constexpr auto z = k::kMathInteger;
    const auto zero = lit(z, 0);
    const auto one = lit(z, 1);
    const auto table = k::Type::value("cppl:math:lookup", {type(z), type(z)});
    const auto at = [&](std::uint32_t slot, const k::Term& index) {
        return k::Term::element(table, var(slot), index);
    };
    const auto natural = holds(k::PrimOp::LessEqual, z, zero, var(0));
    const auto recurrence = [&](std::uint32_t slot, const k::Term& end, const k::Term& item) {
        const auto bound = holds(k::PrimOp::Less, z, var(0), end);
        const auto amount = select(z, compare(k::PrimOp::Equal, z, item, zero), one, zero);
        const auto next = add(z, var(0), one);
        return closed(z, 1, {natural, bound}, equal(z, at(slot, next), add(z, at(slot, var(0)), amount)));
    };
    const auto within = compare(k::PrimOp::Less, z, var(0), var(1));
    const auto item = at(4, var(0));
    const auto short_step = recurrence(3, var(1), item);
    const auto last = add(z, var(1), one);
    const auto claim = [&](const k::Term& end, const k::Term& base, const k::Term& extra) {
        const auto long_step = recurrence(2, end, select(z, within, item, extra));
        const auto result = equal(z, at(1, add(z, var(0), one)), add(z, at(2, var(0)), one));
        return quantify({table, table, table, type(z)}, imply_all({natural, equal(z, at(2, zero), zero),
                                                                   equal(z, at(1, zero), base), short_step, long_step},
                                                                  result));
    };
    const k::Context context;
    const auto goal = claim(last, zero, zero);
    const auto proof = proposal(context, goal);
    CPPL_CHECK(proof.has_value());
    CPPL_CHECK(accepted(context, goal, proof->proof));
    for (const auto& changed : {claim(var(1), zero, zero), claim(last, one, zero), claim(last, zero, one)}) {
        CPPL_CHECK(!accepted(context, changed, proof->proof));
        CPPL_CHECK(not_accepted_from_automation(context, changed));
    }
}

// SPEC: EQ-007, EXISTS-002, FORALL-001. A pointwise implication
// restricted to the values of one table supports a comparison of
// two counts. Equality of arguments also suffices for comparison
// after applying the same function to both arguments.
CPPL_TEST(count_comparison_checks_the_observed_witness_and_the_function) {
    constexpr auto z = k::kMathInteger;
    const auto zero = lit(z, 0);
    const auto one = lit(z, 1);
    const auto table = k::Type::value("cppl:math:lookup", {type(z), type(z)});
    const auto set = k::Type::value("cppl:math:lookup", {type(z), type(k::kBoolean)});
    const auto at = [&](std::uint32_t slot, const k::Term& index) {
        return k::Term::element(table, var(slot), index);
    };
    const auto contains = [&](std::uint32_t slot, const k::Term& key) {
        return k::Term::element(set, var(slot), key);
    };
    const auto natural = holds(k::PrimOp::LessEqual, z, zero, var(0));
    const auto step = [&](std::uint32_t slot, const k::Term& guard) {
        const auto amount = select(z, guard, one, zero);
        const auto update = equal(z, at(slot, add(z, var(0), one)), add(z, at(slot, var(0)), amount));
        return closed(z, 1, {natural, holds(k::PrimOp::Less, z, var(0), var(1))}, update);
    };
    const auto item = at(4, var(0));
    const auto conclusion = holds(k::PrimOp::LessEqual, z, at(2, var(0)), at(1, var(0)));
    const auto claim = [&](std::vector<k::Type> inputs, const k::Term& first, const k::Term& second,
                           std::vector<k::Proposition> premises) {
        premises.insert(premises.end(), {natural, equal(z, at(2, zero), zero), equal(z, at(1, zero), zero),
                                         step(3, first), step(2, second)});
        return quantify(std::move(inputs), imply_all(std::move(premises), conclusion));
    };
    const auto relation = [&](const k::Term& limit, bool reverse) {
        const auto seen =
            k::Proposition::conjunction(holds(k::PrimOp::Less, z, var(0), limit), equal(z, at(5, var(0)), var(1)));
        const auto member = k::Proposition::exists(type(z), k::Proposition::conjunction(natural, seen));
        const auto p = k::predicate(contains(6, var(0)), true);
        const auto q = k::predicate(contains(5, var(0)), true);
        const auto rule = closed(z, 1, {member, reverse ? q : p}, reverse ? p : q);
        return claim({set, set, table, table, table, type(z)}, contains(6, item), contains(5, item), {rule});
    };
    const auto image = [&](std::uint32_t other) {
        const auto found = compare(k::PrimOp::Equal, z, item, zero);
        const auto mapped = compare(k::PrimOp::Equal, z, at(6, item), at(other, zero));
        return claim({table, table, table, table, table, type(z)}, found, mapped, {});
    };
    const k::Context context;
    const auto monotone = relation(var(2), false);
    const auto proof = proposal(context, monotone);
    CPPL_CHECK(proof.has_value());
    CPPL_CHECK(accepted(context, monotone, proof->proof));
    CPPL_CHECK(!accepted(context, relation(sub(z, var(2), one), false), proof->proof));
    CPPL_CHECK(!accepted(context, relation(var(2), true), proof->proof));
    const auto mapped = proposal(context, image(6));
    CPPL_CHECK(mapped.has_value());
    CPPL_CHECK(accepted(context, image(6), mapped->proof));
    CPPL_CHECK(!accepted(context, image(5), mapped->proof));
}

// SPEC: PROOF-002, FORALL-001. A rectangular lookup needs the
// quotient bound before specializing the length of the row. The
// remainder then has to be in range for that very row.
CPPL_TEST(conditional_index_bounds_support_the_next_read) {
    constexpr auto z = k::kMathInteger;
    const auto zero = lit(z, 0);
    const auto widths = k::Type::value("cppl:math:lookup", {type(z), type(z)});
    const auto position = var(0);
    const auto rows = var(1);
    const auto width = var(2);
    const auto empty = compare(k::PrimOp::Equal, z, width, zero);
    const auto row = select(z, empty, zero, binary(k::PrimOp::Quotient, z, position, width));
    const auto column = select(z, empty, position, binary(k::PrimOp::Remainder, z, position, width));
    const auto natural = [&](const k::Term& x) {
        return holds(k::PrimOp::LessEqual, z, zero, x);
    };
    const auto range = [&](const k::Term& x, const k::Term& n) {
        return k::Proposition::conjunction(natural(x), holds(k::PrimOp::Less, z, x, n));
    };
    const auto observed = k::Term::element(widths, var(3), row);
    const auto goal = k::Proposition::conjunction(range(row, rows), range(column, observed));
    const auto claim = [&](bool strict, const k::Term& length) {
        const auto bound = holds(strict ? k::PrimOp::Less : k::PrimOp::LessEqual, z, position, mul(z, rows, width));
        const auto lengths =
            closed(z, 1, {range(var(0), var(2))}, equal(z, k::Term::element(widths, var(4), var(0)), length));
        return quantify({widths, type(z), type(z), type(z)},
                        imply_all({natural(position), natural(rows), natural(width), bound, lengths}, goal));
    };
    const k::Context context;
    const auto rectangle = claim(true, var(3));
    const auto proof = proposal(context, rectangle);
    CPPL_CHECK(proof.has_value());
    CPPL_CHECK(accepted(context, rectangle, proof->proof));
    for (const auto& changed : {claim(false, var(3)), claim(true, zero)}) {
        CPPL_CHECK(!accepted(context, changed, proof->proof));
        CPPL_CHECK(not_accepted_from_automation(context, changed));
    }
}

// SPEC: FORALL-001, PROOF-002. For a nonempty half-open interval,
// the lower endpoint and the predecessor of the excluded upper
// endpoint both witness membership. Empty intervals need neither.
CPPL_TEST(conditional_interval_inclusion_checks_both_endpoints) {
    constexpr auto z = k::kMathInteger;
    const auto member = [&](std::uint32_t lo, std::uint32_t hi) {
        const auto after = compare(k::PrimOp::LessEqual, z, var(lo), var(0));
        const auto before = compare(k::PrimOp::Less, z, var(0), var(hi));
        const auto inside = select(k::kBoolean, after, before, lit(k::kBoolean, 0));
        return holds(k::PrimOp::Less, z, lit(z, 0), select(z, inside, lit(z, 1), lit(z, 0)));
    };
    const auto inclusion = closed(z, 1, {member(4, 3)}, member(2, 1));
    const auto claim = [&](k::PrimOp nonempty, k::PrimOp upper) {
        const auto lower = holds(k::PrimOp::LessEqual, z, var(1), var(3));
        const auto bounds = k::Proposition::conjunction(lower, holds(upper, z, var(2), var(0)));
        return closed(z, 4, {holds(nonempty, z, var(3), var(2)), inclusion}, bounds);
    };
    const k::Context context;
    const auto goal = claim(k::PrimOp::Less, k::PrimOp::LessEqual);
    const auto proof = proposal(context, goal);
    CPPL_CHECK(proof.has_value());
    CPPL_CHECK(accepted(context, goal, proof->proof));
    for (const auto& invalid :
         {claim(k::PrimOp::LessEqual, k::PrimOp::LessEqual), claim(k::PrimOp::Less, k::PrimOp::Less)}) {
        CPPL_CHECK(!accepted(context, invalid, proof->proof));
        CPPL_CHECK(not_accepted_from_automation(context, invalid));
    }
}

// SPEC: EQ-007, FORALL-001. Adding a unit at the same key preserves
// inclusion of supports. At other keys the original implication
// must still be applied to a positive count at that very key.
CPPL_TEST(conditional_updates_require_matching_keys_and_positive_counts) {
    constexpr auto z = k::kMathInteger;
    const auto zero = lit(z, 0);
    const auto present = k::Type::value("cppl:math:lookup", {type(z), type(k::kBoolean)});
    const auto values = k::Type::value("cppl:math:lookup", {type(z), type(z)});
    const auto count = [&](std::uint32_t slot, std::uint32_t key) {
        return select(z, k::Term::element(present, var(slot + 1), var(key)),
                      k::Term::element(values, var(slot), var(key)), zero);
    };
    const auto positive = [&](k::Term x) {
        return holds(k::PrimOp::Less, z, zero, std::move(x));
    };
    const auto delta = [&](k::Term key) {
        return select(z, compare(k::PrimOp::Equal, z, var(0), std::move(key)), lit(z, 1), zero);
    };
    const auto inclusion = closed(z, 1, {positive(count(4, 0))}, positive(count(2, 0)));
    const auto nonnegative = closed(z, 1, {k::predicate(k::Term::element(present, var(3), var(0)), true)},
                                    holds(k::PrimOp::LessEqual, z, zero, k::Term::element(values, var(2), var(0))));
    const auto claim = [&](k::Term right, const k::Proposition& constraint) {
        const auto left = positive(add(z, count(3, 0), delta(var(5))));
        const auto result = positive(add(z, count(1, 0), delta(std::move(right))));
        return quantify({type(z), present, values, present, values, type(z)},
                        imply_all({nonnegative, constraint, left}, result));
    };
    const k::Context context;
    const auto goal = claim(var(5), inclusion);
    const auto proof = proposal(context, goal);
    CPPL_CHECK(proof.has_value());
    CPPL_CHECK(accepted(context, goal, proof->proof));
    for (const auto& invalid : {claim(zero, inclusion), claim(var(5), nonnegative)}) {
        CPPL_CHECK(!accepted(context, invalid, proof->proof));
        CPPL_CHECK(not_accepted_from_automation(context, invalid));
    }
}

// SPEC: INDUCT-005, EQ-007. The extent is a field of an unchanged
// value. A second field of the same type is not the same bound.
CPPL_TEST(induction_keeps_the_exact_projected_bound) {
    const auto z = k::kMathInteger;
    const auto t = type(z);
    const auto table = k::Type::value("cppl:math:lookup", {t, t});
    const auto bounds = k::Type::value("Bounds", {t, t});
    const auto zero = lit(z, 0);
    const auto first = k::Term::project(bounds, 0, var(0));
    const auto second = k::Term::project(bounds, 1, var(0));
    const auto extent = k::Term::project(bounds, 0, var(1));
    const auto step = closed(
        z, 1, {holds(k::PrimOp::LessEqual, z, zero, var(0)), holds(k::PrimOp::Less, z, var(0), extent)},
        equal(z, k::Term::element(table, var(2), add(z, var(0), lit(z, 1))), k::Term::element(table, var(2), var(0))));
    const auto claim = [&](const k::Term& index) {
        return quantify({table, bounds}, imply_all({holds(k::PrimOp::LessEqual, z, zero, first),
                                                    holds(k::PrimOp::LessEqual, z, zero, second),
                                                    equal(z, k::Term::element(table, var(1), zero), zero), step},
                                                   equal(z, k::Term::element(table, var(1), index), zero)));
    };
    const k::Context context;
    const auto goal = claim(first);
    const auto other = claim(second);
    const auto evidence = proposal(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(accepted(context, goal, evidence->proof));
    CPPL_CHECK(!accepted(context, other, evidence->proof));
    CPPL_CHECK(not_accepted_from_automation(context, other));
}

// SPEC: INDUCT-001, EQ-007. Equal updates on two tables only give
// equal endpoint values after the two indices have been identified.
CPPL_TEST(induction_transports_only_proved_endpoint_equalities) {
    const auto z = k::kMathInteger;
    const auto zero = lit(z, 0);
    const auto one = lit(z, 1);
    const auto t = type(z);
    const auto table = k::Type::value("cppl:math:lookup", {t, t});
    const auto at = [&](std::uint32_t slot, const k::Term& index) {
        return k::Term::element(table, var(slot), index);
    };
    const auto natural = [&](const k::Term& n) {
        return holds(k::PrimOp::LessEqual, z, zero, n);
    };
    const auto step = [&](std::uint32_t slot, const k::Term& bound) {
        return closed(z, 1, {natural(var(0)), holds(k::PrimOp::Less, z, var(0), bound)},
                      equal(z, at(slot, add(z, var(0), one)), add(z, at(slot, var(0)), one)));
    };
    const auto claim = [&](const k::Proposition& relation) {
        return quantify({table, table, t, t},
                        imply_all({natural(var(1)), natural(var(0)), relation, equal(z, at(3, zero), zero),
                                   equal(z, at(2, zero), zero), step(4, var(2)), step(3, var(1))},
                                  equal(z, at(3, var(1)), at(2, var(0)))));
    };
    const k::Context context;
    const auto goal = claim(equal(z, var(1), var(0)));
    const auto invalid = claim(holds(k::PrimOp::LessEqual, z, var(1), var(0)));
    const auto evidence = proposal(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(accepted(context, goal, evidence->proof));
    CPPL_CHECK(!accepted(context, invalid, evidence->proof));
    CPPL_CHECK(not_accepted_from_automation(context, invalid));
}

// SPEC: EXISTS-004, INDUCT-005. Searching a finite range for a
// counterexample must construct a witness for the original test.
CPPL_TEST(bounded_counterexample_keeps_its_predicate_and_range) {
    using P = k::Proposition;
    const auto z = k::kMathInteger;
    const auto table = k::Type::value("cppl:math:lookup", {type(z), type(z)});
    const auto read = k::Term::element(table, var(2), var(0));
    const auto zero = lit(z, 0);
    const auto natural = holds(k::PrimOp::LessEqual, z, zero, var(0));
    const auto before = holds(k::PrimOp::Less, z, var(0), var(1));
    const auto positive = holds(k::PrimOp::Less, z, zero, read);
    const auto all = closed(z, 1, {natural, before}, positive);
    const auto denied = P::implication(all, equal(k::kBoolean, lit(k::kBoolean, 0), lit(k::kBoolean, 1)));
    const auto claim = [&](const P& range, const P& test) {
        const auto body = P::conjunction(natural, P::conjunction(range, test));
        return quantify({table, type(z)}, imply_all({natural, denied}, P::exists(type(z), body)));
    };
    const auto nonpositive = holds(k::PrimOp::Less, z, zero, read, false);
    const auto shorter = holds(k::PrimOp::Less, z, var(0), sub(z, var(1), lit(z, 1)));
    const auto goal = claim(before, nonpositive);
    const k::Context context;
    const auto evidence = proposal(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(accepted(context, goal, evidence->proof));
    for (const auto& invalid : {claim(shorter, nonpositive), claim(before, positive)}) {
        CPPL_CHECK(!accepted(context, invalid, evidence->proof));
        CPPL_CHECK(not_accepted_from_automation(context, invalid));
    }
}

// SPEC: INDUCT-005, EXISTS-004. Refuting the absence of a first
// strict comparison must yield a bounded witness with the entire
// earlier prefix equal. A different relation or a shorter range
// need not have such a witness.
CPPL_TEST(first_difference_requires_the_same_range_and_order) {
    using P = k::Proposition;
    const auto z = k::kMathInteger;
    const auto table = k::Type::value("cppl:math:lookup", {type(z), type(z)});
    const auto read = [&](std::uint32_t slot) {
        return k::Term::element(table, var(slot), var(0));
    };
    const auto natural = holds(k::PrimOp::LessEqual, z, lit(z, 0), var(0));
    const auto before = holds(k::PrimOp::Less, z, var(0), var(1));
    const auto prefix = closed(z, 1, {natural, before}, equal(z, read(4), read(3)));
    const auto order = holds(k::PrimOp::Less, z, read(3), read(2));
    const auto excludes = closed(z, 1, {natural, before, prefix}, holds(k::PrimOp::Less, z, read(3), read(2), false));
    const auto refutation = P::implication(excludes, equal(k::kBoolean, lit(k::kBoolean, 0), lit(k::kBoolean, 1)));
    const auto claim = [&](const P& premise, const P& range, const P& relation) {
        const auto body = P::conjunction(natural, P::conjunction(range, P::conjunction(prefix, relation)));
        return quantify({table, table, type(z)}, imply_all({natural, premise}, P::exists(type(z), body)));
    };
    const k::Context context;
    const auto goal = claim(refutation, before, order);
    const auto evidence = proposal(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(accepted(context, goal, evidence->proof));
    const auto shorter = holds(k::PrimOp::Less, z, var(0), sub(z, var(1), lit(z, 1)));
    const auto reversed = holds(k::PrimOp::Less, z, read(2), read(3));
    for (const auto& invalid :
         {claim(refutation, shorter, order), claim(refutation, before, reversed), claim(excludes, before, order)}) {
        CPPL_CHECK(!accepted(context, invalid, evidence->proof));
        CPPL_CHECK(not_accepted_from_automation(context, invalid));
    }
}

// SPEC: INDUCT-001, INDUCT-005, EXISTS-004. After choosing the witness
// the universal still requires both the zero and successor cases.
CPPL_TEST(induction_in_a_witness_body_checks_the_whole_instance) {
    const auto z = k::kMathInteger;
    const auto lookup = k::Type::value("cppl:math:lookup", {type(z), type(k::kBoolean)});
    const auto at = [](std::uint32_t channel, k::Term index, const k::Type& table) {
        return k::predicate(k::Term::element(table, var(channel), std::move(index)), true);
    };
    const auto natural = holds(k::PrimOp::LessEqual, z, lit(z, 0), var(0));
    const auto base = at(0, lit(z, 0), lookup);
    const auto step = closed(z, 1, {natural, at(1, var(0), lookup)}, at(1, add(z, var(0), lit(z, 1)), lookup));
    const auto all = closed(z, 1, {natural}, at(2, var(0), lookup));
    const auto claim = k::Proposition::exists(type(z), k::Proposition::conjunction(equal(z, var(0), lit(z, 7)), all));
    const k::Context context;
    const auto goal = quantify({lookup}, imply_all({base, step}, claim));
    const auto evidence = proposal(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(accepted(context, goal, evidence->proof));
    for (const auto& premise : {base, step}) {
        const auto weakened = quantify({lookup}, imply_all({premise}, claim));
        CPPL_CHECK(!accepted(context, weakened, evidence->proof));
        CPPL_CHECK(not_accepted_from_automation(context, weakened));
    }
}
