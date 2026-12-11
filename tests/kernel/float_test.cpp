// The float formers of the core (RFC 0030): which literals and primitives are
// well typed, what normalization does to them, and the float lemma table's
// rule, which concludes a row exactly and nothing else.

#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <cstdint>
#include <limits>
#include <optional>
#include <utility>
#include <vector>

namespace {

namespace k = cppl::kernel;

constexpr k::IntType kBit{1, k::Signedness::Unsigned};
constexpr k::IntType kI64{64, k::Signedness::Signed};
constexpr k::FloatFormat k64 = k::FloatFormat::Binary64;
constexpr k::FloatFormat k32 = k::FloatFormat::Binary32;
constexpr std::uint64_t kOne64 = 0x3FF0'0000'0000'0000U;
constexpr std::uint64_t kNaN64 = 0x7FF8'0000'0000'0000U;

k::Type f64() {
    return k::Type::floating(k64);
}

k::Term lit(std::uint64_t bits, k::FloatFormat format = k64) {
    return k::Term::float_literal(format, bits);
}

k::Term var(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

k::Term prim(k::FloatOp op, k::Type type, std::vector<k::Term> arguments) {
    return k::Term::float_primitive(op, std::move(type), std::move(arguments));
}

bool typed(const k::Term& term, const std::vector<k::Type>& locals = {}) {
    return k::type_of({}, locals, term, {}).has_value();
}

bool accepted(const k::Proposition& goal, const k::ProofTerm& proof) {
    return k::check({}, goal, proof, {}).has_value();
}

} // namespace

CPPL_TEST(a_float_literal_is_well_typed_exactly_when_canonical) {
    CPPL_CHECK(*k::type_of({}, {}, lit(kOne64), {}) == f64());
    CPPL_CHECK(typed(lit(kNaN64)));
    CPPL_CHECK(typed(lit(0x8000'0000'0000'0000U)));
    // Another NaN, a negative NaN, and a binary32 pattern past 32 bits.
    CPPL_CHECK(!typed(lit(0x7FF0'0000'0000'0001U)));
    CPPL_CHECK(!typed(lit(0xFFF8'0000'0000'0000U)));
    CPPL_CHECK(!typed(lit(0x1'0000'0000U, k32)));
    CPPL_CHECK(typed(lit(0x7FC0'0000U, k32)));
    CPPL_CHECK(!typed(lit(0x7FC0'0001U, k32)));
}

CPPL_TEST(a_float_primitive_is_typed_by_its_operation) {
    const k::Term one = lit(kOne64);
    CPPL_CHECK(*k::type_of({}, {}, prim(k::FloatOp::FAdd, f64(), {one, one}), {}) == f64());
    CPPL_CHECK(*k::type_of({}, {}, prim(k::FloatOp::FLt, f64(), {one, one}), {}) == k::Type{kBit});
    CPPL_CHECK(*k::type_of({}, {}, prim(k::FloatOp::Signbit, f64(), {one}), {}) == k::Type{kBit});
    // The formats must agree, the arity is fixed, and the annotation is a float.
    CPPL_CHECK(!typed(prim(k::FloatOp::FAdd, f64(), {one, lit(0x3F80'0000U, k32)})));
    CPPL_CHECK(!typed(prim(k::FloatOp::FAdd, k::Type::floating(k32), {one, one})));
    CPPL_CHECK(!typed(prim(k::FloatOp::FAdd, f64(), {one})));
    CPPL_CHECK(!typed(prim(k::FloatOp::FNeg, f64(), {one, one})));
    CPPL_CHECK(!typed(prim(k::FloatOp::FAdd, k::Type{kI64}, {one, one})));
    CPPL_CHECK(!typed(prim(k::FloatOp::FAdd, f64(), {one, k::Term::literal(kI64, 1)})));
    // A conversion from any supported integer, to a machine integer only.
    CPPL_CHECK(typed(prim(k::FloatOp::FOfInt, f64(), {k::Term::literal(k::kMathInteger, 1)})));
    CPPL_CHECK(!typed(prim(k::FloatOp::FOfInt, f64(), {one})));
    CPPL_CHECK(!typed(prim(k::FloatOp::FOfInt, k::Type{kI64}, {k::Term::literal(kI64, 1)})));
    CPPL_CHECK(*k::type_of({}, {}, prim(k::FloatOp::FTrunc, k::Type{kI64}, {one}), {}) == k::Type{kI64});
    CPPL_CHECK(!typed(prim(k::FloatOp::FTrunc, k::Type{k::kMathInteger}, {one})));
    CPPL_CHECK(!typed(prim(k::FloatOp::FTrunc, f64(), {one})));
    CPPL_CHECK(*k::type_of({}, {}, prim(k::FloatOp::FConvert, k::Type::floating(k32), {one}), {}) ==
               k::Type::floating(k32));
    CPPL_CHECK(!typed(prim(k::FloatOp::FConvert, k::Type::floating(k32), {k::Term::literal(kI64, 1)})));
    CPPL_CHECK(!typed(prim(k::FloatOp::FConvert, k::Type{kI64}, {one})));
}

CPPL_TEST(normalization_folds_literals_and_orders_only_commutative_operands) {
    const auto normal = [](const k::Term& term) {
        return k::normalize({}, term, {});
    };
    CPPL_CHECK(*normal(prim(k::FloatOp::FAdd, f64(), {lit(kOne64), lit(kOne64)})) == lit(0x4000'0000'0000'0000U));
    // A primitive over a variable stays, with fadd's and fmul's operands in
    // term order whichever way they were written; fsub's are never swapped.
    const k::Term sum = prim(k::FloatOp::FAdd, f64(), {var(0), lit(kOne64)});
    const k::Term swapped = prim(k::FloatOp::FAdd, f64(), {lit(kOne64), var(0)});
    CPPL_CHECK(*normal(sum) == *normal(swapped));
    CPPL_CHECK(*normal(prim(k::FloatOp::FMul, f64(), {var(1), var(0)})) ==
               *normal(prim(k::FloatOp::FMul, f64(), {var(0), var(1)})));
    CPPL_CHECK(!(*normal(prim(k::FloatOp::FSub, f64(), {var(1), var(0)})) ==
                 *normal(prim(k::FloatOp::FSub, f64(), {var(0), var(1)}))));
    // x + 0 is not x: nothing of the reals is rewritten.
    CPPL_CHECK(!(*normal(prim(k::FloatOp::FAdd, f64(), {var(0), lit(0)})) == var(0)));
    // A non-canonical literal is never folded.
    CPPL_CHECK(!normal(prim(k::FloatOp::FNeg, f64(), {lit(0x7FF0'0000'0000'0001U)})).has_value());
}

// FloatExamples.v's kof_int_cases at -2^127, which no literal of @Z holds.
CPPL_TEST(the_least_128_bit_integer_converts_to_its_power_of_two) {
    CPPL_CHECK(k::floating::kof_int(k64, std::numeric_limits<k::Wide>::min()) == 0xC7E0'0000'0000'0000U);
    CPPL_CHECK(k::floating::kof_int(k32, std::numeric_limits<k::Wide>::min()) == 0xFF00'0000U);
}

CPPL_TEST(reflexivity_proves_commutativity_and_nothing_more) {
    const auto stated = [](k::FloatOp op) {
        return k::Proposition::for_all(
            f64(), k::Proposition::for_all(f64(), k::Proposition::equality(f64(), prim(op, f64(), {var(1), var(0)}),
                                                                           prim(op, f64(), {var(0), var(1)}))));
    };
    const k::ProofTerm proof =
        k::ProofTerm::forall_introduction(f64(), k::ProofTerm::forall_introduction(f64(), k::ProofTerm::reflexivity()));
    CPPL_CHECK(accepted(stated(k::FloatOp::FAdd), proof));
    CPPL_CHECK(accepted(stated(k::FloatOp::FMul), proof));
    CPPL_CHECK(!accepted(stated(k::FloatOp::FSub), proof));
    CPPL_CHECK(!accepted(stated(k::FloatOp::FDiv), proof));
}

CPPL_TEST(every_float_row_concludes_itself_at_both_formats) {
    for (const k::FloatFormat format : {k32, k64}) {
        const k::Type floating = k::Type::floating(format);
        for (std::uint32_t row = 0; row < 23; ++row) {
            std::vector<k::Type> types{floating};
            if (row == 15 || row == 16) {
                types.push_back(k::Type{k::IntType{16, k::Signedness::Signed}});
            }
            const std::optional<k::Proposition> stated = k::float_row(row, types);
            CPPL_CHECK(stated.has_value());
            CPPL_CHECK(accepted(*stated, k::ProofTerm::float_fact(row, types)));
            // Another row's statement, or the row at the other format, is not it.
            const std::vector<k::Type> other{k::Type::floating(format == k32 ? k64 : k32)};
            if (row != 15 && row != 16) {
                CPPL_CHECK(!accepted(*stated, k::ProofTerm::float_fact(row, other)));
                CPPL_CHECK(!accepted(*stated, k::ProofTerm::float_fact(row == 0 ? 1 : 0, types)));
            }
        }
        CPPL_CHECK(!k::float_row(23, {{floating}}).has_value());
        CPPL_CHECK(!k::float_row(0, {{floating, floating}}).has_value());
        CPPL_CHECK(!k::float_row(15, {{floating}}).has_value());
        CPPL_CHECK(!accepted(k::float_row(0, {{floating}}).value_or(k::Proposition::falsity()),
                             k::ProofTerm::float_fact(23, {floating})));
    }
    // The integer of of_int_monotone is any supported one; of_int_exact's fits
    // the precision and is a machine integer.
    const k::Type f32 = k::Type::floating(k32);
    CPPL_CHECK(k::float_row(15, {{f32, k::Type{k::kMathInteger}}}).has_value());
    CPPL_CHECK(!k::float_row(15, {{f32, f32}}).has_value());
    CPPL_CHECK(k::float_row(16, {{f32, k::Type{k::IntType{24, k::Signedness::Unsigned}}}}).has_value());
    CPPL_CHECK(!k::float_row(16, {{f32, k::Type{k::IntType{25, k::Signedness::Signed}}}}).has_value());
    CPPL_CHECK(k::float_row(16, {{f64(), k::Type{k::IntType{53, k::Signedness::Signed}}}}).has_value());
    CPPL_CHECK(!k::float_row(16, {{f64(), k::Type{kI64}}}).has_value());
    CPPL_CHECK(!k::float_row(16, {{f64(), k::Type{k::kMathInteger}}}).has_value());
    CPPL_CHECK(!k::float_row(15, {{f32, k::Type{k::IntType{0, k::Signedness::Unsigned}}}}).has_value());
    CPPL_CHECK(!k::float_row(15, {{f32, k::Type{k::IntType{65, k::Signedness::Signed}}}}).has_value());
    CPPL_CHECK(!k::float_row(0, {{k::Type{kI64}}}).has_value());
    CPPL_CHECK(!k::float_row(0, {}).has_value());
}

// Substitution reaches a primitive's operands: lifting renumbers them, and a
// literal is the same under any binder.
CPPL_TEST(substitution_reaches_inside_float_primitives) {
    const k::Term sum = prim(k::FloatOp::FAdd, f64(), {var(0), var(1)});
    CPPL_CHECK(k::shift(sum, 1, 0) == prim(k::FloatOp::FAdd, f64(), {var(1), var(2)}));
    CPPL_CHECK(k::shift(sum, 1, 1) == prim(k::FloatOp::FAdd, f64(), {var(0), var(2)}));
    CPPL_CHECK(k::shift(lit(kOne64), 3, 0) == lit(kOne64));
    CPPL_CHECK(k::instantiate(sum, lit(kOne64)) == prim(k::FloatOp::FAdd, f64(), {lit(kOne64), var(0)}));
}

// A row is used by instantiating it: here flt_irrefl at 1.0, which reaches
// inside the primitive's operands.
CPPL_TEST(a_float_row_is_instantiated_inside_its_primitives) {
    const std::vector<k::Type> types{f64()};
    const std::optional<k::Proposition> found = k::float_row(17, types);
    CPPL_CHECK(found.has_value());
    const k::Proposition row = found.value_or(k::Proposition::falsity());
    const k::Term one = lit(kOne64);
    const k::Proposition instance =
        k::Proposition::equality(k::Type{kBit}, prim(k::FloatOp::FLt, f64(), {one, one}), k::Term::literal(kBit, 0));
    CPPL_CHECK(k::instantiate(*std::get<k::Forall>(row.node).body, one) == instance);
    const k::ProofTerm eliminated = k::ProofTerm::forall_elimination(row, k::ProofTerm::float_fact(17, types), one);
    CPPL_CHECK(accepted(instance, eliminated));
    const k::Proposition wrong =
        k::Proposition::equality(k::Type{kBit}, prim(k::FloatOp::FLt, f64(), {one, lit(0)}), k::Term::literal(kBit, 0));
    CPPL_CHECK(!accepted(wrong, eliminated));
}
