// The float formers of the core (RFC 0030): which literals and primitives are
// well typed, what normalization does to them, and the float lemma table's
// rule, which concludes a row exactly and nothing else.

#include "cppl/kernel/arithmetic.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <compare>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <limits>
#include <optional>
#include <utility>
#include <variant>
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
// The annotation may be a subobject of an operand. Capture it before
// normalization moves or reorders the terms, even on untyped input.
CPPL_TEST(float_normalization_snapshots_an_aliased_annotation) {
    for (const auto op : {k::FloatOp::FAdd, k::FloatOp::FMul}) {
        std::vector<k::Term> terms{prim(k::FloatOp::FNeg, f64(), {var(1)}),
                                   prim(k::FloatOp::FNeg, k::Type::floating(k32), {var(0)})};
        if (std::is_lt(k::compare(terms[0], terms[1])))
            std::swap(terms[0], terms[1]);
        CPPL_CHECK(std::is_gt(k::compare(terms[0], terms[1])));
        const auto& annotation = std::get<k::FloatPrim>(terms[0].node).type;
        const auto expected = prim(op, annotation, {terms[1], terms[0]});
        const auto result = k::normalize_float_primitive(op, annotation, std::move(terms));
        CPPL_CHECK(result && *result == expected);
    }
}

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
        for (std::uint32_t row = 0; row < k::kFloatRows; ++row) {
            std::vector<k::Type> types{floating};
            if (row == 15 || row == 16 || row == 50) {
                types.push_back(k::Type{k::IntType{16, k::Signedness::Signed}});
            }
            const std::optional<k::Proposition> stated = k::float_row(row, types);
            CPPL_CHECK(stated.has_value());
            CPPL_CHECK(accepted(*stated, k::ProofTerm::float_fact(row, types)));
            // Another row's statement, or the row at the other format, is not it.
            const std::vector<k::Type> other{k::Type::floating(format == k32 ? k64 : k32)};
            if (row != 15 && row != 16 && row != 50) {
                CPPL_CHECK(!accepted(*stated, k::ProofTerm::float_fact(row, other)));
                CPPL_CHECK(!accepted(*stated, k::ProofTerm::float_fact(row == 0 ? 1 : 0, types)));
            }
        }
        CPPL_CHECK(!k::float_row(k::kFloatRows, {{floating}}).has_value());
        CPPL_CHECK(!k::float_row(k::kFloatRows, {{floating, k::Type{kI64}}}).has_value());
        CPPL_CHECK(!k::float_row(0, {{floating, floating}}).has_value());
        CPPL_CHECK(!k::float_row(15, {{floating}}).has_value());
        CPPL_CHECK(!accepted(k::float_row(0, {{floating}}).value_or(k::Proposition::falsity()),
                             k::ProofTerm::float_fact(k::kFloatRows, {floating})));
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

namespace {

// Rows 23 to 58 written again from formal/rocq/FloatFacts.v, apart from the
// kernel's transcription, so that a row the kernel states otherwise fails here.
k::Term f1(k::FloatOp op, k::FloatFormat f, k::Term a) {
    return prim(op, k::Type::floating(f), {std::move(a)});
}

k::Term f2(k::FloatOp op, k::FloatFormat f, k::Term a, k::Term b) {
    return prim(op, k::Type::floating(f), {std::move(a), std::move(b)});
}

k::Proposition bit(k::Term t, k::Wide value) {
    return k::Proposition::equality(k::Type{kBit}, std::move(t), k::Term::literal(kBit, value));
}

k::Proposition imp(k::Proposition a, k::Proposition b) {
    return k::Proposition::implication(std::move(a), std::move(b));
}

k::Proposition over(k::FloatFormat f, int binders, k::Proposition body) {
    for (int i = 0; i < binders; ++i) {
        body = k::Proposition::for_all(k::Type::floating(f), std::move(body));
    }
    return body;
}

k::Proposition finite(k::FloatFormat f, k::Term t) {
    return bit(f1(k::FloatOp::IsFinite, f, std::move(t)), 1);
}

k::Proposition le(k::FloatFormat f, k::Term a, k::Term b) {
    return bit(f2(k::FloatOp::FLe, f, std::move(a), std::move(b)), 1);
}

k::Proposition lt(k::FloatFormat f, k::Term a, k::Term b) {
    return bit(f2(k::FloatOp::FLt, f, std::move(a), std::move(b)), 1);
}

// x (#2), y (#1) and z (#0) finite, then the side conditions, then x <= y.
k::Proposition monotone(k::FloatFormat f, std::vector<k::Proposition> sides, k::Term a, k::Term b) {
    k::Proposition body = imp(le(f, var(2), var(1)), le(f, std::move(a), std::move(b)));
    while (!sides.empty()) {
        body = imp(std::move(sides.back()), std::move(body));
        sides.pop_back();
    }
    return over(f, 3, imp(finite(f, var(2)), imp(finite(f, var(1)), imp(finite(f, var(0)), std::move(body)))));
}

k::Proposition expected_row(std::uint32_t row, k::FloatFormat f) {
    using Op = k::FloatOp;
    const k::Term zero = lit(0, f);
    const auto op = [f](Op o, std::uint32_t a, std::uint32_t b) {
        return f2(o, f, var(a), var(b));
    };
    switch (row) {
        case 13:
            return monotone(f, {}, op(Op::FAdd, 2, 0), op(Op::FAdd, 1, 0));
        case 14:
            return monotone(f, {le(f, zero, var(0))}, op(Op::FMul, 2, 0), op(Op::FMul, 1, 0));
        case 23:
            return over(f, 1, imp(finite(f, var(0)), bit(f1(Op::IsNan, f, var(0)), 0)));
        case 24:
            return over(f, 1, imp(finite(f, var(0)), bit(f1(Op::IsInf, f, var(0)), 0)));
        case 25:
            return over(
                f, 1, imp(bit(f1(Op::IsNan, f, var(0)), 0), imp(bit(f1(Op::IsInf, f, var(0)), 0), finite(f, var(0)))));
        case 26:
            return over(
                f, 3,
                imp(finite(f, var(2)),
                    imp(finite(f, var(1)), imp(le(f, var(2), var(0)), imp(le(f, var(0), var(1)), finite(f, var(0)))))));
        case 27:
        case 28:
        case 29: {
            const Op predicate = row == 27 ? Op::IsNan : row == 28 ? Op::IsInf : Op::IsFinite;
            return over(f, 1,
                        k::Proposition::equality(k::Type{kBit}, f1(predicate, f, f1(Op::FNeg, f, var(0))),
                                                 f1(predicate, f, var(0))));
        }
        case 30:
            return over(f, 2, imp(le(f, var(1), var(0)), le(f, f1(Op::FNeg, f, var(0)), f1(Op::FNeg, f, var(1)))));
        case 31:
            return over(f, 2, imp(lt(f, var(1), var(0)), bit(op(Op::FEq, 1, 0), 0)));
        case 32:
            return over(f, 2, imp(lt(f, var(1), var(0)), bit(op(Op::FEq, 0, 1), 0)));
        case 33:
            return over(f, 3, imp(le(f, var(2), var(1)), imp(le(f, var(1), var(0)), le(f, var(2), var(0)))));
        case 34:
            return over(f, 3, imp(le(f, var(2), var(1)), imp(lt(f, var(1), var(0)), lt(f, var(2), var(0)))));
        case 35:
            return over(f, 3, imp(lt(f, var(2), var(1)), imp(le(f, var(1), var(0)), lt(f, var(2), var(0)))));
        case 36:
            return over(f, 2, imp(lt(f, var(1), var(0)), le(f, var(1), var(0))));
        case 37:
            return monotone(f, {}, op(Op::FAdd, 0, 2), op(Op::FAdd, 0, 1));
        case 38:
            return monotone(f, {}, op(Op::FSub, 2, 0), op(Op::FSub, 1, 0));
        case 39:
            return monotone(f, {}, op(Op::FSub, 0, 1), op(Op::FSub, 0, 2));
        case 40:
            return monotone(f, {le(f, zero, var(0))}, op(Op::FMul, 0, 2), op(Op::FMul, 0, 1));
        case 41:
            return monotone(f, {le(f, var(0), zero)}, op(Op::FMul, 1, 0), op(Op::FMul, 2, 0));
        case 42:
            return monotone(f, {le(f, var(0), zero)}, op(Op::FMul, 0, 1), op(Op::FMul, 0, 2));
        case 43:
            return monotone(f, {lt(f, zero, var(0))}, op(Op::FDiv, 2, 0), op(Op::FDiv, 1, 0));
        case 44:
            return monotone(f, {lt(f, var(0), zero)}, op(Op::FDiv, 1, 0), op(Op::FDiv, 2, 0));
        case 45:
            return monotone(f, {le(f, zero, var(0)), lt(f, zero, var(2))}, op(Op::FDiv, 0, 1), op(Op::FDiv, 0, 2));
        case 46:
            return monotone(f, {le(f, var(0), zero), lt(f, zero, var(2))}, op(Op::FDiv, 0, 2), op(Op::FDiv, 0, 1));
        case 47:
            return monotone(f, {le(f, zero, var(0)), lt(f, var(1), zero)}, op(Op::FDiv, 0, 1), op(Op::FDiv, 0, 2));
        case 48:
            return monotone(f, {le(f, var(0), zero), lt(f, var(1), zero)}, op(Op::FDiv, 0, 2), op(Op::FDiv, 0, 1));
        case 51:
            return over(f, 1, imp(bit(f1(Op::IsNan, f, var(0)), 0), bit(op(Op::FEq, 0, 0), 1)));
        case 52:
            return over(f, 2, imp(bit(op(Op::FEq, 1, 0), 1), bit(op(Op::FEq, 0, 1), 1)));
        case 53:
            return over(f, 2, imp(bit(op(Op::FEq, 1, 0), 1), le(f, var(1), var(0))));
        case 54:
            return over(f, 2, imp(le(f, var(1), var(0)), imp(le(f, var(0), var(1)), bit(op(Op::FEq, 1, 0), 1))));
        case 55:
        case 56:
            return over(
                f, 2,
                imp(bit(f1(Op::IsNan, f, var(1)), 0),
                    imp(bit(f1(Op::IsNan, f, var(0)), 0), imp(bit(op(row == 55 ? Op::FLt : Op::FLe, 1, 0), 0),
                                                              bit(op(row == 55 ? Op::FLe : Op::FLt, 0, 1), 1)))));
        case 57:
        case 58:
            return over(f, 2, imp(le(f, var(1), var(0)), bit(f1(Op::IsNan, f, var(row == 57 ? 1 : 0)), 0)));
        default:
            return over(f, 2,
                        k::Proposition::equality(k::Type::floating(f), op(Op::FSub, 1, 0),
                                                 f2(Op::FAdd, f, var(1), f1(Op::FNeg, f, var(0)))));
    }
}

// The proposition with premise `index` of its chain under the quantifiers
// made false: its u1 literal turned from 1 to 0 or back. Nothing when there
// is no such premise.
std::optional<k::Proposition> flip_premise(const k::Proposition& p, std::size_t index) {
    if (const auto* all = std::get_if<k::Forall>(&p.node)) {
        auto body = flip_premise(*all->body, index);
        return body ? std::optional{k::Proposition::for_all(all->binder, std::move(*body))} : std::nullopt;
    }
    const auto* implication = std::get_if<k::Implies>(&p.node);
    if (implication == nullptr) {
        return std::nullopt;
    }
    if (index > 0) {
        auto rest = flip_premise(*implication->conclusion, index - 1);
        return rest ? std::optional{imp(*implication->premise, std::move(*rest))} : std::nullopt;
    }
    const auto& premise = std::get<k::Eq>(implication->premise->node);
    const auto& value = std::get<k::Literal>(premise.rhs.node);
    return imp(bit(premise.lhs, 1 - value.value), *implication->conclusion);
}

// How many premises each row's chain has under its quantifiers.
std::size_t premise_count(std::uint32_t row) {
    if (row == 55 || row == 56)
        return 3;
    if (row == 25 || row == 54 || (row >= 33 && row <= 35)) {
        return 2;
    }
    if ((row >= 27 && row <= 29) || row == 49) {
        return 0;
    }
    if (row == 13 || row == 26 || (row >= 37 && row <= 39)) {
        return 4;
    }
    if (row == 14 || (row >= 40 && row <= 44)) {
        return 5;
    }
    return row >= 45 && row <= 48 ? 6 : 1;
}

} // namespace

// Rows 13, 14 and 23 to 58 cover classification, negation, order, monotonicity, fsub as fadd
// of a negation, and of_int_finite. Each is the row the model proves, at
// either format, and nothing else: not the row at the other format, not the
// row with any premise false.
CPPL_TEST(each_new_float_row_is_the_models_row_and_nothing_else) {
    for (const k::FloatFormat format : {k32, k64}) {
        const std::vector<k::Type> types{k::Type::floating(format)};
        const std::vector<k::Type> other{k::Type::floating(format == k32 ? k64 : k32)};
        for (std::uint32_t row = 13; row < k::kFloatRows; ++row) {
            if (row > 14 && row < 23)
                continue;
            if (row == 50)
                continue; // Two types, checked below.
            const k::Proposition expected = expected_row(row, format);
            CPPL_CHECK(k::float_row(row, types) == std::optional{expected});
            CPPL_CHECK(accepted(expected, k::ProofTerm::float_fact(row, types)));
            CPPL_CHECK(!accepted(expected, k::ProofTerm::float_fact(row, other)));
            std::size_t premises = 0;
            for (auto flipped = flip_premise(expected, 0); flipped; flipped = flip_premise(expected, ++premises)) {
                CPPL_CHECK(!accepted(*flipped, k::ProofTerm::float_fact(row, types)));
            }
            CPPL_CHECK(premises == premise_count(row));
        }
        // of_int_finite, at every machine integer type and no other.
        for (const std::uint16_t width : std::initializer_list<std::uint16_t>{1, 16, 32, 53, 64}) {
            for (const k::Signedness sign : {k::Signedness::Signed, k::Signedness::Unsigned}) {
                const k::Type integer{k::IntType{width, sign}};
                const std::vector<k::Type> named{types[0], integer};
                const k::Proposition expected =
                    k::Proposition::for_all(integer, finite(format, f1(k::FloatOp::FOfInt, format, var(0))));
                CPPL_CHECK(k::float_row(50, named) == std::optional{expected});
                CPPL_CHECK(accepted(expected, k::ProofTerm::float_fact(50, named)));
                CPPL_CHECK(!accepted(expected, k::ProofTerm::float_fact(50, {other[0], integer})));
            }
        }
        CPPL_CHECK(!k::float_row(50, {{types[0], k::Type{k::kMathInteger}}}).has_value());
        CPPL_CHECK(!k::float_row(50, {{types[0], k::Type{k::IntType{65, k::Signedness::Signed}}}}).has_value());
        CPPL_CHECK(!k::float_row(50, types).has_value());
    }
}

// The use the rows are for: from 0 < y, row 32 at +0 and y discharges
// feq(y, +0) = 0, the premise of fdiv_finite_not_nan (row 10).
CPPL_TEST(a_positive_divisor_is_not_zero_by_a_row) {
    const std::vector<k::Type> types{f64()};
    const k::Proposition row = k::float_row(32, types).value_or(k::Proposition::falsity());
    const k::Proposition at_zero = k::instantiate(*std::get<k::Forall>(row.node).body, lit(0));
    const k::Proposition goal =
        k::Proposition::for_all(f64(), imp(lt(k64, lit(0), var(0)), bit(f2(k::FloatOp::FEq, k64, var(0), lit(0)), 0)));
    CPPL_CHECK(k::Proposition::for_all(f64(), *std::get<k::Forall>(at_zero.node).body) == goal);
    const k::ProofTerm proof = k::ProofTerm::forall_introduction(
        f64(),
        k::ProofTerm::forall_elimination(
            at_zero, k::ProofTerm::forall_elimination(row, k::ProofTerm::float_fact(32, types), lit(0)), var(0)));
    CPPL_CHECK(accepted(goal, proof));
}
