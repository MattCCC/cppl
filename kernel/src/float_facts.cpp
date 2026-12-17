// The float lemma table (RFC 0030, KERNEL.md 11): a transcription, row by row,
// of formal/rocq/FloatFacts.v's `float_row`. Each row is a closed proposition
// proven true in every interpretation from the FloatOps.v theorem it names
// (`float_row_sound`), so the rule adds no assumption. A row is added only
// with its proof (TRUST.md TCB-CORE-008).

#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstdint>
#include <optional>
#include <ranges>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::kernel {

namespace {

constexpr IntType kBit{1, Signedness::Unsigned};

Term var(std::uint32_t index) {
    return Term::variable(VarIndex{index});
}

Term f1(FloatOp op, FloatFormat f, Term a) {
    return Term::float_primitive(op, Type::floating(f), {std::move(a)});
}

Term f2(FloatOp op, FloatFormat f, Term a, Term b) {
    return Term::float_primitive(op, Type::floating(f), {std::move(a), std::move(b)});
}

Proposition is1(Term t) {
    return Proposition::equality(Type{kBit}, std::move(t), Term::literal(kBit, 1));
}

Proposition is0(Term t) {
    return Proposition::equality(Type{kBit}, std::move(t), Term::literal(kBit, 0));
}

Proposition implies(Proposition premise, Proposition conclusion) {
    return Proposition::implication(std::move(premise), std::move(conclusion));
}

Proposition all1(FloatFormat f, Proposition p) {
    return Proposition::for_all(Type::floating(f), std::move(p));
}

Proposition all2(FloatFormat f, Proposition p) {
    return all1(f, all1(f, std::move(p)));
}

Proposition all3(FloatFormat f, Proposition p) {
    return all1(f, all2(f, std::move(p)));
}

Proposition fin(FloatFormat f, Term t) {
    return is1(f1(FloatOp::IsFinite, f, std::move(t)));
}

Proposition fle(FloatFormat f, Term a, Term b) {
    return is1(f2(FloatOp::FLe, f, std::move(a), std::move(b)));
}

Proposition flt(FloatFormat f, Term a, Term b) {
    return is1(f2(FloatOp::FLt, f, std::move(a), std::move(b)));
}

// The encodings of +0, -0 and 1, and the precision, of each format.
Term zero(FloatFormat f) {
    return Term::float_literal(f, 0);
}

Term negative_zero(FloatFormat f) {
    return Term::float_literal(f, f == FloatFormat::Binary32 ? 0x8000'0000U : 0x8000'0000'0000'0000U);
}

Term one(FloatFormat f) {
    return Term::float_literal(f, f == FloatFormat::Binary32 ? 0x3F80'0000U : 0x3FF0'0000'0000'0000U);
}

std::uint16_t precision(FloatFormat f) {
    return f == FloatFormat::Binary32 ? 24 : 53;
}

// A monotonicity row: for all x (#2), y (#1) and z (#0), finite, under the
// premises and x <= y, a <= b.
Proposition mono(FloatFormat f, std::vector<Proposition> premises, Term a, Term b) {
    Proposition body = implies(fle(f, var(2), var(1)), fle(f, std::move(a), std::move(b)));
    for (Proposition& premise : std::views::reverse(premises)) {
        body = implies(std::move(premise), std::move(body));
    }
    return all3(f, implies(fin(f, var(2)), implies(fin(f, var(1)), implies(fin(f, var(0)), std::move(body)))));
}

// fneg_is_nan, fneg_is_inf, fneg_is_finite: negation keeps the class.
Proposition negation_keeps(FloatOp predicate, FloatFormat f) {
    return all1(
        f, Proposition::equality(Type{kBit}, f1(predicate, f, f1(FloatOp::FNeg, f, var(0))), f1(predicate, f, var(0))));
}

// fadd_nan_l ... fdiv_nan_r: a NaN operand, x (#1) or y (#0), gives a NaN.
Proposition nan_operand(FloatOp op, FloatFormat f, std::uint32_t operand) {
    return all2(
        f, implies(is1(f1(FloatOp::IsNan, f, var(operand))), is1(f1(FloatOp::IsNan, f, f2(op, f, var(1), var(0))))));
}

// fadd_finite_not_nan, fmul_finite_not_nan: finite operands give no NaN.
Proposition finite_not_nan(FloatOp op, FloatFormat f) {
    return all2(f, implies(is1(f1(FloatOp::IsFinite, f, var(1))),
                           implies(is1(f1(FloatOp::IsFinite, f, var(0))),
                                   is0(f1(FloatOp::IsNan, f, f2(op, f, var(1), var(0)))))));
}

std::optional<Proposition> float_row_at(std::uint32_t row, FloatFormat f) {
    const Type t = Type::floating(f);
    switch (row) {
        case 0: // fadd_comm
            return all2(f, Proposition::equality(t, f2(FloatOp::FAdd, f, var(1), var(0)),
                                                 f2(FloatOp::FAdd, f, var(0), var(1))));
        case 1: // fmul_comm
            return all2(f, Proposition::equality(t, f2(FloatOp::FMul, f, var(1), var(0)),
                                                 f2(FloatOp::FMul, f, var(0), var(1))));
        case 2:
            return nan_operand(FloatOp::FAdd, f, 1);
        case 3:
            return nan_operand(FloatOp::FAdd, f, 0);
        case 4:
            return nan_operand(FloatOp::FMul, f, 1);
        case 5:
            return nan_operand(FloatOp::FMul, f, 0);
        case 6:
            return nan_operand(FloatOp::FDiv, f, 1);
        case 7:
            return nan_operand(FloatOp::FDiv, f, 0);
        case 8:
            return finite_not_nan(FloatOp::FAdd, f);
        case 9:
            return finite_not_nan(FloatOp::FMul, f);
        case 10: // fdiv_finite_not_nan: nor a finite value over a finite nonzero one
            return all2(f, implies(is1(f1(FloatOp::IsFinite, f, var(1))),
                                   implies(is1(f1(FloatOp::IsFinite, f, var(0))),
                                           implies(is0(f2(FloatOp::FEq, f, var(0), zero(f))),
                                                   is0(f1(FloatOp::IsNan, f, f2(FloatOp::FDiv, f, var(1), var(0))))))));
        case 11: // fmul_one_r: x * 1 = x for finite x
            return all1(f, implies(is1(f1(FloatOp::IsFinite, f, var(0))),
                                   Proposition::equality(t, f2(FloatOp::FMul, f, var(0), one(f)), var(0))));
        case 12: // fadd_zero_r: x + 0 = x for finite nonzero x
            return all1(f, implies(is1(f1(FloatOp::IsFinite, f, var(0))),
                                   implies(is0(f2(FloatOp::FEq, f, var(0), zero(f))),
                                           Proposition::equality(t, f2(FloatOp::FAdd, f, var(0), zero(f)), var(0)))));
        case 13: // fadd_monotone: x <= y gives x + z <= y + z, all finite
            return all3(f, implies(is1(f1(FloatOp::IsFinite, f, var(2))),
                                   implies(is1(f1(FloatOp::IsFinite, f, var(1))),
                                           implies(is1(f1(FloatOp::IsFinite, f, var(0))),
                                                   implies(is1(f2(FloatOp::FLe, f, var(2), var(1))),
                                                           is1(f2(FloatOp::FLe, f, f2(FloatOp::FAdd, f, var(2), var(0)),
                                                                  f2(FloatOp::FAdd, f, var(1), var(0)))))))));
        case 14: // fmul_monotone: x <= y gives x * z <= y * z, all finite and 0 <= z
            return all3(
                f, implies(is1(f1(FloatOp::IsFinite, f, var(2))),
                           implies(is1(f1(FloatOp::IsFinite, f, var(1))),
                                   implies(is1(f1(FloatOp::IsFinite, f, var(0))),
                                           implies(is1(f2(FloatOp::FLe, f, zero(f), var(0))),
                                                   implies(is1(f2(FloatOp::FLe, f, var(2), var(1))),
                                                           is1(f2(FloatOp::FLe, f, f2(FloatOp::FMul, f, var(2), var(0)),
                                                                  f2(FloatOp::FMul, f, var(1), var(0))))))))));
        case 17: // flt_irrefl
            return all1(f, is0(f2(FloatOp::FLt, f, var(0), var(0))));
        case 18: // flt_trans
            return all3(f, implies(is1(f2(FloatOp::FLt, f, var(2), var(1))),
                                   implies(is1(f2(FloatOp::FLt, f, var(1), var(0))),
                                           is1(f2(FloatOp::FLt, f, var(2), var(0))))));
        case 19: // fle_total, for non-NaN operands
            return all2(f, implies(is0(f1(FloatOp::IsNan, f, var(1))),
                                   implies(is0(f1(FloatOp::IsNan, f, var(0))),
                                           Proposition::disjunction(is1(f2(FloatOp::FLe, f, var(1), var(0))),
                                                                    is1(f2(FloatOp::FLe, f, var(0), var(1)))))));
        case 20: // feq_nan_l: NaN is equal to nothing
            return all2(f, implies(is1(f1(FloatOp::IsNan, f, var(1))), is0(f2(FloatOp::FEq, f, var(1), var(0)))));
        case 21: // feq_nan_r
            return all2(f, implies(is1(f1(FloatOp::IsNan, f, var(0))), is0(f2(FloatOp::FEq, f, var(1), var(0)))));
        case 22: // feq_zeros: 0 == -0
            return is1(f2(FloatOp::FEq, f, zero(f), negative_zero(f)));
        case 23: // finite_not_nan
            return all1(f, implies(fin(f, var(0)), is0(f1(FloatOp::IsNan, f, var(0)))));
        case 24: // finite_not_inf
            return all1(f, implies(fin(f, var(0)), is0(f1(FloatOp::IsInf, f, var(0)))));
        case 25: // not_nan_inf_finite
            return all1(f, implies(is0(f1(FloatOp::IsNan, f, var(0))),
                                   implies(is0(f1(FloatOp::IsInf, f, var(0))), fin(f, var(0)))));
        case 26: // finite_between: a (#2) <= x (#0) <= b (#1), a and b finite
            return all3(f, implies(fin(f, var(2)),
                                   implies(fin(f, var(1)), implies(fle(f, var(2), var(0)),
                                                                   implies(fle(f, var(0), var(1)), fin(f, var(0)))))));
        case 27:
            return negation_keeps(FloatOp::IsNan, f);
        case 28:
            return negation_keeps(FloatOp::IsInf, f);
        case 29:
            return negation_keeps(FloatOp::IsFinite, f);
        case 30: // fneg_antitone: x <= y gives -y <= -x
            return all2(
                f, implies(fle(f, var(1), var(0)), fle(f, f1(FloatOp::FNeg, f, var(0)), f1(FloatOp::FNeg, f, var(1)))));
        case 31: // flt_feq: x < y gives x != y
            return all2(f, implies(flt(f, var(1), var(0)), is0(f2(FloatOp::FEq, f, var(1), var(0)))));
        case 32: // flt_feq_sym: x < y gives y != x
            return all2(f, implies(flt(f, var(1), var(0)), is0(f2(FloatOp::FEq, f, var(0), var(1)))));
        case 33: // fle_trans
            return all3(f, implies(fle(f, var(2), var(1)), implies(fle(f, var(1), var(0)), fle(f, var(2), var(0)))));
        case 34: // fle_flt_trans
            return all3(f, implies(fle(f, var(2), var(1)), implies(flt(f, var(1), var(0)), flt(f, var(2), var(0)))));
        case 35: // flt_fle_trans
            return all3(f, implies(flt(f, var(2), var(1)), implies(fle(f, var(1), var(0)), flt(f, var(2), var(0)))));
        case 36: // flt_fle
            return all2(f, implies(flt(f, var(1), var(0)), fle(f, var(1), var(0))));
        case 37: // fadd_monotone_r: z + x <= z + y
            return mono(f, {}, f2(FloatOp::FAdd, f, var(0), var(2)), f2(FloatOp::FAdd, f, var(0), var(1)));
        case 38: // fsub_monotone_l: x - z <= y - z
            return mono(f, {}, f2(FloatOp::FSub, f, var(2), var(0)), f2(FloatOp::FSub, f, var(1), var(0)));
        case 39: // fsub_antitone_r: z - y <= z - x
            return mono(f, {}, f2(FloatOp::FSub, f, var(0), var(1)), f2(FloatOp::FSub, f, var(0), var(2)));
        case 40: // fmul_monotone_r: 0 <= z gives z * x <= z * y
            return mono(f, {fle(f, zero(f), var(0))}, f2(FloatOp::FMul, f, var(0), var(2)),
                        f2(FloatOp::FMul, f, var(0), var(1)));
        case 41: // fmul_antitone_l: z <= 0 gives y * z <= x * z
            return mono(f, {fle(f, var(0), zero(f))}, f2(FloatOp::FMul, f, var(1), var(0)),
                        f2(FloatOp::FMul, f, var(2), var(0)));
        case 42: // fmul_antitone_r: z <= 0 gives z * y <= z * x
            return mono(f, {fle(f, var(0), zero(f))}, f2(FloatOp::FMul, f, var(0), var(1)),
                        f2(FloatOp::FMul, f, var(0), var(2)));
        case 43: // fdiv_monotone_l: 0 < z gives x / z <= y / z
            return mono(f, {flt(f, zero(f), var(0))}, f2(FloatOp::FDiv, f, var(2), var(0)),
                        f2(FloatOp::FDiv, f, var(1), var(0)));
        case 44: // fdiv_antitone_l: z < 0 gives y / z <= x / z
            return mono(f, {flt(f, var(0), zero(f))}, f2(FloatOp::FDiv, f, var(1), var(0)),
                        f2(FloatOp::FDiv, f, var(2), var(0)));
        case 45: // fdiv_antitone_r: 0 <= z and 0 < x give z / y <= z / x
            return mono(f, {fle(f, zero(f), var(0)), flt(f, zero(f), var(2))}, f2(FloatOp::FDiv, f, var(0), var(1)),
                        f2(FloatOp::FDiv, f, var(0), var(2)));
        case 46: // fdiv_monotone_r: z <= 0 and 0 < x give z / x <= z / y
            return mono(f, {fle(f, var(0), zero(f)), flt(f, zero(f), var(2))}, f2(FloatOp::FDiv, f, var(0), var(2)),
                        f2(FloatOp::FDiv, f, var(0), var(1)));
        case 47: // fdiv_antitone_r_neg: 0 <= z and y < 0 give z / y <= z / x
            return mono(f, {fle(f, zero(f), var(0)), flt(f, var(1), zero(f))}, f2(FloatOp::FDiv, f, var(0), var(1)),
                        f2(FloatOp::FDiv, f, var(0), var(2)));
        case 48: // fdiv_monotone_r_neg: z <= 0 and y < 0 give z / x <= z / y
            return mono(f, {fle(f, var(0), zero(f)), flt(f, var(1), zero(f))}, f2(FloatOp::FDiv, f, var(0), var(2)),
                        f2(FloatOp::FDiv, f, var(0), var(1)));
        case 49: // fsub_fadd: x - y = x + -y
            return all2(f, Proposition::equality(t, f2(FloatOp::FSub, f, var(1), var(0)),
                                                 f2(FloatOp::FAdd, f, var(1), f1(FloatOp::FNeg, f, var(0)))));
        case 51: // feq_refl
            return all1(f, implies(is0(f1(FloatOp::IsNan, f, var(0))), is1(f2(FloatOp::FEq, f, var(0), var(0)))));
        case 52: // feq_sym
            return all2(f, implies(is1(f2(FloatOp::FEq, f, var(1), var(0))), is1(f2(FloatOp::FEq, f, var(0), var(1)))));
        case 53: // feq_fle
            return all2(f, implies(is1(f2(FloatOp::FEq, f, var(1), var(0))), fle(f, var(1), var(0))));
        case 54: // fle_antisym
            return all2(f, implies(fle(f, var(1), var(0)),
                                   implies(fle(f, var(0), var(1)), is1(f2(FloatOp::FEq, f, var(1), var(0))))));
        case 55: // not_flt_fle
            return all2(f, implies(is0(f1(FloatOp::IsNan, f, var(1))),
                                   implies(is0(f1(FloatOp::IsNan, f, var(0))),
                                           implies(is0(f2(FloatOp::FLt, f, var(1), var(0))), fle(f, var(0), var(1))))));
        case 56: // not_fle_flt
            return all2(f, implies(is0(f1(FloatOp::IsNan, f, var(1))),
                                   implies(is0(f1(FloatOp::IsNan, f, var(0))),
                                           implies(is0(f2(FloatOp::FLe, f, var(1), var(0))), flt(f, var(0), var(1))))));
        case 57: // fle_not_nan_l
            return all2(f, implies(fle(f, var(1), var(0)), is0(f1(FloatOp::IsNan, f, var(1)))));
        case 58: // fle_not_nan_r
            return all2(f, implies(fle(f, var(1), var(0)), is0(f1(FloatOp::IsNan, f, var(0)))));
        default:
            return std::nullopt;
    }
}

// Rows 15, 16 and 50 also name an integer type, the one converted from.
std::optional<Proposition> float_row_from(std::uint32_t row, FloatFormat f, const IntType& n) {
    const Type t{n};
    if (row == 15 && is_supported(n)) {
        // of_int_monotone: m <= n gives fof_int(m) <= fof_int(n)
        return Proposition::for_all(
            t, Proposition::for_all(t, implies(is1(Term::primitive(PrimOp::LessEqual, n, {var(1), var(0)})),
                                               is1(f2(FloatOp::FLe, f, f1(FloatOp::FOfInt, f, var(1)),
                                                      f1(FloatOp::FOfInt, f, var(0)))))));
    }
    if (row == 16 && is_machine(n) && n.width <= precision(f)) {
        // of_int_exact: an integer of at most prec bits converts exactly, so
        // truncating it back gives it again
        return Proposition::for_all(
            t, Proposition::equality(t, Term::float_primitive(FloatOp::FTrunc, t, {f1(FloatOp::FOfInt, f, var(0))}),
                                     var(0)));
    }
    if (row == 50 && is_machine(n)) {
        // of_int_finite: an integer of a machine type converts to a finite value
        return Proposition::for_all(t, fin(f, f1(FloatOp::FOfInt, f, var(0))));
    }
    return std::nullopt;
}

} // namespace

std::optional<Proposition> float_row(std::uint32_t row, std::span<const Type> types) {
    if (types.empty()) {
        return std::nullopt;
    }
    const auto* floating = std::get_if<FloatType>(&types[0].node);
    if (floating == nullptr ||
        (floating->format != FloatFormat::Binary32 && floating->format != FloatFormat::Binary64)) {
        return std::nullopt;
    }
    if (row == 15 || row == 16 || row == 50) {
        if (types.size() != 2 || !types[1].is_integer()) {
            return std::nullopt;
        }
        return float_row_from(row, floating->format, types[1].integer_type());
    }
    if (types.size() != 1) {
        return std::nullopt;
    }
    return float_row_at(row, floating->format);
}

} // namespace cppl::kernel
