// The float lemma table (RFC 0030, KERNEL.md 11): a transcription, row by row,
// of formal/coq/FloatFacts.v's `float_row`. Each row is a closed proposition
// proven true in every interpretation from the FloatOps.v theorem it names
// (`float_row_sound`), so the rule adds no assumption. A row is added only
// with its proof (TRUST.md TCB-CORE-008).

#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstdint>
#include <optional>
#include <span>
#include <utility>
#include <variant>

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
        default:
            return std::nullopt;
    }
}

// Rows 15 and 16 also name an integer type, the one converted from.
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
    if (row == 15 || row == 16) {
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
