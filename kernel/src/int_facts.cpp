// The integer lemma table (RFC 0033, KERNEL.md 11): a transcription, row by
// row, of formal/rocq/IntFacts.v's `int_row`. Each row is a closed proposition
// about an integer type's truncated quotient and the representability of
// a product, proven true in every interpretation (`int_row_sound`), so the rule
// adds no assumption. A row is added only with its proof (TRUST.md
// TCB-CORE-008).

#include "cppl/kernel/integer_facts.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstdint>
#include <optional>
#include <span>
#include <utility>

namespace cppl::kernel {

namespace {

constexpr IntType kBit{1, Signedness::Unsigned};

Term var(std::uint32_t index) {
    return Term::variable(VarIndex{index});
}

Term p2(PrimOp op, const IntType& t, Term a, Term b) {
    return Term::primitive(op, t, {std::move(a), std::move(b)});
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

// The statement under the outer binder is named before the call that binds
// it: at most one argument expression then does more than name an object, so
// the order in which the argument expressions are evaluated decides nothing.
Proposition all2(const IntType& t, Proposition p) {
    Proposition inner = Proposition::for_all(Type{t}, std::move(p));
    return Proposition::for_all(Type{t}, std::move(inner));
}

Proposition all3(const IntType& t, Proposition p) {
    Proposition inner = all2(t, std::move(p));
    return Proposition::for_all(Type{t}, std::move(inner));
}

// `quot(x, d) * d` fits, under `premise` (x is #1 and d #0).
Proposition quotient_product_fits(const IntType& t, Proposition premise) {
    return all2(
        t, implies(std::move(premise), is1(p2(PrimOp::MulFits, t, p2(PrimOp::Quotient, t, var(1), var(0)), var(0)))));
}

// a (#2) between 0 and c (#1), as `toward` states, times b (#0) fits where c
// times b does.
Proposition toward_zero(const IntType& t, Proposition sign, Proposition toward) {
    return all3(
        t, implies(std::move(sign), implies(std::move(toward), implies(is1(p2(PrimOp::MulFits, t, var(1), var(0))),
                                                                       is1(p2(PrimOp::MulFits, t, var(2), var(0)))))));
}

// x (#2) of the sign `sign` over a positive divisor d (#1) and a larger one e
// (#0): `lesser` <= `greater`.
Proposition antitone(const IntType& t, Proposition sign, Term lesser, Term greater) {
    const Term zero = Term::literal(t, 0);
    Proposition body = is1(p2(PrimOp::LessEqual, t, std::move(lesser), std::move(greater)));
    body = implies(is1(p2(PrimOp::LessEqual, t, var(1), var(0))), std::move(body));
    body = implies(is1(p2(PrimOp::Less, t, zero, var(1))), std::move(body));
    return all3(t, implies(std::move(sign), std::move(body)));
}

} // namespace

std::optional<Proposition> int_row(std::uint32_t row, std::span<const Type> types) {
    if (types.size() != 1 || !types[0].is_integer()) {
        return std::nullopt;
    }
    const IntType t = types[0].integer_type();
    if (!is_supported(t)) {
        return std::nullopt;
    }
    const Term zero = Term::literal(t, 0);
    // The core quotient and remainder are total. A source division still
    // owes its own definedness obligations, including a nonzero divisor.
    if (row == 9) {
        return all2(t, Proposition::equality(Type{t},
                                             p2(PrimOp::AddWrap, t,
                                                p2(PrimOp::MulWrap, t, p2(PrimOp::Quotient, t, var(1), var(0)), var(0)),
                                                p2(PrimOp::Remainder, t, var(1), var(0))),
                                             var(1)));
    }
    if (row == 10) { // rem_self: at x = 0 the remainder is the dividend
        return Proposition::for_all(Type{t},
                                    Proposition::equality(Type{t}, p2(PrimOp::Remainder, t, var(0), var(0)), zero));
    }
    if (row == 11) { // quot_self: unless x is 0; the signed type of width 1 has no 1
        if (t.signedness == Signedness::Signed && t.width == 1) {
            return std::nullopt;
        }
        return Proposition::for_all(
            Type{t},
            implies(is0(p2(PrimOp::Equal, t, var(0), zero)),
                    Proposition::equality(Type{t}, p2(PrimOp::Quotient, t, var(0), var(0)), Term::literal(t, 1))));
    }
    if (t.signedness == Signedness::Unsigned) {
        switch (row) {
            case 6: // quot_mul_fits_unsigned
                return all2(t, is1(p2(PrimOp::MulFits, t, p2(PrimOp::Quotient, t, var(1), var(0)), var(0))));
            case 7: // mul_fits_smaller
                return all3(t, implies(is1(p2(PrimOp::LessEqual, t, var(2), var(1))),
                                       implies(is1(p2(PrimOp::MulFits, t, var(1), var(0))),
                                               is1(p2(PrimOp::MulFits, t, var(2), var(0))))));
            case 8: // quot_antitone_unsigned
                return all3(t, implies(is1(p2(PrimOp::Less, t, zero, var(1))),
                                       implies(is1(p2(PrimOp::LessEqual, t, var(1), var(0))),
                                               is1(p2(PrimOp::LessEqual, t, p2(PrimOp::Quotient, t, var(2), var(0)),
                                                      p2(PrimOp::Quotient, t, var(2), var(1)))))));
            default:
                return std::nullopt;
        }
    }
    if (row < 4 && !is_machine(t)) {
        return std::nullopt;
    }
    switch (row) {
        case 0: // quot_mul_fits_dividend: unless x is the least value
            return quotient_product_fits(t, is0(p2(PrimOp::Equal, t, var(1), Term::literal(t, minimum_value(t)))));
        case 1: // quot_mul_fits_divisor: unless d is -1
            return quotient_product_fits(t, is0(p2(PrimOp::Equal, t, var(0), Term::literal(t, -1))));
        case 2: // mul_fits_toward_zero_nonneg: 0 <= a <= c
            return toward_zero(t, is1(p2(PrimOp::LessEqual, t, zero, var(2))),
                               is1(p2(PrimOp::LessEqual, t, var(2), var(1))));
        case 3: // mul_fits_toward_zero_nonpos: c <= a <= 0
            return toward_zero(t, is1(p2(PrimOp::LessEqual, t, var(2), zero)),
                               is1(p2(PrimOp::LessEqual, t, var(1), var(2))));
        case 4: // quot_antitone_divisor_nonneg: 0 <= x gives x / e <= x / d
            return antitone(t, is1(p2(PrimOp::LessEqual, t, zero, var(2))), p2(PrimOp::Quotient, t, var(2), var(0)),
                            p2(PrimOp::Quotient, t, var(2), var(1)));
        case 5: // quot_antitone_divisor_nonpos: x <= 0 gives x / d <= x / e
            return antitone(t, is1(p2(PrimOp::LessEqual, t, var(2), zero)), p2(PrimOp::Quotient, t, var(2), var(1)),
                            p2(PrimOp::Quotient, t, var(2), var(0)));
        default:
            return std::nullopt;
    }
}

} // namespace cppl::kernel
