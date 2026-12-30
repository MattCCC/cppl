// The integer lemma table of the core (RFC 0033): its rule concludes a row
// exactly at its stated types, and each row is what
// formal/rocq/IntFacts.v states, written again here apart from the kernel's
// transcription.

#include "cppl/kernel/check.hpp"
#include "cppl/kernel/integer_facts.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <bit>
#include <cstdint>
#include <initializer_list>
#include <optional>
#include <utility>
#include <vector>

namespace {

namespace k = cppl::kernel;

constexpr k::IntType kBit{1, k::Signedness::Unsigned};

k::Type signed_type(std::uint16_t width) {
    return k::Type{k::IntType{width, k::Signedness::Signed}};
}

bool accepted(const k::Proposition& goal, const k::ProofTerm& proof) {
    return k::check({}, goal, proof, {}).has_value();
}

std::optional<k::RejectionKind> rejection(const k::Proposition& goal, const k::ProofTerm& proof) {
    const k::CheckResult result = k::check({}, goal, proof, {});
    if (result) {
        return std::nullopt;
    }
    return result.error().kind;
}

// The rows as formal/rocq/IntFacts.v writes them: `sall2`/`sall3` binders,
// `is1`/`is0` truths, `sp` primitives and `slit` literals.
k::Term var(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

k::Term sp(k::PrimOp op, const k::IntType& t, k::Term a, k::Term b) {
    return k::Term::primitive(op, t, {std::move(a), std::move(b)});
}

k::Proposition truth(k::Term t, k::Wide value) {
    return k::Proposition::equality(k::Type{kBit}, std::move(t), k::Term::literal(kBit, value));
}

k::Proposition imp(k::Proposition a, k::Proposition b) {
    return k::Proposition::implication(std::move(a), std::move(b));
}

k::Proposition over(const k::IntType& t, int binders, k::Proposition body) {
    for (int i = 0; i < binders; ++i) {
        body = k::Proposition::for_all(k::Type{t}, std::move(body));
    }
    return body;
}

k::Proposition expected_row(std::uint32_t row, const k::IntType& t) {
    using Op = k::PrimOp;
    const k::Term zero = k::Term::literal(t, 0);
    const k::Proposition product = truth(sp(Op::MulFits, t, sp(Op::Quotient, t, var(1), var(0)), var(0)), 1);
    const k::Proposition fits_c = truth(sp(Op::MulFits, t, var(1), var(0)), 1);
    const k::Proposition fits_a = truth(sp(Op::MulFits, t, var(2), var(0)), 1);
    const k::Proposition positive = truth(sp(Op::Less, t, zero, var(1)), 1);
    const k::Proposition larger = truth(sp(Op::LessEqual, t, var(1), var(0)), 1);
    switch (row) {
        case 0:
            return over(t, 2,
                        imp(truth(sp(Op::Equal, t, var(1), k::Term::literal(t, k::minimum_value(t))), 0), product));
        case 1:
            return over(t, 2, imp(truth(sp(Op::Equal, t, var(0), k::Term::literal(t, -1)), 0), product));
        case 2:
            return over(t, 3,
                        imp(truth(sp(Op::LessEqual, t, zero, var(2)), 1),
                            imp(truth(sp(Op::LessEqual, t, var(2), var(1)), 1), imp(fits_c, fits_a))));
        case 3:
            return over(t, 3,
                        imp(truth(sp(Op::LessEqual, t, var(2), zero), 1),
                            imp(truth(sp(Op::LessEqual, t, var(1), var(2)), 1), imp(fits_c, fits_a))));
        case 4:
            return over(t, 3,
                        imp(truth(sp(Op::LessEqual, t, zero, var(2)), 1),
                            imp(positive, imp(larger, truth(sp(Op::LessEqual, t, sp(Op::Quotient, t, var(2), var(0)),
                                                               sp(Op::Quotient, t, var(2), var(1))),
                                                            1)))));
        case 6:
            return over(t, 2, product);
        case 7:
            return over(t, 3, imp(truth(sp(Op::LessEqual, t, var(2), var(1)), 1), imp(fits_c, fits_a)));
        case 8:
            return over(t, 3,
                        imp(positive, imp(larger, truth(sp(Op::LessEqual, t, sp(Op::Quotient, t, var(2), var(0)),
                                                           sp(Op::Quotient, t, var(2), var(1))),
                                                        1))));
        case 9: {
            const auto quotient = sp(Op::Quotient, t, var(1), var(0));
            const auto remainder = sp(Op::Remainder, t, var(1), var(0));
            return over(t, 2,
                        k::Proposition::equality(
                            k::Type{t}, sp(Op::AddWrap, t, sp(Op::MulWrap, t, quotient, var(0)), remainder), var(1)));
        }
        case 10:
            return over(t, 1, k::Proposition::equality(k::Type{t}, sp(Op::Remainder, t, var(0), var(0)), zero));
        case 11:
            return over(
                t, 1,
                imp(truth(sp(Op::Equal, t, var(0), zero), 0),
                    k::Proposition::equality(k::Type{t}, sp(Op::Quotient, t, var(0), var(0)), k::Term::literal(t, 1))));
        default:
            return over(t, 3,
                        imp(truth(sp(Op::LessEqual, t, var(2), zero), 1),
                            imp(positive, imp(larger, truth(sp(Op::LessEqual, t, sp(Op::Quotient, t, var(2), var(1)),
                                                               sp(Op::Quotient, t, var(2), var(0))),
                                                            1)))));
    }
}

bool stated_at(std::uint32_t row, const k::IntType& t) {
    if (t == k::kMathInteger)
        return row == 4 || row == 5 || row >= 9;
    if (t.width < 1 || t.width > 64)
        return false;
    if (t.signedness == k::Signedness::Unsigned)
        return row >= 6;
    // The signed type of width 1 has no 1 for a quotient to be.
    return row < 6 || row == 9 || row == 10 || (row == 11 && t.width > 1);
}

// A row other than `row` that every signed machine type states.
std::uint32_t another(std::uint32_t row) {
    return row == 5 || row == 10 ? 9 : (row + 1) % k::kIntRows;
}

} // namespace

CPPL_TEST(every_int_row_concludes_itself_at_every_signed_machine_width) {
    for (const int width : {1, 2, 8, 16, 32, 63, 64}) {
        const std::vector<k::Type> types{signed_type(static_cast<std::uint16_t>(width))};
        for (std::uint32_t row = 0; row < k::kIntRows; ++row) {
            const std::optional<k::Proposition> stated = k::int_row(row, types);
            if (!stated_at(row, types[0].integer_type())) {
                CPPL_CHECK(!stated.has_value());
                continue;
            }
            CPPL_CHECK(stated.has_value());
            CPPL_CHECK(accepted(*stated, k::ProofTerm::int_fact(row, types)));
            // Another row's statement, or the row at another width, is not it.
            CPPL_CHECK(rejection(*stated, k::ProofTerm::int_fact(another(row), types)) ==
                       k::RejectionKind::ProofShapeMismatch);
            const std::vector<k::Type> other{signed_type(width == 64 ? 32 : 64)};
            CPPL_CHECK(rejection(*stated, k::ProofTerm::int_fact(row, other)) == k::RejectionKind::ProofShapeMismatch);
        }
    }
}

CPPL_TEST(an_int_row_is_stated_only_at_one_supported_integer_type) {
    const k::Type i64 = signed_type(64);
    for (std::uint32_t row = 0; row < k::kIntRows; ++row) {
        CPPL_CHECK(!k::int_row(row, {{k::Type::integer(0, k::Signedness::Unsigned)}}).has_value());
        CPPL_CHECK(!k::int_row(row, {{k::Type::integer(65, k::Signedness::Unsigned)}}).has_value());
        CPPL_CHECK(
            !k::int_row(row, {{k::Type::integer(32, std::bit_cast<k::Signedness>(std::uint8_t{2}))}}).has_value());
        CPPL_CHECK(!k::int_row(row, {{signed_type(65)}}).has_value());
        CPPL_CHECK(!k::int_row(row, {{i64, i64}}).has_value());
        CPPL_CHECK(!k::int_row(row, {}).has_value());
        CPPL_CHECK(!k::int_row(row, {{k::Type::floating(k::FloatFormat::Binary64)}}).has_value());
    }
    CPPL_CHECK(!k::int_row(k::kIntRows, {{i64}}).has_value());
    // Evidence naming no row is malformed, whatever it claims.
    const k::Proposition first = k::int_row(0, {{i64}}).value_or(k::Proposition::falsity());
    CPPL_CHECK(rejection(first, k::ProofTerm::int_fact(k::kIntRows, {i64})) == k::RejectionKind::MalformedProofTerm);
    CPPL_CHECK(rejection(first, k::ProofTerm::int_fact(0, {k::Type{k::IntType{64, k::Signedness::Unsigned}}})) ==
               k::RejectionKind::MalformedProofTerm);
    CPPL_CHECK(rejection(first, k::ProofTerm::int_fact(0, {})) == k::RejectionKind::MalformedProofTerm);
}

CPPL_TEST(every_int_row_is_the_one_the_model_proves) {
    for (std::uint16_t w = 0; w <= 64; ++w) {
        for (auto sign : {k::Signedness::Signed, k::Signedness::Unsigned}) {
            const k::IntType t{w, sign};
            const std::vector<k::Type> types{k::Type{t}};
            for (std::uint32_t row = 0; row < k::kIntRows; ++row) {
                const auto stated = k::int_row(row, types);
                CPPL_CHECK(stated.has_value() == stated_at(row, t));
                if (!stated)
                    continue;
                CPPL_CHECK(*stated == expected_row(row, t));
                CPPL_CHECK(accepted(*stated, k::ProofTerm::int_fact(row, types)));
                CPPL_CHECK(!accepted(k::Proposition::falsity(), k::ProofTerm::int_fact(row, types)));
                const auto other = sign == k::Signedness::Signed ? k::Signedness::Unsigned : k::Signedness::Signed;
                CPPL_CHECK(!accepted(*stated, k::ProofTerm::int_fact(row, {k::Type::integer(w, other)})));
            }
        }
    }
}

// The rows without their premises are false, so the kernel's rule cannot be
// what proves them: the product of the least value's quotient by -1 with -1
// does not fit, and a product beyond the larger factor's need not.
CPPL_TEST(an_int_row_without_its_premise_is_not_concluded) {
    const k::IntType t{64, k::Signedness::Signed};
    const std::vector<k::Type> types{k::Type{t}};
    const k::Proposition product =
        over(t, 2, truth(sp(k::PrimOp::MulFits, t, sp(k::PrimOp::Quotient, t, var(1), var(0)), var(0)), 1));
    for (std::uint32_t row = 0; row < k::kIntRows; ++row) {
        CPPL_CHECK(!accepted(product, k::ProofTerm::int_fact(row, types)));
    }
}

// 0 / 0 is 0 in the core, so a value divided by itself is 1 only where it is
// not 0, and the signed type of width 1, whose -1 / -1 wraps to -1, states
// nothing of it. The remainder is 0 even there.
CPPL_TEST(a_value_divided_by_itself_is_one_only_where_it_is_not_zero) {
    using Op = k::PrimOp;
    for (const k::IntType t :
         {k::IntType{1, k::Signedness::Unsigned}, k::IntType{2, k::Signedness::Signed},
          k::IntType{32, k::Signedness::Unsigned}, k::IntType{64, k::Signedness::Signed}, k::kMathInteger}) {
        const std::vector<k::Type> types{k::Type{t}};
        const k::Term zero = k::Term::literal(t, 0);
        const k::Term one = k::Term::literal(t, 1);
        const k::Proposition one_always =
            over(t, 1, k::Proposition::equality(k::Type{t}, sp(Op::Quotient, t, var(0), var(0)), one));
        const k::Proposition zero_remainder =
            over(t, 1, k::Proposition::equality(k::Type{t}, sp(Op::Remainder, t, var(0), var(0)), zero));
        for (std::uint32_t row = 0; row < k::kIntRows; ++row) {
            CPPL_CHECK(!accepted(one_always, k::ProofTerm::int_fact(row, types)));
            CPPL_CHECK(accepted(zero_remainder, k::ProofTerm::int_fact(row, types)) == (row == 10));
        }
        // The row's instance at 0 has a false premise and concludes nothing of 0 / 0,
        // which the core computes as 0.
        const k::Term self = sp(Op::Quotient, t, zero, zero);
        CPPL_CHECK(accepted(k::Proposition::equality(k::Type{t}, self, zero), k::ProofTerm::reflexivity()));
        CPPL_CHECK(!accepted(k::Proposition::equality(k::Type{t}, self, one), k::ProofTerm::reflexivity()));
        const k::Proposition stated = k::int_row(11, types).value_or(k::Proposition::falsity());
        CPPL_CHECK(accepted(stated, k::ProofTerm::int_fact(11, types)));
        CPPL_CHECK(!accepted(k::Proposition::equality(k::Type{t}, self, one),
                             k::ProofTerm::forall_elimination(stated, k::ProofTerm::int_fact(11, types), zero)));
        // At a value that is not 0 both rows agree with what the core computes.
        const k::Term both = sp(Op::Quotient, t, one, one);
        CPPL_CHECK(accepted(k::Proposition::equality(k::Type{t}, both, one), k::ProofTerm::reflexivity()));
        CPPL_CHECK(accepted(k::Proposition::equality(k::Type{t}, sp(Op::Remainder, t, one, one), zero),
                            k::ProofTerm::reflexivity()));
    }
    const k::IntType narrow{1, k::Signedness::Signed};
    CPPL_CHECK(!k::int_row(11, {{k::Type{narrow}}}).has_value());
    CPPL_CHECK(k::int_row(10, {{k::Type{narrow}}}).has_value());
    // -1 / -1 at that type wraps to -1.
    const k::Term least = k::Term::literal(narrow, -1);
    CPPL_CHECK(accepted(k::Proposition::equality(k::Type{narrow}, sp(Op::Quotient, narrow, least, least), least),
                        k::ProofTerm::reflexivity()));
}
