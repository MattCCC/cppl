#include "cppl/kernel/floating.hpp"

#include "cppl/kernel/types.hpp"

#include <algorithm>
#include <bit>
#include <compare>
#include <cstdint>
#include <optional>
#include <utility>

// A transcription of formal/rocq/FloatEncode.v, FloatCell.v and FloatKernel.v
// (RFC 0030, "The evaluation (fixed)"). Each function carries the name of the
// Coq definition it follows; where Coq divides by a power of two this shifts,
// and where it takes a residue modulo one this masks, which agree on the
// nonnegative integers every such operation meets.
namespace cppl::kernel::floating {

namespace {

using U = WideUnsigned;

// The index of the highest set bit, and 0 for 0, as `Z.log2`.
std::int64_t log2(U n) {
    const auto high = static_cast<std::uint64_t>(n >> 64U);
    if (high != 0) {
        return 64 + std::bit_width(high) - 1;
    }
    const auto low = static_cast<std::uint64_t>(n);
    return low == 0 ? 0 : std::bit_width(low) - 1;
}

// 2^k, for 0 <= k < 128.
U pow2(std::int64_t k) {
    return U{1} << static_cast<unsigned>(k);
}

// n / 2^k and n mod 2^k for 0 <= k. Every n held is below 2^128, so a shift of
// 128 or more leaves 0 and the whole of n as the residue.
U shifted_down(U n, std::int64_t k) {
    return k >= 128 ? U{0} : n >> static_cast<unsigned>(k);
}

U low_bits(U n, std::int64_t k) {
    return k >= 128 ? n : n & (pow2(k) - 1U);
}

// FloatCell.v `cell`: in half units, the exact magnitude lies in
// [n 2^e, (n+1) 2^e), at its left end exactly when `s` is false.
struct Cell {
    U n = 0;
    std::int64_t e = 0;
    bool s = false;
};

// The rounded magnitude: a significand and the exponent of its spacing.
struct Rounded {
    U m = 0;
    std::int64_t g = 0;
};

// One evaluation in format `f`. `failed` is set when an intermediate leaves
// the bound the Coq proves of it; the caller then refuses the result.
class Evaluator {
  public:
    explicit Evaluator(FloatFormat f) : f_(f), format_(format_of(f)) {}

    [[nodiscard]] bool failed() const {
        return failed_;
    }

    // FloatCell.v `rne_j`: rounding of J half spacings, to nearest, ties to
    // even, `exact` when the value is exactly J half spacings.
    static U rne_j(U J, bool exact) {
        const U half = J >> 1U;
        if ((J & 1U) == 0) {
            return half;
        }
        if (exact) {
            return (half & 1U) == 0 ? half : half + 1U;
        }
        return half + 1U;
    }

    // FloatCell.v `log2_cell`: the exponent, in units, of a value in the cell.
    static std::int64_t log2_cell(U n, std::int64_t e) {
        return e == 0 ? log2(n >> 1U) : log2(n) + e - 1;
    }

    // FloatCell.v `round_cell`: empty past the largest finite value.
    std::optional<Rounded> round_cell(U n, std::int64_t e, bool s) {
        const std::int64_t G = std::max<std::int64_t>(0, log2_cell(n, e) - format_.prec + 1);
        // 0 <= G - e < 128 for every cell built here (round_cell_correct's
        // premises: e = 0 or n of at least prec bits).
        const std::int64_t k = G - e;
        if (k < 0 || k >= 128) {
            failed_ = true;
            return std::nullopt;
        }
        const U Qr = rne_j(n >> static_cast<unsigned>(k), !s && low_bits(n, k) == 0);
        if (Qr == pow2(format_.prec)) {
            if (format_.gmax < G + 1) {
                return std::nullopt;
            }
            return Rounded{pow2(format_.prec - 1), G + 1};
        }
        if (format_.gmax < G) {
            return std::nullopt;
        }
        return Rounded{Qr, G};
    }

    // FloatKernel.v `norm`: an exact cell made fine, its significand widened
    // to prec bits or its exponent brought to 0. Below 2^(prec+1)
    // (`norm_width`).
    std::pair<U, std::int64_t> norm(U n, std::int64_t e) {
        if (e == 0 || pow2(format_.prec) <= n) {
            return {n, e};
        }
        const std::int64_t t = std::min(e, format_.prec - log2(n));
        if (t < 0 || t >= 128 || ((n << static_cast<unsigned>(t)) >> static_cast<unsigned>(t)) != n) {
            failed_ = true;
            return {0, 0};
        }
        return {n << static_cast<unsigned>(t), e - t};
    }

    // FloatKernel.v `exact_cell` (the RFC's `exact`): the cell of exactly
    // m 2^k half units.
    Cell exact_cell(U m, std::int64_t k) {
        if (k < 0) {
            return Cell{shifted_down(m, -k), 0, low_bits(m, -k) != 0};
        }
        const auto [n, e] = norm(m, k);
        return Cell{n, e, false};
    }

    // FloatKernel.v `sticky_cell` (the RFC's `sticky`): a cell brought to
    // exponent 0 if below it.
    static Cell sticky_cell(U n, std::int64_t k, bool s) {
        if (k < 0) {
            return Cell{shifted_down(n, -k), 0, s || low_bits(n, -k) != 0};
        }
        return Cell{n, k, s};
    }

    // FloatKernel.v `finish`: the encoding of a nonzero exact value of sign
    // `rs` rounded from its cell.
    std::uint64_t finish(bool rs, const Cell& c) {
        if (failed_) {
            return 0;
        }
        const std::optional<Rounded> rounded = round_cell(c.n, c.e, c.s);
        if (failed_) {
            return 0;
        }
        if (!rounded.has_value()) {
            return sbit(f_, rs) + top(f_) * hp(f_);
        }
        if (rounded->m == 0) {
            return sbit(f_, rs);
        }
        // g * hp + m is below top * hp, so below span (round_cell_shape).
        const U body = U{static_cast<std::uint64_t>(rounded->g)} * hp(f_) + rounded->m;
        if (rounded->g < 0 || body >= U{span(f_)}) {
            failed_ = true;
            return 0;
        }
        return sbit(f_, rs) + static_cast<std::uint64_t>(body);
    }

    // FloatKernel.v `kadd_ord`: the operand a of the larger spacing exponent
    // first, z the sign of an exactly zero sum.
    std::uint64_t kadd_ord(bool z, bool sa, U ma, std::int64_t qa, bool sb, U mb, std::int64_t qb) {
        const std::int64_t d = qa - qb;
        if (d <= format_.prec + 2) {
            // |X| < 2^(2 prec + 3) (`kadd_width`).
            if (d < 0 || ma >= pow2(format_.prec) || mb >= pow2(format_.prec)) {
                failed_ = true;
                return 0;
            }
            const Wide a = static_cast<Wide>(ma << static_cast<unsigned>(d));
            const Wide b = static_cast<Wide>(mb);
            const Wide X = (sa ? -a : a) + (sb ? -b : b);
            if (X == 0) {
                return sbit(f_, z);
            }
            const U magnitude = X < 0 ? static_cast<U>(-X) : static_cast<U>(X);
            return finish(X < 0, exact_cell(magnitude, qb + 1));
        }
        return finish(sa, Cell{8U * ma - (sa == sb ? 0U : 1U), qa - 2, true});
    }

    // FloatKernel.v `kadd_fin`.
    std::uint64_t kadd_fin(bool sx, U mx, std::int64_t qx, bool sy, U my, std::int64_t qy) {
        if (qx < qy) {
            return kadd_ord(sx && sy, sy, my, qy, sx, mx, qx);
        }
        return kadd_ord(sx && sy, sx, mx, qx, sy, my, qy);
    }

    // FloatKernel.v `kmul_fin`. mx my < 2^(2 prec) (`kmul_width`).
    std::uint64_t kmul_fin(bool sx, U mx, std::int64_t qx, bool sy, U my, std::int64_t qy) {
        return finish(sx != sy, exact_cell(mx * my, qx + qy + 1 + format_.emin));
    }

    // FloatKernel.v `kdiv_fin`: the significands' quotient to prec + 1 bits
    // and more, its remainder the sticky bit. mx 2^K < 2^(2 prec + 1)
    // (`kdiv_width`).
    std::uint64_t kdiv_fin(bool sx, U mx, std::int64_t qx, bool sy, U my, std::int64_t qy) {
        const std::int64_t K = format_.prec + 1 + log2(my) - log2(mx);
        if (K < 0 || K >= 128 || my == 0 || ((mx << static_cast<unsigned>(K)) >> static_cast<unsigned>(K)) != mx) {
            failed_ = true;
            return 0;
        }
        // No 128-bit `/` or `%`: kernel::divide and kernel::remainder (types.hpp).
        const Wide A = static_cast<Wide>(mx << static_cast<unsigned>(K));
        const Wide divisor = static_cast<Wide>(my);
        if (A < 0) {
            failed_ = true;
            return 0;
        }
        const U N = static_cast<U>(divide(A, divisor));
        const bool R = remainder(A, divisor) != 0;
        return finish(sx != sy, sticky_cell(N, qx - format_.emin + 1 - qy - K, R));
    }

    // FloatKernel.v `kof_int`.
    std::uint64_t kof_int(Wide n) {
        if (n == 0) {
            return sbit(f_, false);
        }
        const U magnitude = n < 0 ? ~static_cast<U>(n) + 1U : static_cast<U>(n);
        return finish(n < 0, exact_cell(magnitude, 1 - format_.emin));
    }

    // FloatKernel.v `kconvert_fin`, from format `g` into this one.
    std::uint64_t kconvert_fin(FloatFormat g, bool s, U m, std::int64_t q) {
        return finish(s, exact_cell(m, q + 1 + format_of(g).emin - format_.emin));
    }

  private:
    FloatFormat f_;
    Format format_;
    bool failed_ = false;
};

std::optional<std::uint64_t> checked(const Evaluator& evaluator, std::uint64_t result) {
    if (evaluator.failed()) {
        return std::nullopt;
    }
    return result;
}

// FloatKernel.v `key`: a non-NaN encoding's sign and magnitude bits, read as a
// signed integer; both zeros read 0.
Wide key(FloatFormat f, std::uint64_t b) {
    const Wide magnitude = static_cast<Wide>(b % span(f));
    return fsign(f, b) ? -magnitude : magnitude;
}

} // namespace

Format format_of(FloatFormat f) {
    switch (f) {
        case FloatFormat::Binary32:
            return Format{24, -149, 253};
        case FloatFormat::Binary64:
            return Format{53, -1074, 2045};
    }
    return Format{53, -1074, 2045};
}

std::uint64_t hp(FloatFormat f) {
    return std::uint64_t{1} << static_cast<unsigned>(format_of(f).prec - 1);
}

std::uint64_t top(FloatFormat f) {
    return static_cast<std::uint64_t>(format_of(f).gmax + 2);
}

std::uint64_t span(FloatFormat f) {
    return (top(f) + 1U) * hp(f);
}

std::uint64_t sbit(FloatFormat f, bool s) {
    return s ? span(f) : 0U;
}

bool canonicalb(FloatFormat f, std::uint64_t b) {
    // 2 span is 2^64 for binary64: compared in 128 bits.
    return U{b} < 2U * U{span(f)} && (fexp(f, b) != top(f) || ffrac(f, b) == 0 || b == top(f) * hp(f) + hp(f) / 2U);
}

bool fsign(FloatFormat f, std::uint64_t b) {
    return b / span(f) == 1U;
}

std::uint64_t fexp(FloatFormat f, std::uint64_t b) {
    return b % span(f) / hp(f);
}

std::uint64_t ffrac(FloatFormat f, std::uint64_t b) {
    return b % span(f) % hp(f);
}

std::uint64_t kfin_m(FloatFormat f, std::uint64_t b) {
    return fexp(f, b) == 0 ? ffrac(f, b) : hp(f) + ffrac(f, b);
}

std::int64_t kfin_q(FloatFormat f, std::uint64_t b) {
    return fexp(f, b) == 0 ? 0 : static_cast<std::int64_t>(fexp(f, b)) - 1;
}

KClass classify(FloatFormat f, std::uint64_t b) {
    if (fexp(f, b) == top(f)) {
        return ffrac(f, b) == 0 ? KClass::CInf : KClass::CNaN;
    }
    return fexp(f, b) == 0 && ffrac(f, b) == 0 ? KClass::CZero : KClass::CFin;
}

std::uint64_t knan(FloatFormat f) {
    return top(f) * hp(f) + hp(f) / 2U;
}

std::uint64_t kinf(FloatFormat f, bool s) {
    return sbit(f, s) + top(f) * hp(f);
}

std::optional<std::uint64_t> kadd(FloatFormat f, std::uint64_t x, std::uint64_t y) {
    const KClass cx = classify(f, x);
    const KClass cy = classify(f, y);
    if (cx == KClass::CNaN || cy == KClass::CNaN) {
        return knan(f);
    }
    if (cx == KClass::CInf && cy == KClass::CInf) {
        return fsign(f, x) == fsign(f, y) ? x : knan(f);
    }
    if (cx == KClass::CInf) {
        return x;
    }
    if (cy == KClass::CInf) {
        return y;
    }
    if (cx == KClass::CZero && cy == KClass::CZero) {
        return sbit(f, fsign(f, x) && fsign(f, y));
    }
    if (cx == KClass::CZero) {
        return y;
    }
    if (cy == KClass::CZero) {
        return x;
    }
    Evaluator evaluator(f);
    const std::uint64_t result =
        evaluator.kadd_fin(fsign(f, x), kfin_m(f, x), kfin_q(f, x), fsign(f, y), kfin_m(f, y), kfin_q(f, y));
    return checked(evaluator, result);
}

std::optional<std::uint64_t> kneg(FloatFormat f, std::uint64_t x) {
    if (classify(f, x) == KClass::CNaN) {
        return x;
    }
    return fsign(f, x) ? x - span(f) : x + span(f);
}

std::optional<std::uint64_t> ksub(FloatFormat f, std::uint64_t x, std::uint64_t y) {
    const std::optional<std::uint64_t> negated = kneg(f, y);
    if (!negated.has_value()) {
        return std::nullopt;
    }
    return kadd(f, x, *negated);
}

std::optional<std::uint64_t> kmul(FloatFormat f, std::uint64_t x, std::uint64_t y) {
    const KClass cx = classify(f, x);
    const KClass cy = classify(f, y);
    const bool sign = fsign(f, x) != fsign(f, y);
    if (cx == KClass::CNaN || cy == KClass::CNaN) {
        return knan(f);
    }
    if ((cx == KClass::CInf && cy == KClass::CZero) || (cx == KClass::CZero && cy == KClass::CInf)) {
        return knan(f);
    }
    if (cx == KClass::CInf || cy == KClass::CInf) {
        return kinf(f, sign);
    }
    if (cx == KClass::CZero || cy == KClass::CZero) {
        return sbit(f, sign);
    }
    Evaluator evaluator(f);
    const std::uint64_t result =
        evaluator.kmul_fin(fsign(f, x), kfin_m(f, x), kfin_q(f, x), fsign(f, y), kfin_m(f, y), kfin_q(f, y));
    return checked(evaluator, result);
}

std::optional<std::uint64_t> kdiv(FloatFormat f, std::uint64_t x, std::uint64_t y) {
    const KClass cx = classify(f, x);
    const KClass cy = classify(f, y);
    const bool sign = fsign(f, x) != fsign(f, y);
    if (cx == KClass::CNaN || cy == KClass::CNaN) {
        return knan(f);
    }
    if (cx == KClass::CInf && cy == KClass::CInf) {
        return knan(f);
    }
    if (cx == KClass::CInf) {
        return kinf(f, sign);
    }
    if (cy == KClass::CInf) {
        return sbit(f, sign);
    }
    if (cx == KClass::CZero && cy == KClass::CZero) {
        return knan(f);
    }
    if (cy == KClass::CZero) {
        return kinf(f, sign);
    }
    if (cx == KClass::CZero) {
        return sbit(f, sign);
    }
    Evaluator evaluator(f);
    const std::uint64_t result =
        evaluator.kdiv_fin(fsign(f, x), kfin_m(f, x), kfin_q(f, x), fsign(f, y), kfin_m(f, y), kfin_q(f, y));
    return checked(evaluator, result);
}

std::optional<std::uint64_t> kof_int(FloatFormat f, Wide n) {
    Evaluator evaluator(f);
    const std::uint64_t result = evaluator.kof_int(n);
    return checked(evaluator, result);
}

std::optional<std::uint64_t> kconvert(FloatFormat g, FloatFormat f, std::uint64_t x) {
    switch (classify(g, x)) {
        case KClass::CNaN:
            return knan(f);
        case KClass::CInf:
            return kinf(f, fsign(g, x));
        case KClass::CZero:
            return sbit(f, fsign(g, x));
        case KClass::CFin:
            break;
    }
    Evaluator evaluator(f);
    const std::uint64_t result = evaluator.kconvert_fin(g, fsign(g, x), kfin_m(g, x), kfin_q(g, x));
    return checked(evaluator, result);
}

std::optional<std::strong_ordering> kcompare(FloatFormat f, std::uint64_t x, std::uint64_t y) {
    if (classify(f, x) == KClass::CNaN || classify(f, y) == KClass::CNaN) {
        return std::nullopt;
    }
    return key(f, x) <=> key(f, y);
}

bool ksignbit(FloatFormat f, std::uint64_t x) {
    return classify(f, x) == KClass::CNaN ? false : fsign(f, x);
}

std::optional<Wide> ktrunc_wrap(FloatFormat f, std::uint64_t x, const IntType& target) {
    if (!is_machine(target)) {
        return std::nullopt;
    }
    if (classify(f, x) != KClass::CFin) {
        return Wide{0};
    }
    const Format format = format_of(f);
    const U m = kfin_m(f, x);
    const std::int64_t q = kfin_q(f, x);
    U truncated = 0;
    if (-format.emin <= q) {
        const std::int64_t shift = q + format.emin;
        // m 2^shift is a multiple of 2^width once shift reaches the width:
        // wrapped, it is 0 (`shift_wrap`).
        if (shift >= target.width) {
            return Wide{0};
        }
        truncated = m << static_cast<unsigned>(shift);
    } else {
        truncated = shifted_down(m, -format.emin - q);
    }
    // Below 2^(prec + 64), so a Wide holds it and its negation.
    const Wide value = static_cast<Wide>(truncated);
    return wrap_into(target, fsign(f, x) ? -value : value);
}

} // namespace cppl::kernel::floating
