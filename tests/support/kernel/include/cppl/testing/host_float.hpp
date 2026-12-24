#pragma once

// The float primitives of RFC 0030 computed by the host's IEEE 754 hardware,
// binary64 as double and binary32 as float, rounding to nearest even: an
// oracle independent of the kernel's integer transcription. Every NaN the
// host produces is read as the one NaN, since the model has one. Each
// operation is a statement of its own, so no two are contracted into one.

#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <bit>
#include <cmath>
#include <cstdint>
#include <limits>
#include <type_traits>

namespace cppl::testing::host_float {

static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<float>::is_iec559,
              "the host oracle needs IEEE 754 binary64 and binary32");
// The compiler's own macro, not FLT_EVAL_METHOD: with Clang 22 the macOS 27 SDK
// defines no INFINITY where <cfloat> stands before <cmath>, and <random> needs it.
static_assert(__FLT_EVAL_METHOD__ == 0, "the host oracle needs operations evaluated in their own format");

namespace k = cppl::kernel;

inline std::uint64_t nan_bits(k::FloatFormat f) {
    return f == k::FloatFormat::Binary32 ? 0x7FC0'0000U : 0x7FF8'0000'0000'0000U;
}

inline double to_double(k::FloatFormat f, std::uint64_t bits) {
    return f == k::FloatFormat::Binary32 ? double{std::bit_cast<float>(static_cast<std::uint32_t>(bits))}
                                         : std::bit_cast<double>(bits);
}

inline std::uint64_t of_double(double value) {
    return std::isnan(value) ? nan_bits(k::FloatFormat::Binary64) : std::bit_cast<std::uint64_t>(value);
}

inline std::uint64_t of_float(float value) {
    return std::isnan(value) ? nan_bits(k::FloatFormat::Binary32) : std::bit_cast<std::uint32_t>(value);
}

template <typename F> std::uint64_t arithmetic(k::FloatOp op, F x, F y) {
    F result{};
    switch (op) {
        case k::FloatOp::FAdd:
            result = x + y;
            break;
        case k::FloatOp::FSub:
            result = x - y;
            break;
        case k::FloatOp::FMul:
            result = x * y;
            break;
        case k::FloatOp::FDiv:
            result = x / y;
            break;
        default:
            result = -x;
            break;
    }
    if constexpr (std::is_same_v<F, float>) {
        return of_float(result);
    } else {
        return of_double(result);
    }
}

// fadd, fsub, fmul, fdiv, and fneg of `x` alone.
inline std::uint64_t apply(k::FloatOp op, k::FloatFormat f, std::uint64_t x, std::uint64_t y) {
    if (f == k::FloatFormat::Binary32) {
        return arithmetic(op, std::bit_cast<float>(static_cast<std::uint32_t>(x)),
                          std::bit_cast<float>(static_cast<std::uint32_t>(y)));
    }
    return arithmetic(op, std::bit_cast<double>(x), std::bit_cast<double>(y));
}

// feq, flt, fle, funord, is_nan, is_inf, is_finite and signbit, as 0 or 1.
// Every value of binary32 is one of binary64, so its predicates are read there.
inline bool predicate(k::FloatOp op, k::FloatFormat f, std::uint64_t x, std::uint64_t y) {
    const double a = to_double(f, x);
    const double b = to_double(f, y);
    switch (op) {
        case k::FloatOp::FEq:
            return a == b;
        case k::FloatOp::FLt:
            return a < b;
        case k::FloatOp::FLe:
            return a <= b;
        case k::FloatOp::FUnord:
            return std::isunordered(a, b);
        case k::FloatOp::IsNan:
            return std::isnan(a);
        case k::FloatOp::IsInf:
            return std::isinf(a);
        case k::FloatOp::IsFinite:
            return std::isfinite(a);
        default:
            return !std::isnan(a) && std::signbit(a);
    }
}

inline std::uint64_t of_int(k::FloatFormat f, k::Wide n) {
    if (f == k::FloatFormat::Binary32) {
        return of_float(static_cast<float>(n));
    }
    return of_double(static_cast<double>(n));
}

// From format `from` into format `to`.
inline std::uint64_t convert(k::FloatFormat from, k::FloatFormat to, std::uint64_t x) {
    const double value = to_double(from, x);
    if (to == k::FloatFormat::Binary32) {
        return of_float(static_cast<float>(value));
    }
    return of_double(value);
}

// The value truncated toward zero, reduced into `target` by two's complement,
// and 0 when it is not finite.
inline k::Wide trunc_wrap(k::FloatFormat f, std::uint64_t x, const k::IntType& target) {
    const double value = to_double(f, x);
    if (!std::isfinite(value)) {
        return 0;
    }
    const double truncated = std::trunc(value);
    int exponent = 0;
    const double fraction = std::frexp(std::fabs(truncated), &exponent);
    const auto significand = static_cast<std::uint64_t>(std::ldexp(fraction, 53));
    const int shift = exponent - 53;
    k::WideUnsigned magnitude = 0;
    if (shift >= 0 && shift < 128) {
        magnitude = k::WideUnsigned{significand} << static_cast<unsigned>(shift);
    } else if (shift < 0 && shift > -64) {
        magnitude = k::WideUnsigned{significand >> static_cast<unsigned>(-shift)};
    }
    const k::WideUnsigned signed_bits = truncated < 0 ? k::WideUnsigned{0} - magnitude : magnitude;
    const k::WideUnsigned modulus = k::WideUnsigned{1} << target.width;
    const k::WideUnsigned reduced = signed_bits & (modulus - 1);
    if (target.signedness == k::Signedness::Signed && (reduced >> (target.width - 1)) != 0) {
        return static_cast<k::Wide>(reduced) - static_cast<k::Wide>(modulus);
    }
    return static_cast<k::Wide>(reduced);
}

} // namespace cppl::testing::host_float
