// The kernel's float evaluation against the host's IEEE 754 hardware (RFC
// 0030): binary64 as double and binary32 as float, rounding to nearest even.
// Operands are drawn toward the edges where rounding is hard: subnormals, the
// largest binades, ties, and operands close enough to cancel. Every primitive
// must give the host's result, a NaN being the one NaN, and none may leave its
// proven bound. The predicates and a share of the arithmetic go through
// normalization, so the fold is compared as well as the evaluation.

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/host_float.hpp"
#include "cppl/testing/parallel.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <random>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

namespace k = cppl::kernel;
namespace fl = cppl::kernel::floating;
namespace host = cppl::testing::host_float;

constexpr k::IntType kBit{1, k::Signedness::Unsigned};

struct Layout {
    unsigned width;
    unsigned fraction;
    std::uint64_t top;
    std::uint64_t bias;
};

Layout layout(k::FloatFormat f) {
    return f == k::FloatFormat::Binary32 ? Layout{32, 23, 0xFF, 127} : Layout{64, 52, 0x7FF, 1023};
}

class Operands {
  public:
    explicit Operands(std::uint64_t seed) : random_(seed) {}

    std::uint64_t below(std::uint64_t bound) {
        return random_() % bound;
    }

    // An encoding drawn toward the edges, canonical: a NaN is the one NaN.
    std::uint64_t draw(k::FloatFormat f) {
        const Layout l = layout(f);
        std::uint64_t exponent = 0;
        switch (below(8)) {
            case 0:
                exponent = 0;
                break;
            case 1:
                exponent = l.top;
                break;
            case 2:
                exponent = l.top - 1 - below(4);
                break;
            case 3:
                exponent = 1 + below(4);
                break;
            case 4:
                exponent = l.bias - 4 + below(9);
                break;
            default:
                exponent = below(l.top + 1);
                break;
        }
        return compose(f, below(2), exponent, mantissa(l));
    }

    // An encoding within a few binades of `x`, of either sign, so that adding
    // or subtracting the two cancels.
    std::uint64_t near(k::FloatFormat f, std::uint64_t x) {
        const Layout l = layout(f);
        const auto exponent = static_cast<std::int64_t>((x >> l.fraction) & l.top);
        const std::int64_t moved = exponent + static_cast<std::int64_t>(below(7)) - 3;
        const std::uint64_t clamped = moved < 0 ? 0 : std::min(static_cast<std::uint64_t>(moved), l.top - 1);
        const std::uint64_t mask = (std::uint64_t{1} << l.fraction) - 1;
        const std::uint64_t fraction =
            below(2) == 0 ? (x & mask) ^ (std::uint64_t{1} << below(l.fraction)) : mantissa(l);
        return compose(f, below(2), clamped, fraction);
    }

    // An integer of up to 128 bits, of either sign, often near a power of two.
    k::Wide integer() {
        const auto bits = static_cast<unsigned>(below(127));
        auto magnitude = (k::WideUnsigned{random_()} << 64U) | random_();
        magnitude = bits == 0 ? 0 : magnitude >> (128 - bits);
        if (below(3) == 0) {
            magnitude = (k::WideUnsigned{1} << bits) + below(5) - 2;
        }
        const auto value = static_cast<k::Wide>(magnitude & ((k::WideUnsigned{1} << 127U) - 1));
        return below(2) == 0 ? value : -value;
    }

  private:
    std::uint64_t mantissa(const Layout& l) {
        const std::uint64_t mask = (std::uint64_t{1} << l.fraction) - 1;
        switch (below(5)) {
            case 0:
                return 0;
            case 1:
                return mask;
            case 2:
                return (std::uint64_t{1} << below(l.fraction)) | below(4);
            case 3:
                return mask ^ below(8);
            default:
                return random_() & mask;
        }
    }

    static std::uint64_t compose(k::FloatFormat f, std::uint64_t sign, std::uint64_t exponent, std::uint64_t fraction) {
        const Layout l = layout(f);
        if (exponent == l.top && fraction != 0) {
            return host::nan_bits(f);
        }
        return (sign << (l.width - 1)) | (exponent << l.fraction) | fraction;
    }

    std::mt19937_64 random_;
};

std::string hex(std::uint64_t bits) {
    constexpr std::string_view kDigits = "0123456789abcdef";
    std::string text = "0x";
    for (int shift = 60; shift >= 0; shift -= 4) {
        text += kDigits[(bits >> static_cast<unsigned>(shift)) & 0xFU];
    }
    return text;
}

[[noreturn]] void mismatch(const std::string& what) {
    ::cppl::testing::fail(__FILE__, __LINE__, "the kernel disagrees with the host: " + what);
}

const char* name(k::FloatFormat f) {
    return f == k::FloatFormat::Binary32 ? "binary32" : "binary64";
}

std::optional<std::uint64_t> evaluate(k::FloatOp op, k::FloatFormat f, std::uint64_t x, std::uint64_t y) {
    switch (op) {
        case k::FloatOp::FAdd:
            return fl::kadd(f, x, y);
        case k::FloatOp::FSub:
            return fl::ksub(f, x, y);
        case k::FloatOp::FMul:
            return fl::kmul(f, x, y);
        case k::FloatOp::FDiv:
            return fl::kdiv(f, x, y);
        default:
            return fl::kneg(f, x);
    }
}

// `op` on literals, normalized: the folded literal, or nothing.
std::optional<k::Term> folded(k::FloatOp op, k::FloatFormat f, std::uint64_t x, std::uint64_t y) {
    std::vector<k::Term> operands{k::Term::float_literal(f, x)};
    if (k::arity(op) == 2) {
        operands.push_back(k::Term::float_literal(f, y));
    }
    const auto normal = k::normalize({}, k::Term::float_primitive(op, k::Type::floating(f), std::move(operands)), {});
    return normal ? std::optional<k::Term>{*normal} : std::nullopt;
}

constexpr std::array kArithmetic{k::FloatOp::FAdd, k::FloatOp::FSub, k::FloatOp::FMul, k::FloatOp::FDiv,
                                 k::FloatOp::FNeg};
constexpr std::array kPredicates{k::FloatOp::FEq,   k::FloatOp::FLt,   k::FloatOp::FLe,      k::FloatOp::FUnord,
                                 k::FloatOp::IsNan, k::FloatOp::IsInf, k::FloatOp::IsFinite, k::FloatOp::Signbit};
constexpr std::array kTargets{k::IntType{1, k::Signedness::Unsigned},  k::IntType{8, k::Signedness::Unsigned},
                              k::IntType{16, k::Signedness::Signed},   k::IntType{32, k::Signedness::Signed},
                              k::IntType{32, k::Signedness::Unsigned}, k::IntType{64, k::Signedness::Signed},
                              k::IntType{64, k::Signedness::Unsigned}};

void compare_format(k::FloatFormat f, std::uint64_t seed, std::size_t samples) {
    // Keep the original PRNG stream and normalization indices independent of
    // worker count. Only the pure comparisons run concurrently.
    struct Sample {
        std::uint64_t x, y;
        k::Wide integer;
    };
    std::vector<Sample> inputs;
    inputs.reserve(samples);
    Operands draw(seed);
    const k::FloatFormat other = f == k::FloatFormat::Binary32 ? k::FloatFormat::Binary64 : k::FloatFormat::Binary32;
    for (std::size_t sample = 0; sample < samples; ++sample) {
        const std::uint64_t x = draw.draw(f);
        const std::uint64_t y = draw.below(3) == 0 ? draw.near(f, x) : draw.draw(f);
        inputs.push_back({x, y, draw.integer()});
    }
    ::cppl::testing::for_each_index(inputs.size(), [f, other, &inputs](std::size_t sample) {
        const auto [x, y, n] = inputs.at(sample);
        const auto at = [f, x, y] {
            return std::string(name(f)) + " " + hex(x) + " " + hex(y);
        };
        const bool through_normalization = sample % 8 == 0;
        for (const k::FloatOp op : kArithmetic) {
            const std::uint64_t expected = host::apply(op, f, x, y);
            const std::optional<std::uint64_t> computed = evaluate(op, f, x, y);
            if (!computed || *computed != expected)
                mismatch(k::describe(op) + " " + at() + ": host " + hex(expected) +
                         (computed ? ", kernel " + hex(*computed) : ", kernel left its bound"));
            if (through_normalization) {
                const std::optional<k::Term> normal = folded(op, f, x, y);
                if (!normal || *normal != k::Term::float_literal(f, expected))
                    mismatch(k::describe(op) + " folded " + at());
            }
        }
        for (const k::FloatOp op : kPredicates) {
            const bool expected = host::predicate(op, f, x, y);
            const std::optional<k::Term> normal = folded(op, f, x, y);
            if (!normal || *normal != k::Term::literal(kBit, expected ? 1 : 0))
                mismatch(k::describe(op) + " " + at());
        }
        const std::optional<std::uint64_t> converted = fl::kconvert(f, other, x);
        if (!converted || *converted != host::convert(f, other, x))
            mismatch(std::string("fconvert ") + at());
        const std::optional<std::uint64_t> integral = fl::kof_int(f, n);
        if (!integral || *integral != host::of_int(f, n))
            mismatch(std::string("fof_int ") + name(f) + " of " + hex(static_cast<std::uint64_t>(n)) + "...");
        for (const k::IntType& target : kTargets) {
            const std::optional<k::Wide> truncated = fl::ktrunc_wrap(f, x, target);
            if (!truncated || *truncated != host::trunc_wrap(f, x, target))
                mismatch("ftrunc to " + k::describe(k::Type{target}) + " " + at());
        }
    });
}

} // namespace

CPPL_TEST(binary64_evaluation_agrees_with_the_host) {
    compare_format(k::FloatFormat::Binary64, 64, 150000);
}

CPPL_TEST(binary32_evaluation_agrees_with_the_host) {
    compare_format(k::FloatFormat::Binary32, 32, 150000);
}

// Every binary32 operand pair whose fields are all at an edge: the zeros, the
// least and greatest subnormals and normals, one, the infinities and NaN.
CPPL_TEST(binary32_edges_agree_with_the_host_exhaustively) {
    constexpr std::array<std::uint64_t, 10> magnitudes{0x0,        0x1,        0x7FFFFF,   0x800000,   0x3F800000,
                                                       0x3F800001, 0x7F7FFFFF, 0x7F800000, 0x7FC00000, 0x4B000001};
    for (const std::uint64_t a : magnitudes) {
        for (const std::uint64_t b : magnitudes) {
            for (const std::uint64_t signs : {0U, 1U, 2U, 3U}) {
                const std::uint64_t x = a == 0x7FC00000 ? a : a | ((signs & 1U) << 31U);
                const std::uint64_t y = b == 0x7FC00000 ? b : b | ((signs >> 1U) << 31U);
                for (const k::FloatOp op : kArithmetic) {
                    const std::optional<std::uint64_t> computed = evaluate(op, k::FloatFormat::Binary32, x, y);
                    if (!computed || *computed != host::apply(op, k::FloatFormat::Binary32, x, y))
                        mismatch(k::describe(op) + " binary32 " + hex(x) + " " + hex(y));
                }
            }
        }
    }
}
