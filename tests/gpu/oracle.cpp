#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/host_float.hpp"
#include "gpu.hpp"

#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <stdexcept>

namespace gpu {
namespace {
namespace k = cppl::kernel;
namespace host = cppl::testing::host_float;
using Wide = k::Wide;
using Bits = k::WideUnsigned;

// Counter-based draws let one case be replayed without walking earlier batches.
Word draw(Word x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

Input wide_pair(Wide n, Wide d) {
    const auto a = static_cast<Bits>(n);
    const auto b = static_cast<Bits>(d);
    return {static_cast<Word>(a), static_cast<Word>(a >> 64), static_cast<Word>(b), static_cast<Word>(b >> 64)};
}
Wide join(Word lo, Word hi) {
    return std::bit_cast<Wide>((Bits{hi} << 64) | lo);
}

Input wide_inputs(Index id, Input random) {
    constexpr Wide p = Wide{1} << 64, q = Wide{1} << 126;
    constexpr Wide max = k::kUnboundedMagnitude, min = -max - 1;
    // Exactly the edge product in formal/native_wide_division.cpp, including
    // invalid native pairs, for which the result is an explicit invalid flag.
    constexpr std::array<Wide, 21> edges{min, min + 1, -q,    -p - 1, -p,    -p + 1, -3, -2,    -1,      0,  1,
                                         2,   3,       p - 1, p,      p + 1, q - 1,  q,  q + 1, max - 1, max};
    if (id < edges.size() * edges.size())
        return wide_pair(edges[id / edges.size()], edges[id % edges.size()]);
    if ((id & 1u) != 0)
        random[1] = 0;
    if ((id & 2u) != 0)
        random[3] = 0;
    return random;
}

Input machine_inputs(Index id, Word a, Word b) {
    if (id < 131072)
        return {id & 255u, (id >> 8) & 255u, 8, id >> 16};
    id -= 131072;
    const unsigned width = 8u << ((id / 2) % 4);
    const Word sign = Word{1} << (width - 1);
    const Word mask = sign + (sign - 1);
    const Word is_signed = id & 1u;
    const Word low = is_signed ? sign : 0;
    const Word high = is_signed ? sign - 1 : mask;
    const std::array<Word, 15> edges{low, low + 1, high,     high - 1, 0,        1,    2,       3,
                                     7,   mask,    mask - 1, mask - 2, mask - 6, sign, sign - 1};
    const Index pair = id / 8;
    if (pair < edges.size() * edges.size()) {
        a = edges[pair / edges.size()];
        b = edges[pair % edges.size()];
    } else if ((pair & 1u) != 0) {
        b = b % 33 - 16;
    }
    return {a & mask, b & mask, width, is_signed};
}

Input floating_inputs(Index id, bool small, Input random) {
    const unsigned f = small ? 23 : 52;
    const Word sign = Word{1} << (small ? 31 : 63);
    const Word bias = small ? 127 : 1023;
    const Word top = 2 * bias + 1;
    const Word unit = Word{1} << f;
    const Word inf = top * unit;
    const Word nan = inf + unit / 2;
    const std::array<Word, 10> edges{
        0, 1, unit - 1, unit, bias * unit, bias * unit + 1, inf - 1, inf, nan, (bias + f) * unit + 1};
    if (id < 400) {
        random[0] = edges[id / 40] | ((id & 1u) * sign);
        random[1] = edges[(id / 4) % 10] | (((id >> 1) & 1u) * sign);
    } else {
        // Bias toward cancellation, subnormals, ties, NaNs and exponent extremes.
        const std::array<Word, 8> exponents{0, 1, top - 1, top, bias, bias - f - 1, bias + f, 2};
        for (std::size_t i = 0; i < 2; ++i) {
            Word& x = random[i];
            x &= sign + (sign - 1);
            if ((id & 4u) != 0)
                x = (x & (sign | (unit - 1))) | (exponents[draw(x) % 8] * unit);
            if ((id & 8u) != 0)
                x &= ~(unit - 1);
        }
        if (id % 3 == 0)
            random[1] = random[0] ^ (Word{1} << (random[1] % f)) ^ sign;
        if (id % 5 == 0)
            random[3] = 0;
    }
    for (std::size_t i = 0; i < 2; ++i)
        if ((random[i] & (sign - 1)) > inf)
            random[i] = nan;
    return random;
}

Result machine_reference(Input input) {
    const auto [x, y, width, signedness] = input;
    const Wide modulus = Wide{1} << width;
    const Wide low = signedness ? -modulus / 2 : 0;
    const Wide high = modulus + low - 1;
    const Wide a = x > high ? x - modulus : x;
    const Wide b = y > high ? y - modulus : y;
    const auto residue = [mask = static_cast<Word>(modulus - 1)](Wide value) {
        return static_cast<Word>(value) & mask;
    };
    const auto fits = [low, high](Wide value) {
        return value >= low && value <= high;
    };
    Wide product = 0;
    const bool ok = !__builtin_mul_overflow(a, b, &product) && fits(product);
    return {residue(a + b),
            residue(a - b),
            residue(product),
            fits(a + b),
            fits(a - b),
            ok,
            b == 0 ? 0 : residue(a / b),
            b == 0 ? x : residue(a % b),
            a < b};
}

Result float_reference(bool small, Input input) {
    using enum k::FloatOp;
    using enum k::FloatFormat;
    const auto f = small ? Binary32 : Binary64;
    const auto [x, y, lo, hi] = input;
    constexpr std::array ops{FEq, FLt, FLe, FUnord, IsNan, IsInf, IsFinite, Signbit};
    Word predicates = 0;
    for (std::size_t i = 0; i < ops.size(); ++i)
        if (host::predicate(ops[i], f, x, y))
            predicates |= Word{1} << i;
    const auto trunc = host::trunc_wrap(f, x, {64, k::Signedness::Unsigned});
    return {host::apply(FAdd, f, x, y),   host::apply(FSub, f, x, y),
            host::apply(FMul, f, x, y),   host::apply(FDiv, f, x, y),
            host::apply(FNeg, f, x, y),   predicates,
            static_cast<Word>(trunc),     host::convert(f, small ? Binary64 : Binary32, x),
            host::of_int(f, join(lo, hi))};
}
} // namespace

Input generate(Kind kind, Index id, Word seed) {
    Word base = seed ^ (Word{static_cast<Index>(kind)} << 48) ^ (Word{id} << 2);
    Input r{draw(base), draw(base + 1), draw(base + 2), draw(base + 3)};
    switch (kind) {
        case Kind::machine:
            return machine_inputs(id, r[0], r[1]);
        case Kind::wide:
            return wide_inputs(id, r);
        case Kind::binary32:
        case Kind::binary64:
            return floating_inputs(id, kind == Kind::binary32, r);
        case Kind::ring:
            return {id & 15u, (id >> 4) & 15u, (id >> 8) & 15u, (id >> 12) & 15u};
        case Kind::certificate:
            if (id < 65536)
                return {id & 31u, (id >> 5) & 31u, (id >> 10) & 7u, (id >> 13) & 7u};
            return {r[0] & 255, r[1] & 255, r[2] & 255, r[3] & 255};
    }
    throw std::logic_error("unknown generator");
}

Result oracle(Kind kind, Input input) {
    const auto [a, b, c, d] = input;
    switch (kind) {
        case Kind::machine:
            return machine_reference(input);
        case Kind::binary32:
        case Kind::binary64:
            return float_reference(kind == Kind::binary32, input);
        case Kind::wide: {
            const Wide n = join(a, b), divisor = join(c, d);
            if (divisor == 0 || (n == -k::kUnboundedMagnitude - 1 && divisor == -1))
                return {};
            const auto [ql, qh, rl, rh] = wide_pair(n / divisor, n % divisor);
            return {ql, qh, rl, rh, 1};
        }
        case Kind::ring: {
            // Evaluate the predicate just once per possible bound value,
            // then rotate each row as the environment changes.
            unsigned row = 0;
            for (unsigned z = 0; z < 16; ++z)
                if (((z + b) * (z + 16 - c)) % 16 < d)
                    row |= 1u << z;
            Result result{};
            for (unsigned y = 0; y < 16; ++y) {
                const auto bits = std::rotr(static_cast<std::uint16_t>(row), static_cast<int>(a * y));
                result[y / 4] |= Word{bits} << (16 * (y % 4));
            }
            return result;
        }
        case Kind::certificate:
            return {c - d, b * d - a * c, c != 0 && c == d && b > a, b > a ? 0 : a - b + 1};
    }
    throw std::logic_error("unknown oracle");
}
} // namespace gpu
