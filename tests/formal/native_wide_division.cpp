// Exercise the real divide/remainder source across both magnitude branches.
// This host-side oracle uses builtin division only on representable pairs.
#include "cppl/kernel/types.hpp"

#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>

using namespace cppl::kernel;

namespace {
constexpr Wide maximum = kUnboundedMagnitude;
constexpr Wide minimum = -maximum - 1;
std::uint64_t state = UINT64_C(0xb7e151628aed2a6b);
std::uint64_t next_word() {
    // Fixed seed; unsigned shifts and wrap are defined.
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state;
}
Wide next_value() {
    const auto high = next_word();
    const auto low = next_word();
    const Wide magnitude = static_cast<Wide>((WideUnsigned{high & UINT64_C(0x7fffffffffffffff)} << 64) | low);
    return (high >> 63) != 0 ? -magnitude : magnitude;
}
std::uint64_t checked = 0;
void check_pair(Wide n, Wide d) {
    if (d == 0 || (n == minimum && d == -1))
        return;
    assert(divide(n, d) == n / d);
    assert(remainder(n, d) == n % d);
    ++checked;
}
} // namespace
int main() {
    constexpr Wide p64 = Wide{1} << 64;
    constexpr std::array<Wide, 21> edges{minimum,
                                         minimum + 1,
                                         -(Wide{1} << 126),
                                         -p64 - 1,
                                         -p64,
                                         -p64 + 1,
                                         -3,
                                         -2,
                                         -1,
                                         0,
                                         1,
                                         2,
                                         3,
                                         p64 - 1,
                                         p64,
                                         p64 + 1,
                                         (Wide{1} << 126) - 1,
                                         Wide{1} << 126,
                                         (Wide{1} << 126) + 1,
                                         maximum - 1,
                                         maximum};
    for (Wide n : edges)
        for (Wide d : edges)
            check_pair(n, d);
    for (unsigned i = 0; i < 50000; ++i) {
        const Wide n = next_value();
        const Wide d = next_value();
        check_pair(n, d);
        check_pair(n, static_cast<Wide>(next_word()));
        check_pair(static_cast<Wide>(next_word()), d);
        check_pair(static_cast<Wide>(next_word()), static_cast<Wide>(next_word()));
    }
    std::cout << "wide division: " << checked << " quotient/remainder pairs\n";
}
