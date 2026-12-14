// Test the production guard fragments (generated includes) with inert errors.
// This is a boundary/negative-control test, not a proof of the driver.
#include <cassert>
#include <cstdint>
#include <expected>
#include <limits>
#include <random>
struct CoreLimits {
    std::uint64_t max_normalization_steps;
};
enum class CoreErrorKind { NormalizationBudgetExhausted };
struct CoreError {};
std::unexpected<CoreError> fail(CoreErrorKind, const char*) {
    return std::unexpected(CoreError{});
}
struct Reader {
    CoreLimits limits_;
    std::uint64_t steps_;
#include "native_budget_spend.inc"
};
std::expected<void, CoreError> tick(CoreLimits limits, std::uint64_t& steps) {
#include "native_budget_tick.inc"
    return {};
}
int main() {
    using U = std::uint64_t;
    using W = unsigned __int128;
    constexpr U max = std::numeric_limits<U>::max();
    const auto test = [](U l, U u, U a) {
        Reader reader{{l}, u};
        const W sum = W{u} + W{a};
        const bool ok = sum <= W{l};
        assert(bool(reader.spend(a)) == ok);
        assert(reader.steps_ == (ok ? static_cast<U>(sum) : u));
        if (u <= l) {
            U steps = u;
            const bool tick_ok = u < l;
            assert(bool(tick({l}, steps)) == tick_ok);
            assert(steps == (tick_ok ? u + 1 : u));
        }
    };
    for (U l : {U{0}, U{1}, max - 1, max})
        for (U u : {U{0}, U{1}, max - 1, max})
            for (U a : {U{0}, U{1}, U{2}, max - 1, max})
                test(l, u, a);
    std::mt19937_64 random(0x4350504c);
    for (int i = 0; i < 8192; ++i)
        test(random(), random(), random());
}
