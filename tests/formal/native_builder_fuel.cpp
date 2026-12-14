// Exercise the exact production RAII guard, including the full fixed limit.
#include "cppl/kernel/builder_fuel.hpp"

#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <new>
#include <type_traits>

using cppl::kernel::detail::BuilderFuel;
static_assert(!std::is_copy_constructible_v<BuilderFuel>);
static_assert(!std::is_move_constructible_v<BuilderFuel>);
static_assert(!std::is_copy_constructible_v<BuilderFuel::Scope>);
static_assert(!std::is_move_constructible_v<BuilderFuel::Scope>);
static_assert(std::is_nothrow_destructible_v<BuilderFuel::Scope>);
static_assert(BuilderFuel::max_depth == 4096);

namespace {
std::uint64_t cases = 0;
struct Failure {};
// A real recursive chain with normal, rejected and exceptional leaves.
void descend(BuilderFuel& fuel, std::uint32_t expected, bool raise) {
    assert(fuel.remaining() == expected);
    BuilderFuel::Scope scope(fuel);
    assert(static_cast<bool>(scope) == (expected != 0));
    ++cases;
    if (!scope) {
        assert(fuel.remaining() == 0);
        if (raise)
            throw Failure{};
        return;
    }
    assert(fuel.remaining() == expected - 1);
    descend(fuel, expected - 1, raise);
    assert(fuel.remaining() == expected - 1);
}
void siblings(BuilderFuel& fuel, std::uint32_t depth, std::uint32_t width) {
    const auto before = fuel.remaining();
    BuilderFuel::Scope scope(fuel);
    ++cases;
    if (!scope) {
        assert(before == 0);
        return;
    }
    if (depth != 0) {
        for (std::uint32_t i = 0; i < width; ++i) {
            siblings(fuel, depth - 1, width);
            assert(fuel.remaining() == before - 1);
        }
    }
}
} // namespace
int main() {
    for (std::uint32_t n = 0; n <= 128; ++n) {
        BuilderFuel fuel(n);
        descend(fuel, n, false);
        assert(fuel.remaining() == n);
        try {
            descend(fuel, n, true);
            assert(false);
        } catch (const Failure&) {
        }
        assert(fuel.remaining() == n);
        siblings(fuel, 5, 4);
        assert(fuel.remaining() == n);
    }
    BuilderFuel full;
    descend(full, BuilderFuel::max_depth, false);
    assert(full.remaining() == BuilderFuel::max_depth);
    try {
        descend(full, BuilderFuel::max_depth, true);
        assert(false);
    } catch (const Failure&) {
    }
    assert(full.remaining() == BuilderFuel::max_depth);
    BuilderFuel high(std::numeric_limits<std::uint32_t>::max());
    for (int i = 0; i < 100000; ++i) {
        BuilderFuel::Scope first(high);
        assert(first && high.remaining() == std::numeric_limits<std::uint32_t>::max() - 1);
        try {
            BuilderFuel::Scope second(high);
            assert(second && high.remaining() == std::numeric_limits<std::uint32_t>::max() - 2);
            throw std::bad_alloc{};
        } catch (const std::bad_alloc&) {
        }
        assert(high.remaining() == std::numeric_limits<std::uint32_t>::max() - 1);
        ++cases;
    }
    assert(high.remaining() == std::numeric_limits<std::uint32_t>::max());
    std::cout << cases << " actual BuilderFuel scope checks passed\n";
}
