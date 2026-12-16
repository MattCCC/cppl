// Statements: selection, iteration, jumps, scopes, lambdas and references.
#include "prelude.hpp"

#include <cstddef>
#include <cstdint>
#include <span>
#include <utility>
#include <vector>

namespace cppl::kernel::probe {

namespace {

struct Pair {
    std::uint32_t left = 1;
    std::uint32_t right = 2;
};

std::uint32_t early(Log& log, std::uint32_t limit) {
    for (std::uint32_t i = 0; i < 8U; ++i) {
        note(log, i);
        if (i == limit)
            return i + 1U;
    }
    return 0;
}

const std::uint32_t& greater(const std::uint32_t& left, const std::uint32_t& right) {
    return left < right ? right : left;
}

} // namespace

Wide switch_groups(Wide a, Wide, Wide) {
    Log log;
    switch (static_cast<std::uint32_t>(a)) {
        case 0U:
            note(log, 1);
        case 1U:
            note(log, 2);
            break;
        case 2U:
        case 3U:
            note(log, 3);
            break;
        default:
            note(log, 4);
        case 5U:
            note(log, 5);
    }
    note(log, 6);
    return log.events;
}

Wide loop_jumps(Wide a, Wide b, Wide c) {
    Log log;
    for (std::uint32_t i = 0; i < a; ++i) {
        if (i == b)
            continue;
        if (i == c)
            break;
        note(log, i);
    }
    note(log, 15);
    return log.events;
}

Wide nested_loop_jumps(Wide a, Wide b, Wide) {
    Log log;
    std::uint32_t outer = 0;
    while (outer < 3U) {
        ++outer;
        for (std::uint32_t inner = 0; inner < 3U; ++inner) {
            if (inner == a)
                break;
            if (outer == b)
                continue;
            note(log, outer * 4U + inner);
        }
    }
    return log.events;
}

// A break leaves the switch, a continue the loop around it.
Wide switch_inside_loop(Wide a, Wide, Wide) {
    Log log;
    for (std::uint32_t i = 0; i < 4U; ++i) {
        switch ((i + static_cast<std::uint32_t>(a)) % 3U) {
            case 0U:
                continue;
            case 1U:
                break;
            default:
                note(log, 7);
        }
        note(log, i);
    }
    return log.events;
}

Wide return_from_loop(Wide a, Wide, Wide) {
    Log log;
    const std::uint32_t value = early(log, static_cast<std::uint32_t>(a));
    return log.events * 16 + static_cast<Wide>(value);
}

Wide condition_declaration(Wide a, Wide b, Wide) {
    Log log;
    if (const std::uint32_t value = static_cast<std::uint32_t>(a); value > 2U)
        note(log, value);
    else if (b != 0)
        note(log, 1);
    else
        note(log, 2);
    return log.events;
}

Wide shadowed_names(Wide a, Wide, Wide) {
    auto value = static_cast<std::uint32_t>(a);
    Wide result = 0;
    {
        const std::uint32_t outer = value;
        std::uint32_t value = 5;
        value += outer;
        result = static_cast<Wide>(value);
    }
    value += 1U;
    return result * 256 + static_cast<Wide>(value);
}

Wide reference_aliasing(Wide a, Wide b, Wide) {
    auto left = static_cast<std::uint32_t>(a);
    std::uint32_t right = left;
    std::uint32_t& alias = b != 0 ? left : right;
    alias = 9;
    const std::uint32_t& most = greater(left, right);
    alias = 12;
    return static_cast<Wide>(left * 65536U + right * 256U + most);
}

Wide pointer_aliasing(Wide a, Wide b, Wide) {
    auto object = static_cast<std::uint32_t>(a);
    std::uint32_t other = 1;
    std::uint32_t* pointer = b == 0 ? nullptr : &object;
    if (pointer == nullptr)
        pointer = &other;
    *pointer += 4U;
    return static_cast<Wide>(object) * 65536 + static_cast<Wide>(other);
}

Wide null_dereference(Wide a, Wide b, Wide) {
    const auto object = static_cast<std::uint32_t>(a);
    const std::uint32_t* pointer = b == 0 ? nullptr : &object;
    return static_cast<Wide>(*pointer);
}

Wide structured_binding(Wide a, Wide b, Wide) {
    Pair pair{static_cast<std::uint32_t>(a), static_cast<std::uint32_t>(b)};
    auto [copied, untouched] = pair;
    copied += 1U;
    auto& [bound, other] = pair;
    bound += 2U;
    return static_cast<Wide>(copied * 4096U + untouched * 256U + pair.left * 16U + other);
}

Wide lambda_captures(Wide a, Wide b, Wide) {
    auto total = static_cast<std::uint32_t>(a);
    const auto add = [&](std::uint32_t amount) -> std::uint32_t {
        total += amount;
        return total;
    };
    const std::uint32_t first = add(static_cast<std::uint32_t>(b));
    const std::uint32_t second = add(1U);
    return static_cast<Wide>(first * 65536U + second * 256U + total);
}

Wide recursive_lambda(Wide a, Wide, Wide) {
    const auto factorial = [&](auto&& self, std::uint32_t n) -> std::uint64_t {
        if (n == 0U)
            return 1;
        return static_cast<std::uint64_t>(n) * self(self, n - 1U);
    };
    return static_cast<Wide>(factorial(factorial, static_cast<std::uint32_t>(a)));
}

Wide range_over_vector(Wide a, Wide b, Wide) {
    std::vector<std::uint32_t> items;
    for (std::uint32_t i = 0; i < a; ++i)
        items.push_back(i + 1U);
    for (auto& item : items)
        item += static_cast<std::uint32_t>(b);
    Log log;
    for (const std::uint32_t item : items) {
        if (item == 5U)
            continue;
        note(log, item);
    }
    return log.events;
}

Wide range_over_span(Wide a, Wide b, Wide) {
    std::vector<std::uint32_t> items;
    for (std::uint32_t i = 0; i < a; ++i)
        items.push_back(i + static_cast<std::uint32_t>(b));
    const std::span<const std::uint32_t> view = items;
    Log log;
    for (const std::uint32_t item : view)
        note(log, item);
    note(log, static_cast<std::uint32_t>(view.size()));
    return log.events;
}

} // namespace cppl::kernel::probe
