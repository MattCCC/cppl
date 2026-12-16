// Evaluation order, value categories and the types of expressions.
#include "prelude.hpp"

#include <algorithm>
#include <bit>
#include <compare>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <map>
#include <utility>

namespace cppl::kernel::probe {

namespace {

enum class Color : std::uint8_t { Red, Green, Blue };

struct Fields {
    std::uint32_t first = 7;
    std::uint32_t second = 11;

    friend bool operator==(const Fields&, const Fields&) = default;
};

struct Ordered {
    explicit Ordered(Log& log) : second(tap(log, 2, 5)), first(tap(log, 1, 3)) {}
    std::uint32_t first;
    std::uint32_t second;
};

std::uint32_t digits(std::uint32_t high, std::uint32_t low) {
    return high * 16U + low;
}

std::uint32_t defaulted(std::uint32_t value, std::uint32_t scale = 3U) {
    return value * scale;
}

std::uint32_t chosen(std::int32_t) {
    return 1;
}
std::uint32_t chosen(std::uint32_t) {
    return 2;
}
std::uint32_t chosen(const Fields&) {
    return 3;
}

} // namespace

Wide logical_short_circuit(Wide a, Wide b, Wide c) {
    Log log;
    const bool both =
        tap(log, 1, static_cast<std::uint32_t>(a)) != 0U && tap(log, 2, static_cast<std::uint32_t>(b)) != 0U;
    const bool either =
        tap(log, 3, static_cast<std::uint32_t>(b)) != 0U || tap(log, 4, static_cast<std::uint32_t>(c)) != 0U;
    note(log, both ? 5U : 6U);
    note(log, either ? 7U : 8U);
    return log.events;
}

Wide conditional_one_arm(Wide a, Wide b, Wide c) {
    Log log;
    const std::uint32_t value =
        a != 0 ? tap(log, 1, static_cast<std::uint32_t>(b)) : tap(log, 2, static_cast<std::uint32_t>(c));
    return log.events * 16 + static_cast<Wide>(value);
}

// The second and third operands are brought to one type first.
Wide conditional_common_type(Wide a, Wide b, Wide) {
    const auto narrow = static_cast<std::int32_t>(b);
    const auto wide = static_cast<std::uint32_t>(b);
    return static_cast<Wide>(a != 0 ? narrow : wide);
}

// The arm that is a literal has the type it has anywhere else.
Wide conditional_literal_arm(Wide a, Wide b, Wide) {
    return static_cast<Wide>(a != 0 ? 7U : static_cast<std::uint32_t>(b));
}

// An arm whose type is deduced from the library.
Wide conditional_deduced_arm(Wide a, Wide b, Wide) {
    std::map<std::uint32_t, std::uint32_t> table;
    const auto [entry, inserted] = table.emplace(1U, static_cast<std::uint32_t>(b));
    return static_cast<Wide>(a != 0 ? 7U : entry->second);
}

// An object and a value of its type: the result is a value, apart from the object.
Wide conditional_makes_value(Wide a, Wide b, Wide) {
    auto object = static_cast<std::uint32_t>(b);
    const std::uint32_t& chosen = a != 0 ? object : static_cast<std::uint32_t>(7);
    object = 9U;
    return static_cast<Wide>(chosen);
}

Wide assignment_order(Wide a, Wide, Wide) {
    Log log;
    std::uint32_t object = 0;
    place(log, 1, object) = tap(log, 2, static_cast<std::uint32_t>(a));
    return log.events * 16 + static_cast<Wide>(object);
}

Wide compound_assignment_order(Wide a, Wide b, Wide) {
    Log log;
    auto object = static_cast<std::uint32_t>(a);
    place(log, 1, object) += tap(log, 2, static_cast<std::uint32_t>(b));
    return log.events * 16 + static_cast<Wide>(object);
}

Wide shift_operand_order(Wide a, Wide b, Wide) {
    Log log;
    const std::uint32_t value = tap(log, 1, static_cast<std::uint32_t>(a))
                                << tap(log, 2, static_cast<std::uint32_t>(b));
    return log.events * 16 + static_cast<Wide>(value);
}

Wide additive_operand_order(Wide a, Wide b, Wide) {
    Log log;
    const std::uint32_t value = tap(log, 1, static_cast<std::uint32_t>(a)) + tap(log, 2, static_cast<std::uint32_t>(b));
    return log.events * 16 + static_cast<Wide>(value);
}

Wide argument_order(Wide a, Wide b, Wide) {
    Log log;
    const std::uint32_t value =
        digits(tap(log, 1, static_cast<std::uint32_t>(a)), tap(log, 2, static_cast<std::uint32_t>(b)));
    return log.events * 256 + static_cast<Wide>(value);
}

Wide braced_order(Wide a, Wide b, Wide) {
    Log log;
    const Fields fields{tap(log, 1, static_cast<std::uint32_t>(a)), tap(log, 2, static_cast<std::uint32_t>(b))};
    return (log.events * 16 + static_cast<Wide>(fields.first)) * 16 + static_cast<Wide>(fields.second);
}

// Members are initialized as declared, whatever the order of the initializers.
Wide member_initialization_order(Wide, Wide, Wide) {
    Log log;
    const Ordered object(log);
    return (log.events * 16 + static_cast<Wide>(object.first)) * 16 + static_cast<Wide>(object.second);
}

Wide default_member_initializer(Wide a, Wide, Wide) {
    const Fields partial{static_cast<std::uint32_t>(a)};
    const Fields whole;
    return static_cast<Wide>(partial.first * 256U + partial.second) * 65536 +
           static_cast<Wide>(whole.first * 256U + whole.second);
}

Wide default_argument(Wide a, Wide b, Wide) {
    const auto value = static_cast<std::uint32_t>(a);
    return static_cast<Wide>(defaulted(value)) * 4294967296LL +
           static_cast<Wide>(defaulted(value, static_cast<std::uint32_t>(b)));
}

Wide overload_resolution(Wide a, Wide, Wide) {
    const auto narrow = static_cast<std::int32_t>(a);
    const auto wide = static_cast<std::uint32_t>(a);
    const Fields fields;
    return static_cast<Wide>(chosen(narrow) * 256U + chosen(wide) * 16U + chosen(fields));
}

Wide defaulted_equality(Wide a, Wide b, Wide c) {
    const Fields left{static_cast<std::uint32_t>(a), static_cast<std::uint32_t>(b)};
    const Fields right{static_cast<std::uint32_t>(b), static_cast<std::uint32_t>(c)};
    return static_cast<Wide>(left == right) * 2 + static_cast<Wide>(left != right);
}

Wide enumeration_conversion(Wide a, Wide b, Wide) {
    const Color left = a == 0 ? Color::Red : Color::Blue;
    const Color right = b == 0 ? Color::Green : Color::Blue;
    return static_cast<Wide>(static_cast<std::uint8_t>(left)) * 4 +
           static_cast<Wide>(static_cast<std::uint8_t>(right)) * 16 + static_cast<Wide>(left == right);
}

Wide increment_and_decrement(Wide a, Wide b, Wide) {
    auto small = static_cast<std::uint8_t>(a);
    auto word = static_cast<std::int32_t>(b);
    ++small;
    --word;
    const std::int32_t after = --word;
    return static_cast<Wide>(small) * 4294967296LL * 16 + static_cast<Wide>(after);
}

Wide literal_types(Wide a, Wide, Wide) {
    switch (static_cast<std::uint32_t>(a)) {
        case 0U:
            return static_cast<Wide>(0 - 1);
        case 1U:
            return static_cast<Wide>(0U - 1U);
        case 2U:
            return static_cast<Wide>(0UL - 1UL);
        case 3U:
            return static_cast<Wide>(0xffffffffU + 1U);
        case 4U:
            return static_cast<Wide>(2147483647L + 1L);
        case 5U:
            return static_cast<Wide>('a');
        case 6U:
            return static_cast<Wide>(true);
        default:
            return static_cast<Wide>(1'000'000);
    }
}

Wide library_bit_width(Wide a, Wide, Wide) {
    const auto wide = static_cast<std::uint64_t>(a);
    const auto narrow = static_cast<std::uint32_t>(a);
    return static_cast<Wide>(std::bit_width(wide)) * 256 + static_cast<Wide>(std::bit_width(narrow));
}

Wide library_extrema(Wide a, Wide b, Wide) {
    const auto left = static_cast<std::int64_t>(a);
    const auto right = static_cast<std::int64_t>(b);
    const std::int64_t least = std::min(left, right);
    const std::int64_t greatest = std::max(left, right);
    return static_cast<Wide>(greatest) - static_cast<Wide>(least);
}

Wide library_limits(Wide a, Wide, Wide) {
    switch (static_cast<std::uint32_t>(a)) {
        case 0U:
            return static_cast<Wide>(std::numeric_limits<std::uint32_t>::max());
        case 1U:
            return static_cast<Wide>(std::numeric_limits<std::int64_t>::max());
        case 2U:
            return static_cast<Wide>(std::numeric_limits<std::uint64_t>::max());
        default:
            return static_cast<Wide>(std::numeric_limits<std::size_t>::max());
    }
}

Wide library_swap(Wide a, Wide b, Wide) {
    auto left = static_cast<std::uint32_t>(a);
    auto right = static_cast<std::uint32_t>(b);
    std::swap(left, right);
    return static_cast<Wide>(left) * 4294967296LL + static_cast<Wide>(right);
}

Wide three_way_comparison(Wide a, Wide b, Wide) {
    const std::strong_ordering order = static_cast<std::int64_t>(a) <=> static_cast<std::int64_t>(b);
    Wide result = 0;
    if (std::is_lt(order))
        result += 1;
    if (std::is_gt(order))
        result += 2;
    if (std::is_eq(order))
        result += 4;
    if (std::is_neq(order))
        result += 8;
    if (std::is_lteq(order))
        result += 16;
    if (order == std::strong_ordering::less)
        result += 32;
    return result;
}

// Decimal without a suffix, the first of int, long and long long it fits.
Wide wide_literal(Wide, Wide, Wide) {
    return static_cast<Wide>(4294967296 / 2);
}

} // namespace cppl::kernel::probe
