// The kernel's own primitives by what their headers promise: the integer
// model of KERNEL.md 3, the substitution of KERNEL.md 5 and the storage
// contracts of frame_buffer.hpp, ordered_table.hpp and builder_fuel.hpp.
#include "integer.hpp"
#include "rows.hpp"
#include "scripts.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace semantics::reference {

namespace {

const Integer wide_least = -Integer::power_of_two(127);
const Integer wide_greatest = Integer::power_of_two(127) - 1;
const Integer index_limit = Integer::power_of_two(32) - 1;

Integer as_wide(const Integer& value) {
    const Integer bits = value.modulo_power(128);
    return bits > wide_greatest ? bits - Integer::power_of_two(128) : bits;
}

void division(Rows& rows, Tier tier, const Integer& a, const Integer& b) {
    if (b.zero())
        return;
    // The one quotient out of range is the modular one, as for every other
    // operation of the kernel that returns.
    rows.state(tier, "kernel_divide", {a, b}, {Outcome::value(as_wide(a.quotient(b)))});
    rows.state(tier, "kernel_remainder", {a, b}, {Outcome::value(a.rest(b))});
}

void divisions(Rows& rows, Random& random, std::int64_t samples) {
    const Integer word = Integer::power_of_two(64);
    const std::vector<Integer> operands{wide_least, wide_least + 1, -word - 1, -word,    -7,           -2, -1, 0, 1, 2,
                                        7,          word - 1,       word,      word + 1, wide_greatest};
    for (const Integer& a : operands)
        for (const Integer& b : operands)
            division(rows, Tier::Formal, a, b);
    for (const std::int64_t a : {-1, 0, 1})
        for (const char* const probe : {"kernel_divide", "kernel_remainder"})
            rows.state(probe, {a, 0}, Outcome::undefined());
    const auto arbitrary = [&] {
        Integer bits;
        for (int i = 0; i < 3; ++i)
            bits = bits * Integer::power_of_two(48) + static_cast<std::int64_t>(random.next() >> 16U);
        bits = bits.modulo_power(static_cast<std::size_t>(random.below(127)) + 1);
        return random.below(2) == 0 ? bits : -bits;
    };
    for (std::int64_t i = 0; i < samples * 1000; ++i) {
        const Integer a = arbitrary();
        division(rows, Tier::Host, a, arbitrary());
    }
}

void integer_types(Rows& rows) {
    for (std::int64_t width = 0; width < 67; ++width)
        for (std::int64_t is_unsigned = 0; is_unsigned < 2; ++is_unsigned) {
            const Integer code = 2 * width + is_unsigned;
            const bool machine = width >= 1 && width <= 64;
            const bool unbounded = width == 0 && is_unsigned == 0;
            const bool formal = width < 3 || width == 8 || width == 32 || width > 62;
            const Tier tier = formal ? Tier::Formal : Tier::Host;
            Integer least;
            Integer greatest;
            Integer modulus = 1;
            if (machine) {
                const auto bits = static_cast<std::size_t>(width);
                modulus = Integer::power_of_two(bits);
                least = is_unsigned == 1 ? Integer(0) : -Integer::power_of_two(bits - 1);
                greatest = least + modulus - 1;
            }
            const auto state = [&](const char* probe, const std::vector<Integer>& arguments, const Integer& value) {
                rows.state(tier, probe, arguments, {Outcome::value(value)});
            };
            state("kernel_type_classes", {code}, (machine ? 5 : 0) + (unbounded ? 3 : 0));
            state("kernel_minimum", {code}, least);
            state("kernel_maximum", {code}, greatest);
            for (const Integer& value : {wide_least, -wide_greatest, least - 1, least, Integer(-1), Integer(1),
                                         greatest, greatest + 1, modulus, wide_greatest}) {
                const bool holds = machine ? !(value < least) && !(value > greatest) : unbounded && value != wide_least;
                state("kernel_representable", {code, value}, holds ? 1 : 0);
                Integer wrapped;
                if (unbounded) {
                    wrapped = value;
                } else if (machine) {
                    wrapped = value.modulo_power(static_cast<std::size_t>(width));
                    if (wrapped > greatest)
                        wrapped = wrapped - modulus;
                }
                state("kernel_wrap", {code, value}, wrapped);
            }
        }
    for (const Integer& value : {wide_least, Integer(-10), Integer(-9), Integer(-1), Integer(0), Integer(1), Integer(9),
                                 Integer(10), Integer(1234567890), Integer::power_of_two(64), wide_greatest}) {
        const std::string text = value.text();
        // FNV-1a of the characters.
        std::uint64_t folded = 14695981039346656037U;
        for (const char character : text)
            folded = (folded ^ static_cast<std::uint64_t>(character)) * 1099511628211U;
        const Integer high = static_cast<std::int64_t>(folded >> 32U);
        const Integer low = static_cast<std::int64_t>(folded & 0xffffffffU);
        rows.value("kernel_decimal", {value},
                   Integer(static_cast<std::int64_t>(text.size())) * Integer::power_of_two(64) +
                       high * Integer::power_of_two(32) + low);
    }
}

Outcome index_outcome(const Integer& index) {
    return index > index_limit ? Outcome::raised("substitution") : Outcome::value(index);
}

void substitution(Rows& rows) {
    const std::vector<Integer> edges{0, 1, 2, index_limit - 1, index_limit};
    for (const Integer& a : edges)
        for (const Integer& b : edges)
            for (const Integer& c : edges) {
                // a variable, b amount, c cutoff: raised when free at c.
                rows.state("shift_variable", {a, b, c}, index_outcome(a < c ? a : a + b));
                // Under a binder it is free from c + 1 on, which must exist. The
                // header says when it may throw, not that a shift by nothing does.
                std::vector<Outcome> under{c == index_limit ? Outcome::raised("substitution")
                                                            : index_outcome(a < c + 1 ? a : a + b)};
                if (c == index_limit && b.zero())
                    under.push_back(Outcome::value(a));
                rows.state(Tier::Formal, "shift_under_binder", {a, b, c}, under);
                // a variable, b argument, c depth: below the binder it stays,
                // the binder's own is the argument raised by the depth, and
                // above it closes the gap.
                rows.state("instantiate_variable", {a, b, c}, index_outcome(a < c ? a : a == c ? b + c : a - 1));
            }
}

void publication(Rows& rows) {
    for (const std::int64_t a : {0, 1, 255, 256})
        for (const std::int64_t b : {0, 1, 255, 256})
            // An 8-bit literal of 256 is no term, even against itself.
            rows.value("published_proposition", {a, b}, a == b && a < 256 ? 1 : 2);
    for (const std::int64_t a : {1, 2})
        for (const std::int64_t b : {1, 2})
            rows.value("admitted_definitions", {a, b}, a == b ? 64 + 1 : 64 + 32 + 2);
    constexpr std::int64_t malformed_proposition = 0;
    constexpr std::int64_t core_failure = 4;
    constexpr std::int64_t accepted = 100;
    const std::int64_t budget = 1 << 20;
    for (const std::int64_t steps : {std::int64_t{0}, budget}) {
        rows.value("refused_resources", {0, steps}, malformed_proposition);
        for (const std::int64_t depth : {2, 512})
            rows.value("refused_resources", {depth, steps}, steps == 0 ? core_failure : accepted);
        rows.value("refused_resources", {index_limit, steps}, core_failure);
    }
}

Outcome frame_history(const std::vector<std::int64_t>& operations) {
    Sequence frames;
    std::int64_t i = 0;
    for (const std::int64_t operation : operations) {
        if ((operation == 1 || operation == 4) && frames.empty())
            return Outcome::raised("other");
        if (operation == 0)
            frames.append(i + 1);
        else if (operation == 1)
            frames.remove_last();
        else if (operation == 2)
            frames.remove_all();
        else if (operation == 4)
            frames.append(frames.at(0));
        ++i;
    }
    return Outcome::value(frames.digest());
}

Outcome table_history(const std::vector<std::int64_t>& operations) {
    std::array<std::int64_t, 5> table{};
    Integer result = 1;
    std::int64_t i = 0;
    for (const std::int64_t operation : operations) {
        std::int64_t& value = table.at(static_cast<std::size_t>(operation % 5));
        if (operation < 5) {
            const bool present = value != 0;
            result = result * 16 + (present ? value : 0);
            value = (present ? value : i + 1) + 1;
        } else {
            value = 0;
        }
        ++i;
    }
    for (std::size_t key = 0; key < table.size(); ++key)
        if (table[key] != 0)
            result = result * 64 + (static_cast<std::int64_t>(key) * 8 + table[key]);
    return Outcome::value(result);
}

void storage_contracts(Rows& rows, Random& random, std::int64_t samples) {
    enumerate(rows, "frame_script", 5, 4, 6, 16, random, samples * 100, std::nullopt, frame_history);
    enumerate(rows, "table_script", 10, 2, 4, 7, random, samples * 100, std::nullopt, table_history);
    for (std::int64_t size = 0; size < 4; ++size)
        for (std::int64_t index = -1; index < 5; ++index)
            rows.state(index < 0 ? Tier::Host : Tier::Formal, "frame_bounds", {size, index},
                       {0 <= index && index < size ? Outcome::value(index + 10) : Outcome::raised("other")});
    for (const std::int64_t key : std::initializer_list<std::int64_t>{0, 3, 4294967295})
        rows.value("table_temporary_iterator", {key, key / 2}, Integer(key / 2));
    for (const std::int64_t limit : {0, 1, 2, 9})
        rows.value("builder_fuel", {limit}, Integer(limit) * Integer::power_of_two(32) + limit);
}

} // namespace

void kernel(Rows& rows, Random random, std::int64_t samples) {
    divisions(rows, random, samples);
    integer_types(rows);
    substitution(rows);
    publication(rows);
    storage_contracts(rows, random, samples);
}

} // namespace semantics::reference
