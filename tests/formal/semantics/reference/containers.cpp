// Containers and strings as [sequence.reqmts], [vector.modifiers],
// [associative.reqmts.general], [span.elem] and [basic.string] describe them.
// Capacity is unspecified beyond what reserve promises, so a reference that
// survives only when there is room is counted as undefined.
#include "integer.hpp"
#include "rows.hpp"
#include "scripts.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace semantics::reference {

namespace {

Outcome vector_history(const std::vector<std::int64_t>& operations) {
    Sequence items;
    std::int64_t i = 0;
    for (const std::int64_t operation : operations) {
        const bool needs_element = operation == 1 || operation == 4 || operation == 5;
        if (needs_element && items.empty())
            return Outcome::undefined();
        switch (operation) {
            case 0:
                items.append(i + 1);
                break;
            case 1:
                items.remove_last();
                break;
            case 2:
                items.remove_all();
                break;
            case 3:
                break;
            case 4:
                items.at(0) += 8;
                break;
            case 5:
                items.append(items.at(0));
                break;
            case 6:
                items.append(16 + i);
                break;
            default: {
                Sequence replacement;
                replacement.append(24 + i);
                if (!items.empty())
                    replacement.append(items.at(0));
                items = replacement;
            }
        }
        ++i;
    }
    return Outcome::value(items.digest());
}

// A map with keys 0..3 is four optional values and an order of the keys.
Outcome map_history(const std::vector<std::int64_t>& operations, bool descending) {
    std::array<std::optional<std::int64_t>, 4> table;
    Events events;
    std::int64_t i = 0;
    for (const std::int64_t operation : operations) {
        auto& value = table.at(static_cast<std::size_t>(operation % 4));
        if (operation < 4) {
            events << (value ? *value : 1);
            if (!value)
                value = i + 1;
        } else if (operation < 6) {
            value = value.value_or(0) + 2;
        } else {
            events << 14 + (value ? 1 : 0);
            value.reset();
        }
        ++i;
    }
    std::int64_t size = 0;
    for (std::int64_t position = 0; position < 4; ++position) {
        const std::int64_t key = descending ? 3 - position : position;
        if (const auto& value = table.at(static_cast<std::size_t>(key))) {
            events << key * 4 + *value % 4;
            ++size;
        }
    }
    events << size;
    return Outcome::value(events.number());
}

Integer spelled(const std::string& text) {
    Integer result = 1;
    for (const char character : text)
        result = result * 256 + static_cast<std::int64_t>(character);
    return result;
}

void bounds(Rows& rows) {
    for (std::int64_t size = 0; size < 4; ++size)
        for (std::int64_t index = -1; index < 6; ++index) {
            const bool inside = 0 <= index && index < size;
            // As a std::size_t -1 is too great to count to.
            const Tier tier = index < 0 ? Tier::Host : Tier::Formal;
            rows.state(tier, "vector_subscript", {size, index},
                       {inside ? Outcome::value(index + 10) : Outcome::undefined()});
            rows.state(tier, "span_keeps_length", {size, index},
                       {inside ? Outcome::value((index + 10) * 256 + size) : Outcome::undefined()});
            rows.state(size == 0 ? Tier::Formal : tier, "span_bounds", {size, index},
                       {size == 0 && index < 0 ? Outcome::value(-1)
                        : inside               ? Outcome::value((index + 10) * 256 + size)
                                               : Outcome::undefined()});
        }
    for (std::int64_t present = 0; present < 16; ++present)
        for (std::int64_t wanted = 0; wanted < 5; ++wanted)
            rows.value("map_lookup", {present, wanted}, wanted < 4 && (present >> wanted & 1) != 0 ? wanted + 10 : -1);
}

void invalidation(Rows& rows) {
    const auto first = [&](std::int64_t operation, std::int64_t spare, const Outcome& outcome) {
        rows.state("vector_reference_validity", {operation, spare}, outcome);
    };
    for (std::int64_t spare = 0; spare < 2; ++spare) {
        first(0, spare, Outcome::value(1));
        // [vector.modifiers]/1: only a reallocation invalidates.
        first(1, spare, spare == 1 ? Outcome::value(1) : Outcome::undefined());
        first(2, spare, Outcome::value(1));
        first(3, spare, Outcome::undefined());
        first(4, spare, Outcome::undefined());
        first(5, spare, Outcome::value(7));
        first(6, spare, Outcome::value(1));
        // Whether copy assignment reuses the elements is not specified.
        rows.state(Tier::Formal, "vector_reference_validity", {7, spare}, {Outcome::value(4), Outcome::undefined()});
    }
    // [associative.reqmts.general]/178: erase invalidates the erased only.
    rows.value("map_iterator_validity", {0}, 20);
    rows.value("map_iterator_validity", {1}, 20);
    rows.value("map_iterator_validity", {2}, 20);
    rows.state("map_iterator_validity", {3}, Outcome::undefined());
    rows.value("map_iterator_validity", {4}, 21);
    rows.value("span_after_growth", {0}, 1);
    rows.state("span_after_growth", {1}, Outcome::undefined());
}

void strings(Rows& rows) {
    for (std::int64_t a = 0; a < 2; ++a)
        for (std::int64_t b = 0; b < 2; ++b) {
            const std::string head = a == 1 ? "abcd" : "abd";
            std::string text = head;
            if (b == 1)
                text.append(head).append("e");
            // "abd.." and "abcd.." are before head + "e" in either case: a
            // proper prefix, or 'a' where the other has 'e'.
            rows.value("string_operations", {a, b}, spelled(text) * 4 + (a == 1 && b == 0 ? 2 : 0) + 1);
        }
    const Integer least = -Integer::power_of_two(31);
    for (const Integer& value : {least, least + 1, Integer(-10), Integer(-1), Integer(0), Integer(1), Integer(9),
                                 Integer(10), Integer(100), -least - 1})
        rows.value("decimal_string", {value}, spelled(value.text()));
    const std::array<std::string, 5> backwards{"", "a", "ba", "cba", "dcba"};
    for (std::size_t length = 0; length < backwards.size(); ++length)
        rows.value("reversed_string", {static_cast<std::int64_t>(length)}, spelled(backwards[length]));
}

} // namespace

void containers(Rows& rows, Random random, std::int64_t samples) {
    enumerate(rows, "vector_script", 8, 3, 5, 16, random, samples * 100, std::nullopt, vector_history);
    for (const bool descending : {false, true})
        enumerate(
            rows, "map_script", 8, 3, 4, 12, random, samples * 100, descending ? 1 : 0,
            [descending](const std::vector<std::int64_t>& operations) { return map_history(operations, descending); });
    bounds(rows);
    invalidation(rows);
    strings(rows);
}

} // namespace semantics::reference
