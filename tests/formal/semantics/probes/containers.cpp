// Vectors, strings, spans and maps, driven by scripts: digit i of `script` in
// the given base is operation i, so enumerating the scripts of a length
// enumerates every history of that length.
#include "prelude.hpp"

#include <compare>
#include <cstddef>
#include <cstdint>
#include <map>
#include <span>
#include <string>
#include <utility>
#include <vector>

namespace cppl::kernel::probe {

namespace {

// The length, then the elements, as base-32 digits after a leading 1.
Wide digest(const std::vector<std::uint32_t>& items) {
    Wide result = 32 + static_cast<Wide>(items.size());
    for (const std::uint32_t item : items)
        result = result * 32 + static_cast<Wide>(item);
    return result;
}

struct Descending {
    bool operator()(std::uint32_t left, std::uint32_t right) const {
        return right < left;
    }
};

Wide spelled(const std::string& text) {
    Wide result = 1;
    for (std::uint32_t i = 0; i < text.size(); ++i)
        result = result * 256 + static_cast<Wide>(text[i]);
    return result;
}

} // namespace

Wide vector_script(Wide script, Wide length, Wide) {
    std::vector<std::uint32_t> items;
    Wide rest = script;
    for (std::uint32_t i = 0; i < length; ++i) {
        const auto operation = static_cast<std::uint32_t>(rest % 8);
        rest = rest / 8;
        switch (operation) {
            case 0U:
                items.push_back(i + 1U);
                break;
            case 1U:
                items.pop_back();
                break;
            case 2U:
                items.clear();
                break;
            case 3U:
                items.reserve(items.size() + 2U);
                break;
            case 4U:
                items.front() += 8U;
                break;
            case 5U:
                items.push_back(items.front());
                break;
            case 6U: {
                auto copied = items;
                copied.push_back(16U + i);
                items = copied;
                break;
            }
            default: {
                std::vector<std::uint32_t> other;
                other.push_back(24U + i);
                std::swap(items, other);
                if (!other.empty())
                    items.push_back(other.front());
            }
        }
    }
    return digest(items);
}

Wide vector_subscript(Wide size, Wide index, Wide) {
    std::vector<std::uint32_t> items;
    items.reserve(8);
    for (std::uint32_t i = 0; i < size; ++i)
        items.push_back(i + 10U);
    const std::uint32_t& element = items[static_cast<std::size_t>(index)];
    return static_cast<Wide>(element);
}

// A pointer to the first of two elements, read after one operation.
Wide vector_reference_validity(Wide operation, Wide spare, Wide) {
    std::vector<std::uint32_t> items;
    items.reserve(spare != 0 ? 8U : 2U);
    items.push_back(1U);
    items.push_back(2U);
    const std::uint32_t* element = &items[0];
    switch (static_cast<std::uint32_t>(operation)) {
        case 0U:
            break;
        case 1U:
            items.push_back(3U);
            break;
        case 2U:
            items.pop_back();
            break;
        case 3U:
            items.clear();
            break;
        case 4U:
            items.reserve(64U);
            break;
        case 5U:
            items[0] = 7U;
            break;
        case 6U:
            items[1] = 7U;
            break;
        default: {
            std::vector<std::uint32_t> replacement;
            replacement.push_back(4U);
            items = replacement;
        }
    }
    return static_cast<Wide>(*element);
}

// The iterator of a map entry survives every change but its own removal.
Wide map_iterator_validity(Wide operation, Wide, Wide) {
    std::map<std::uint32_t, std::uint32_t> table;
    table.emplace(2U, 20U);
    table.emplace(4U, 40U);
    const auto entry = table.find(2U);
    switch (static_cast<std::uint32_t>(operation)) {
        case 0U:
            break;
        case 1U:
            table.emplace(1U, 10U);
            break;
        case 2U:
            table.erase(4U);
            break;
        case 3U:
            table.erase(2U);
            break;
        default:
            table[2U] = 21U;
    }
    return static_cast<Wide>(entry->second);
}

Wide map_script(Wide script, Wide length, Wide descending) {
    std::map<std::uint32_t, std::uint32_t> ascending_table;
    std::map<std::uint32_t, std::uint32_t, Descending> descending_table;
    Log log;
    Wide rest = script;
    for (std::uint32_t i = 0; i < length; ++i) {
        const auto operation = static_cast<std::uint32_t>(rest % 8);
        rest = rest / 8;
        const std::uint32_t key = operation % 4U;
        if (descending != 0) {
            if (operation < 4U) {
                const auto [entry, inserted] = descending_table.emplace(key, i + 1U);
                note(log, inserted ? 1U : static_cast<std::uint32_t>(entry->second));
            } else if (operation < 6U) {
                descending_table[key] += 2U;
            } else {
                note(log, static_cast<std::uint32_t>(descending_table.erase(key)) + 14U);
            }
        } else {
            if (operation < 4U) {
                const auto [entry, inserted] = ascending_table.emplace(key, i + 1U);
                note(log, inserted ? 1U : static_cast<std::uint32_t>(entry->second));
            } else if (operation < 6U) {
                ascending_table[key] += 2U;
            } else {
                note(log, static_cast<std::uint32_t>(ascending_table.erase(key)) + 14U);
            }
        }
    }
    for (const auto& [key, value] : ascending_table)
        note(log, key * 4U + value % 4U);
    for (const auto& [key, value] : descending_table)
        note(log, key * 4U + value % 4U);
    note(log, static_cast<std::uint32_t>(ascending_table.size() + descending_table.size()));
    return log.events;
}

Wide map_lookup(Wide present, Wide wanted, Wide) {
    std::map<std::uint32_t, std::uint32_t> table;
    for (std::uint32_t key = 0; key < 4U; ++key)
        if ((static_cast<std::uint32_t>(present) >> key & 1U) != 0U)
            table.emplace(key, key + 10U);
    const auto found = table.find(static_cast<std::uint32_t>(wanted));
    if (found == table.end())
        return -1;
    return static_cast<Wide>(found->second);
}

Wide span_bounds(Wide size, Wide index, Wide) {
    std::vector<std::uint32_t> items;
    items.reserve(8);
    for (std::uint32_t i = 0; i < size; ++i)
        items.push_back(i + 10U);
    const std::span<const std::uint32_t> view = items;
    if (view.empty() && index < 0)
        return -1;
    return static_cast<Wide>(view[static_cast<std::size_t>(index)]) * 256 + static_cast<Wide>(view.size());
}

// The span keeps the length its vector had, also where the vector grew in place.
Wide span_keeps_length(Wide size, Wide index, Wide) {
    std::vector<std::uint32_t> items;
    items.reserve(8);
    for (std::uint32_t i = 0; i < size; ++i)
        items.push_back(i + 10U);
    const std::span<const std::uint32_t> view = items;
    items.push_back(99U);
    return static_cast<Wide>(view[static_cast<std::size_t>(index)]) * 256 + static_cast<Wide>(view.size());
}

// The span views the storage its vector had when it was made.
Wide span_after_growth(Wide grow, Wide, Wide) {
    std::vector<std::uint32_t> items;
    items.push_back(1U);
    const std::span<const std::uint32_t> view = items;
    if (grow != 0)
        items.reserve(64U);
    return static_cast<Wide>(view[0]);
}

Wide string_operations(Wide a, Wide b, Wide) {
    std::string text = "ab";
    if (a != 0)
        text += "c";
    text.push_back('d');
    const std::string copied = text + "e";
    if (b != 0)
        text += copied;
    return spelled(text) * 4 + static_cast<Wide>(text == "abcd") * 2 + static_cast<Wide>(std::is_lt(text <=> copied));
}

Wide decimal_string(Wide a, Wide, Wide) {
    const std::string text = std::to_string(static_cast<std::int32_t>(a));
    return spelled(text);
}

Wide reversed_string(Wide a, Wide, Wide) {
    std::string text;
    for (std::uint32_t i = 0; i < a; ++i)
        text.push_back(static_cast<char>('a' + static_cast<int>(i)));
    const std::string backwards{text.rbegin(), text.rend()};
    return spelled(backwards);
}

} // namespace cppl::kernel::probe
