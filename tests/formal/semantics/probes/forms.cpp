// Forms the kernel's sources use in one or two places each.
#include "prelude.hpp"

#include <algorithm>
#include <array>
#include <compare>
#include <cstdint>
#include <expected>
#include <iterator>
#include <map>
#include <memory>
#include <ranges>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::kernel::probe {

namespace {

struct Link {
    std::uint32_t value = 0;
    const Link* next = nullptr;
};

struct Refusal {
    std::uint32_t code = 0;
};

struct Pairs {
    std::vector<std::array<std::uint32_t, 2>> items;
};

class Counter {
  public:
    explicit Counter(std::uint32_t start) : total_(start) {}

    std::uint32_t advance(std::uint32_t by) {
        const auto step = [this](std::uint32_t amount) -> std::uint32_t {
            this->total_ = total_ + amount;
            return total_;
        };
        const std::uint32_t once = step(by);
        return once * 256U + step(1U);
    }

  private:
    std::uint32_t total_;
};

std::expected<void, Refusal> admit(std::uint32_t value) {
    if (value > 2U)
        return std::unexpected(Refusal{value});
    return {};
}

std::uint32_t only_left(const std::variant<std::uint32_t, Refusal>& either) try {
    return std::get<std::uint32_t>(either);
} catch (const std::bad_variant_access&) {
    return 99U;
}

} // namespace

// Left and right are three base-4 digits each, sorted by their high bit only,
// so that equal keys show which range an element came from.
Wide merged_ranges(Wide left, Wide right, Wide) {
    std::vector<std::uint32_t> first;
    std::vector<std::uint32_t> second;
    first.push_back(static_cast<std::uint32_t>(left % 2) * 8U + 1U);
    first.push_back(static_cast<std::uint32_t>(left) * 8U + 2U);
    second.push_back(static_cast<std::uint32_t>(right % 2) * 8U + 3U);
    second.push_back(static_cast<std::uint32_t>(right) * 8U + 4U);
    std::vector<std::uint32_t> out;
    out.reserve(first.size() + second.size());
    std::ranges::merge(first, second, std::back_inserter(out),
                       [](const std::uint32_t& a, const std::uint32_t& b) { return a / 8U < b / 8U; });
    Wide result = 1;
    for (const std::uint32_t item : out)
        result = result * 64 + static_cast<Wide>(item);
    return result;
}

Wide reversed_range(Wide count, Wide, Wide) {
    std::vector<std::uint32_t> items;
    for (std::uint32_t i = 0; i < count; ++i)
        items.push_back(i + 1U);
    Log log;
    for (std::uint32_t& item : std::views::reverse(items)) {
        note(log, item);
        item = item + 8U;
    }
    for (const std::uint32_t item : items)
        note(log, item);
    return log.events;
}

Wide pair_emplacement(Wide a, Wide b, Wide) {
    std::vector<std::pair<std::uint32_t, Wide>> rows;
    rows.emplace_back(static_cast<std::uint32_t>(a), Wide{b});
    rows.emplace_back(7U, -b);
    return static_cast<Wide>(rows[0].first) * 65536 + rows[0].second * 256 + rows[1].second;
}

Wide array_elements(Wide a, Wide b, Wide) {
    Pairs pairs;
    pairs.items.push_back({static_cast<std::uint32_t>(a), static_cast<std::uint32_t>(b)});
    Log log;
    for (const auto& either : pairs.items)
        for (const std::uint32_t item : either)
            note(log, item);
    return log.events;
}

Wide view_of_characters(Wide index, Wide, Wide) {
    constexpr std::string_view digits = "0123456789ABCDEF";
    std::string text = "x";
    text.push_back(digits[static_cast<std::uint32_t>(index) & 15U]);
    return static_cast<Wide>(text == "xA") * 2 + static_cast<Wide>(text == "x0");
}

Wide captured_this(Wide start, Wide by, Wide) {
    Counter counter(static_cast<std::uint32_t>(start));
    return static_cast<Wide>(counter.advance(static_cast<std::uint32_t>(by)));
}

Wide empty_braces_returned(Wide value, Wide, Wide) {
    const auto admitted = admit(static_cast<std::uint32_t>(value));
    if (!admitted)
        return static_cast<Wide>(admitted.error().code);
    return 100;
}

Wide caught_variant_access(Wide value, Wide other, Wide) {
    const std::variant<std::uint32_t, Refusal> held = static_cast<std::uint32_t>(value);
    const std::variant<std::uint32_t, Refusal> refused = Refusal{static_cast<std::uint32_t>(value)};
    return static_cast<Wide>(only_left(other == 0 ? held : refused));
}

Wide checked_statically(Wide value, Wide, Wide) {
    static_assert(std::is_same_v<Wide, __int128>);
    return value;
}

// One variable captured by name is the variable itself.
Wide captured_by_name(Wide a, Wide b, Wide) {
    auto total = static_cast<std::uint32_t>(a);
    const auto add = [&total](std::uint32_t amount) -> std::uint32_t {
        total = total + amount;
        return total;
    };
    const std::uint32_t once = add(static_cast<std::uint32_t>(b));
    return static_cast<Wide>(once) * 256 + static_cast<Wide>(add(1U) * 16U + total);
}

// A vector made of the rows of a map, in key order.
Wide rows_of_map(Wide a, Wide b, Wide) {
    std::map<std::uint32_t, std::uint32_t> table;
    table.emplace(static_cast<std::uint32_t>(a), 1U);
    table.emplace(static_cast<std::uint32_t>(b), 2U);
    const std::vector<std::pair<std::uint32_t, std::uint32_t>> rows(table.begin(), table.end());
    Wide result = 1;
    for (const auto& row : rows)
        result = result * 64 + static_cast<Wide>(row.first * 8U + row.second);
    return result;
}

Wide address_of(Wide a, Wide, Wide) {
    const Link link{static_cast<std::uint32_t>(a), nullptr};
    const Link* from = std::addressof(link);
    return static_cast<Wide>(from->value) * 2 + static_cast<Wide>(from == &link);
}

// The declared variable is made anew for every test.
Wide while_declaration(Wide length, Wide, Wide) {
    const Link last{1U, nullptr};
    const Link middle{2U, &last};
    const Link first{3U, &middle};
    const Link* from = length == 0 ? nullptr : length == 1 ? &last : length == 2 ? &middle : &first;
    Log log;
    while (const Link* link = from) {
        note(log, link->value);
        from = link->next;
    }
    return log.events;
}

} // namespace cppl::kernel::probe
