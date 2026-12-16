// The kernel's own containers, driven by scripts as the library's are.
#include "cppl/kernel/builder_fuel.hpp"
#include "cppl/kernel/frame_buffer.hpp"
#include "cppl/kernel/ordered_table.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <cstdint>
#include <span>

namespace cppl::kernel::probe {

namespace {

std::uint32_t descend(detail::BuilderFuel& fuel) {
    const detail::BuilderFuel::Scope scope(fuel);
    if (!scope)
        return 0;
    return 1U + descend(fuel);
}

} // namespace

Wide frame_script(Wide script, Wide length, Wide) {
    FrameBuffer<std::uint32_t> frames;
    Wide rest = script;
    for (std::uint32_t i = 0; i < length; ++i) {
        const auto operation = static_cast<std::uint32_t>(rest % 5);
        rest = rest / 5;
        switch (operation) {
            case 0U:
                frames.push_back(i + 1U);
                break;
            case 1U:
                frames.pop_back();
                break;
            case 2U:
                frames.clear();
                break;
            case 3U:
                frames.reserve(frames.size() + 3U);
                break;
            default:
                frames.push_back(frames[0]);
        }
    }
    Wide result = 32 + static_cast<Wide>(frames.size());
    const std::span<const std::uint32_t> view = frames;
    for (const std::uint32_t entry : view)
        result = result * 32 + static_cast<Wide>(entry);
    return result;
}

Wide frame_bounds(Wide size, Wide index, Wide) {
    FrameBuffer<std::uint32_t> frames;
    for (std::uint32_t i = 0; i < size; ++i)
        frames.push_back(i + 10U);
    return static_cast<Wide>(frames[static_cast<std::size_t>(index)]);
}

// Operations 0..4 insert the key, 5..9 erase it.
Wide table_script(Wide script, Wide length, Wide) {
    detail::OrderedTable<std::uint32_t, std::uint32_t> table;
    Wide rest = script;
    Wide result = 1;
    for (std::uint32_t i = 0; i < length; ++i) {
        const auto operation = static_cast<std::uint32_t>(rest % 10);
        rest = rest / 10;
        const std::uint32_t key = operation % 5U;
        if (operation < 5U) {
            const bool inserted = table.try_emplace(key, i + 1U).second;
            if (const auto found = table.find(key); found != table.end())
                result = result * 16 + (inserted ? Wide{0} : static_cast<Wide>(found->second));
            std::uint32_t& entry = table[key];
            entry = entry + 1U;
        } else {
            table.erase(key);
        }
    }
    for (const auto& [key, value] : table)
        result = result * 64 + static_cast<Wide>(key * 8U + value);
    return result;
}

// An element read through an iterator no variable holds.
Wide table_temporary_iterator(Wide key, Wide value, Wide) {
    detail::OrderedTable<std::uint32_t, std::uint32_t> table;
    const auto index = static_cast<std::uint32_t>(key);
    table.emplace(index, static_cast<std::uint32_t>(value));
    return static_cast<Wide>(table.find(index)->second);
}

Wide builder_fuel(Wide limit, Wide, Wide) {
    detail::BuilderFuel fuel(static_cast<std::uint32_t>(limit));
    const std::uint32_t depth = descend(fuel);
    return static_cast<Wide>(depth) * 4294967296LL + static_cast<Wide>(fuel.remaining());
}

} // namespace cppl::kernel::probe
