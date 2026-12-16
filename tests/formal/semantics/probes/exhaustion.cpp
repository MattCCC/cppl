// What is left when an allocation fails. Each probe is run once for every
// allocation it makes, with that one refused.
#include "cppl/kernel/box.hpp"
#include "prelude.hpp"

#include <cstdint>
#include <map>
#include <memory>
#include <new>
#include <string>
#include <utility>
#include <vector>

namespace cppl::kernel::probe {

namespace {

struct Record {
    std::uint32_t tag = 0;
    Box<std::uint32_t> payload;
};

Wide content(const std::vector<std::uint32_t>& items) {
    Wide result = static_cast<Wide>(items.size());
    for (const std::uint32_t item : items)
        result = result * 16 + static_cast<Wide>(item);
    return result;
}

} // namespace

// The vector is what it was before the push_back that failed.
Wide vector_growth_refused(Wide count, Wide, Wide) {
    std::vector<std::uint32_t> items;
    Wide refused = 0;
    try {
        for (std::uint32_t i = 0; i < count; ++i)
            items.push_back(i + 1U);
    } catch (const std::bad_alloc&) {
        refused = 1;
    }
    return content(items) * 2 + refused;
}

Wide vector_copy_refused(Wide count, Wide, Wide) {
    std::vector<std::uint32_t> items;
    items.reserve(8);
    for (std::uint32_t i = 0; i < count; ++i)
        items.push_back(i + 1U);
    Wide refused = 0;
    Wide copied_content = 0;
    try {
        const auto copied = items;
        copied_content = content(copied);
    } catch (const std::bad_alloc&) {
        refused = 1;
    }
    return (content(items) * 4294967296LL + copied_content) * 2 + refused;
}

// Assigning a Box builds the replacement before it gives up the old object.
Wide box_assignment_refused(Wide a, Wide b, Wide) {
    Box<std::uint32_t> target(static_cast<std::uint32_t>(a));
    const Box<std::uint32_t> source(static_cast<std::uint32_t>(b));
    Wide refused = 0;
    try {
        target = source;
    } catch (const std::bad_alloc&) {
        refused = 1;
    }
    return (static_cast<Wide>(*target) * 256 + static_cast<Wide>(*source)) * 2 + refused;
}

Wide map_insertion_refused(Wide count, Wide, Wide) {
    std::map<std::uint32_t, std::uint32_t> table;
    Log log;
    try {
        for (std::uint32_t i = 0; i < count; ++i)
            table.emplace(i, i + 1U);
    } catch (const std::bad_alloc&) {
        note(log, 15);
    }
    for (const auto& [key, value] : table)
        note(log, key + value);
    return log.events;
}

// Nothing handles the failure: it leaves the probe, and every object dies.
Wide failure_escapes(Wide a, Wide, Wide) {
    const auto first = std::make_unique<std::uint32_t>(static_cast<std::uint32_t>(a));
    const auto second = std::make_unique<std::uint32_t>(2U);
    const std::string text = std::to_string(static_cast<std::int64_t>(123456789012345678L)) + "90123456789";
    return static_cast<Wide>(*first + *second) + static_cast<Wide>(text.size());
}

// A record whose second member cannot be copied is no record at all.
Wide partial_copy_refused(Wide a, Wide, Wide) {
    std::vector<Record> records;
    Wide refused = 0;
    Wide copies = 0;
    try {
        records.push_back(Record{1U, Box<std::uint32_t>(static_cast<std::uint32_t>(a))});
        records.push_back(Record{2U, Box<std::uint32_t>(static_cast<std::uint32_t>(a) + 1U)});
        const auto copied = records;
        copies = static_cast<Wide>(copied.size());
    } catch (const std::bad_alloc&) {
        refused = 1;
    }
    Wide result = static_cast<Wide>(records.size()) * 16 + copies;
    for (const auto& record : records)
        result = result * 16 + static_cast<Wide>(record.tag + *record.payload);
    return result * 2 + refused;
}

Wide unwinding_after_refusal(Wide, Wide, Wide) {
    Log log;
    try {
        const Guard outer(log, 1);
        const auto first = std::make_unique<std::uint32_t>(3U);
        const Guard middle(log, 2);
        const auto second = std::make_unique<std::uint32_t>(4U);
        const Guard inner(log, 3);
        note(log, *first + *second);
    } catch (const std::bad_alloc&) {
        note(log, 15);
    }
    return log.events;
}

} // namespace cppl::kernel::probe
