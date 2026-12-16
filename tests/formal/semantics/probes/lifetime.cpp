// Scopes, destruction, exceptions and unwinding.
#include "cppl/kernel/box.hpp"
#include "prelude.hpp"

#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::kernel::probe {

namespace {

void leave(Log& log, std::uint32_t path) {
    const Guard first(log, 1);
    const Guard second(log, 2);
    if (path == 0U)
        return;
    note(log, 3);
    if (path == 1U)
        throw SubstitutionOverflow{};
    if (path == 2U)
        throw InvalidBoxAccess{};
    note(log, 4);
}

void descend(Log& log, std::uint32_t depth) {
    const Guard here(log, depth);
    if (depth == 4U)
        throw SubstitutionOverflow{};
    descend(log, depth + 1U);
    note(log, 15);
}

void fail_quietly(Log& log, bool fail) noexcept {
    const Guard here(log, 1);
    if (fail)
        throw SubstitutionOverflow{};
}

void rethrow(Log& log, std::uint32_t path) {
    try {
        leave(log, path);
    } catch (const SubstitutionOverflow&) {
        note(log, 5);
        throw;
    }
}

Wide events_when_returned(Log& log) {
    const Guard late(log, 9);
    return log.events;
}

} // namespace

// Locals are destroyed in the reverse of their order on every way out.
Wide destruction_order(Wide a, Wide, Wide) {
    Log log;
    try {
        leave(log, static_cast<std::uint32_t>(a));
        note(log, 6);
    } catch (const SubstitutionOverflow&) {
        note(log, 7);
    } catch (...) {
        note(log, 8);
    }
    return log.events;
}

Wide block_scopes(Wide a, Wide, Wide) {
    Log log;
    for (std::uint32_t i = 0; i < 3U; ++i) {
        const Guard each(log, i + 1U);
        if (i == a)
            break;
        {
            const Guard inner(log, i + 8U);
            if (i + 1U == a)
                continue;
            note(log, 5);
        }
        note(log, 6);
    }
    note(log, 7);
    return log.events;
}

Wide unwinding_order(Wide a, Wide, Wide) {
    Log log;
    try {
        const Guard outer(log, 9);
        descend(log, static_cast<std::uint32_t>(a));
        note(log, 10);
    } catch (const SubstitutionOverflow&) {
        note(log, 11);
    }
    return log.events;
}

Wide rethrown_exception(Wide a, Wide, Wide) {
    Log log;
    try {
        rethrow(log, static_cast<std::uint32_t>(a));
        note(log, 12);
    } catch (const InvalidBoxAccess&) {
        note(log, 13);
    } catch (const SubstitutionOverflow&) {
        note(log, 14);
    }
    return log.events;
}

Wide exception_escapes(Wide a, Wide, Wide) {
    Log log;
    leave(log, static_cast<std::uint32_t>(a));
    return log.events;
}

Wide noexcept_terminates(Wide a, Wide, Wide) {
    Log log;
    fail_quietly(log, a != 0);
    return log.events;
}

// The operand of return is evaluated before the locals are destroyed.
Wide return_before_destruction(Wide, Wide, Wide) {
    Log log;
    const Wide returned = events_when_returned(log);
    return returned * 65536 + log.events;
}

// The pointer outlives the block its object was declared in.
Wide dangling_local(Wide a, Wide b, Wide) {
    const std::uint32_t outer = 3;
    const std::uint32_t* pointer = &outer;
    {
        const auto inner = static_cast<std::uint32_t>(b);
        if (a != 0)
            pointer = &inner;
        if (*pointer == 1U)
            return 1;
    }
    return static_cast<Wide>(*pointer) + 100;
}

Wide uninitialized_read(Wide a, Wide b, Wide) {
    std::uint32_t value;
    if (a != 0)
        value = static_cast<std::uint32_t>(b);
    return static_cast<Wide>(value);
}

} // namespace cppl::kernel::probe
