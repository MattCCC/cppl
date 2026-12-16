#pragma once

#include <cstdint>

// The global operator new, counting, and refusing one chosen allocation.
namespace semantics::native {

struct Allocations {
    bool active = false;       // whether a probe is running
    std::uint32_t refused = 0; // which allocation fails, counted from 1; 0 for none
    std::uint32_t made = 0;
    std::int64_t live = 0;
};

Allocations& allocations();

} // namespace semantics::native
