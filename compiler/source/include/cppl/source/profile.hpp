#pragma once

#include <cstdint>

namespace cppl::source {

// The memory safety profile a unit is compiled under (RFC 0031 MSP-001), as
// `cppl --cppl-profile=` selects it, ordered by strength: ordinary <
// memory-safe < memory-safe-strict (MSP-043). Every component that does
// something only under a profile reads it from here, and does nothing different
// under `Ordinary`, which is every build that names no profile (MSP-004).
//
// The driver decides it, the strongest of those named (cppl/driver/options.hpp);
// the policy itself, the domain and the claim are the driver's
// (cppl/driver/memory_safety.hpp).
enum class MemoryProfile : std::uint8_t {
    Ordinary,
    // Checked memory semantics by default. A declared unsafe boundary is
    // permitted and reported with what rests on it.
    MemorySafe,
    // As `MemorySafe`, and no unresolved program-specific dependency is
    // admitted: no unchecked execution, no trusted assumption, no manually
    // asserted model and no evidence no binding validates (MSP-027, MSP-044).
    MemorySafeStrict,
};

} // namespace cppl::source
