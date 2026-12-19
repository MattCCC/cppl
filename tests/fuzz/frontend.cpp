// SPEC: CXX-001, SPECFAIL-001, ERASE-002, ERASE-017, ERASE-018.
#include "cppl/testing/fuzz.hpp"
#include "frontend_properties.hpp"

#include <cstddef>
#include <cstdint>

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size) {
    const auto input = cppl::testing::fuzz::text({data, size});
    cppl::testing::fuzz::require_none(cppl::testing::frontend_properties::examine(input));
    return 0;
}
