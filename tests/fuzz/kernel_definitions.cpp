// SPEC: DEP-007 TERMINATION-002 SOUND-001
#include "cppl/testing/definition_sample.hpp"

#include <cstddef>
#include <cstdint>
#include <span>

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size) {
    cppl::testing::exercise_definition(std::span{data, size}, [](const auto&...) {});
    return 0;
}
