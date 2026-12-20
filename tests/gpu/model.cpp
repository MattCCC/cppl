#include "gpu.hpp"

#include <bit>
#include <cstdint>

namespace gpu {
namespace {
using U = Word;
using uint = std::uint32_t;
#define PAIR Pair
#define REAL Real
#define ANSWER Answer
#include "model.inc"
#undef PAIR
#undef REAL
#undef ANSWER
} // namespace

Result model(Kind kind, Input input) {
    return std::bit_cast<Result>(computeCase(static_cast<Index>(kind), input[0], input[1], input[2], input[3]));
}
} // namespace gpu
