#pragma once

#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <new>
#include <optional>
#include <span>
#include <stdexcept>
#include <string_view>
#include <type_traits>

namespace gpu {
using Word = std::uint64_t;
using Index = std::uint32_t;
enum class Kind : std::uint8_t { machine, wide, binary32, binary64, ring, certificate };
constexpr std::array<std::string_view, 6> names{"integer", "wide", "binary32", "binary64", "ring", "certificate"};
constexpr std::array<Index, 6> sizes{165000, 200441, 150400, 150400, 65536, 65536};
constexpr Index slots = 2;
constexpr Index group = 64;
struct Params {
    Index kind;
    Index first;
    Index count;
};
using Input = std::array<Word, 4>;
using Result = std::array<Word, 9>;

// Private little-endian transfer layout v1. A cleared id means no completion.
// The final word is incremented atomically before a lane can write.
struct Record {
    Input input;
    Result result;
    Index id;
    Index visits;
};
static_assert(std::endian::native == std::endian::little);
static_assert(std::is_trivially_copyable_v<Record> && sizeof(Record) == 112 && offsetof(Record, result) == 32 &&
              offsetof(Record, id) == 104 && offsetof(Record, visits) == 108 && sizeof(Params) == 12);

struct Unsupported : std::runtime_error {
    using std::runtime_error::runtime_error;
};
class Device {
  public:
    virtual ~Device() = default;
    // A cached mapping is borrowed until submit, then again after finish.
    // Uncached mappings use bulk copies instead of scattered host accesses.
    virtual std::span<Record> mapped(Index) {
        return {};
    }
    virtual void submit(Index slot, Params params, std::span<const Record> data) = 0;
    virtual double finish(Index slot, std::span<Record> data) = 0;
    virtual Word allocated() const = 0;
    double copy_ms = 0;

  protected:
    // Start the lifetime of a trivial array in driver-owned storage once.
    // Non-allocating placement new has no array overhead. Unmapping ends
    // these lifetimes, and no owning pointer escapes the device.
    static std::span<Record> records(void* storage, Word bytes, Index count) {
        static_assert(std::is_trivial_v<Record>);
        if (!storage || !count || count > bytes / sizeof(Record))
            throw Unsupported("invalid mapped buffer");
        auto space = sizeof(Record) * count;
        if (!std::align(alignof(Record), space, storage, space))
            throw Unsupported("misaligned mapped buffer");
        return {::new (storage) Record[count], count};
    }
};
void devices();
std::unique_ptr<Device> open(std::optional<Index> index, Index batch, Word budget);
Input generate(Kind kind, Index id, Word seed);
Result oracle(Kind kind, Input input);
Result model(Kind kind, Input input);
Result kernel_reference(Kind kind, Input input);
} // namespace gpu
