// What the statements for a host of FrameBuffer take as premises about a
// target (tools/formal/UNR.md, "The host of a container's text"), read on the
// machine that runs the tests. A pass is evidence about this compiler, library
// and allocator and about no other: the premises stay premises.
#include "cppl/kernel/frame_buffer.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <limits>
#include <memory>
#include <new>
#include <vector>

namespace {
namespace k = cppl::kernel;

// NativeCxxAddressSpace.block_limit.
constexpr std::size_t kBlockLimit = std::size_t{1} << 62U;
constexpr auto kDistance = static_cast<std::size_t>(std::numeric_limits<std::ptrdiff_t>::max());

// NativeCxxMembers.nested where the kernel needs it: `check_under` reserves a
// buffer of Proposition for as many elements as a sequence of ArithmeticFact
// holds, and an ArithmeticFact has a Proposition as a member.
static_assert(sizeof(k::Proposition) <= sizeof(k::ArithmeticFact));

// A count whose block an addressable target can grant is within the buffer's
// own limit, so the text does not refuse it for its length.
template <class T> constexpr bool buffer_covers_blocks = kBlockLimit / sizeof(T) <= k::FrameBuffer<T>::max_size();
static_assert(buffer_covers_blocks<k::Type>);
static_assert(buffer_covers_blocks<k::Proposition>);

// NativeCxxPlatform.max_size_largest: the library's limit for a sequence is no
// smaller than the count whose bytes fit the greatest distance in an object.
template <class T> bool sequence_covers_distance() {
    return kDistance / sizeof(T) <= std::vector<T>().max_size();
}

// A sanitizer's allocator ends the process on a request of this size instead
// of refusing it, so the request is not made under one.
#if defined(__SANITIZE_ADDRESS__) || defined(__SANITIZE_THREAD__)
constexpr bool kSanitizedAllocator = true;
#elif defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(thread_sanitizer) || __has_feature(memory_sanitizer)
constexpr bool kSanitizedAllocator = true;
#else
constexpr bool kSanitizedAllocator = false;
#endif
#else
constexpr bool kSanitizedAllocator = false;
#endif
} // namespace

CPPL_TEST(the_limit_of_a_sequence_covers_every_count_that_fits) {
    CPPL_CHECK(sequence_covers_distance<k::Type>());
    CPPL_CHECK(sequence_covers_distance<k::Term>());
    CPPL_CHECK(sequence_covers_distance<k::Proposition>());
    CPPL_CHECK(sequence_covers_distance<k::ArithmeticFact>());
}

// NativeCxxAddressSpace.addressable: no block of 2^62 bytes or more is granted.
CPPL_TEST(no_block_of_the_limit_is_granted) {
    if (kSanitizedAllocator) {
        return;
    }
    // Read at run time and kept in a volatile object, so the request is made.
    volatile std::size_t limit = kBlockLimit;
    bool refused = false;
    try {
        std::allocator<std::byte> allocator;
        const std::size_t bytes = limit;
        std::byte* volatile block = allocator.allocate(bytes);
        allocator.deallocate(block, bytes);
    } catch (const std::bad_alloc&) {
        refused = true;
    }
    CPPL_CHECK(refused);
}
