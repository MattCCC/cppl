// Exercise the real checker container, not a reconstruction of its methods.
#include "cppl/kernel/frame_buffer.hpp"

#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <new>
#include <span>
#include <type_traits>
#include <utility>

namespace k = cppl::kernel;
namespace {
std::size_t blocks = 0, remaining = 0;
bool fault = false;
void* allocate(std::size_t n) {
    if (fault) {
        if (remaining == 0)
            throw std::bad_alloc{};
        --remaining;
    }
    void* p = std::malloc(n == 0 ? 1 : n);
    if (!p)
        throw std::bad_alloc{};
    ++blocks;
    return p;
}
void release(void* p) noexcept {
    if (p) {
        assert(blocks > 0);
        --blocks;
        std::free(p);
    }
}
struct Fail {
    explicit Fail(std::size_t n) {
        assert(!fault);
        remaining = n;
        fault = true;
    }
    ~Fail() {
        fault = false;
    }
};
struct Payload {
    static inline std::size_t live = 0, moves = 0;
    int id;
    std::unique_ptr<int> child;
    explicit Payload(int n) : id(n), child(std::make_unique<int>(n)) {
        ++live;
    }
    Payload(const Payload& x) : id(x.id), child(std::make_unique<int>(*x.child)) {
        ++live;
    }
    Payload(Payload&& x) noexcept : id(x.id), child(std::move(x.child)) {
        ++live;
        ++moves;
    }
    ~Payload() noexcept {
        --live;
    }
};
void verify(std::span<const Payload> xs, std::size_t n) {
    assert(xs.size() == n);
    for (std::size_t i = 0; i < n; ++i)
        assert(xs[i].id == static_cast<int>(i) && *xs[i].child == static_cast<int>(i));
}
// Fixed-size event recording: no instrumentation allocation may change the
// allocation-failure schedule of the operation being observed.
struct OrderedPayload {
    enum class Event { Copy, Move, DestroyMoved, DestroyLive };
    struct Entry {
        Event event;
        int id;
        std::uintptr_t source, destination;
    };
    static inline std::array<Entry, 2048> events{};
    static inline std::size_t count = 0;
    int id;
    bool moved = false;
    static void note(Event event, int id, const OrderedPayload* source,
                     const OrderedPayload* destination = nullptr) noexcept {
        assert(count < events.size());
        events[count++] = {event, id, reinterpret_cast<std::uintptr_t>(source),
                           reinterpret_cast<std::uintptr_t>(destination)};
    }
    explicit OrderedPayload(int n) : id(n) {}
    OrderedPayload(const OrderedPayload& other) : id(other.id) {
        assert(!other.moved);
        note(Event::Copy, id, &other, this);
    }
    OrderedPayload(OrderedPayload&& other) noexcept : id(other.id) {
        assert(!other.moved);
        other.moved = true;
        note(Event::Move, id, &other, this);
    }
    ~OrderedPayload() noexcept {
        note(moved ? Event::DestroyMoved : Event::DestroyLive, id, this);
    }
    static void check(std::size_t index, Event event, int id) {
        assert(index < count && events[index].event == event && events[index].id == id);
    }
};
void relocation_order() {
    using P = OrderedPayload;
    using E = P::Event;
    k::FrameBuffer<P> buffer;
    buffer.reserve(3);
    const P a(0), b(1), c(2), d(3);
    buffer.push_back(a);
    buffer.push_back(b);
    buffer.push_back(c);
    P::count = 0;
    buffer.push_back(d); // new tail before source prefix moves
    assert(P::count == 7);
    P::check(0, E::Copy, 3);
    for (int i = 0; i < 3; ++i) {
        P::check(static_cast<std::size_t>(i + 1), E::Move, i);
        P::check(static_cast<std::size_t>(i + 4), E::DestroyMoved, 2 - i);
    }
    for (int i = 0; i < 4; ++i) {
        assert(buffer[static_cast<std::size_t>(i)].id == i);
        assert(!buffer[static_cast<std::size_t>(i)].moved);
    }
    P::count = 0;
    buffer.reserve(9);
    assert(P::count == 8);
    for (int i = 0; i < 4; ++i) {
        P::check(static_cast<std::size_t>(i), E::Move, i);
        P::check(static_cast<std::size_t>(i + 4), E::DestroyMoved, 3 - i);
    }
    P::count = 0;
    buffer.pop_back();
    buffer.clear();
    assert(P::count == 4);
    for (int i = 0; i < 4; ++i)
        P::check(static_cast<std::size_t>(i), E::DestroyLive, 3 - i);
}
// Check the index-level trace of the two loops on the actual C++ object
// addresses, including a preconstructed self-aliasing append tail. The
// recorded integers are observations, never dereferenced stale pointers.
std::size_t indexed_relocation_traces() {
    using P = OrderedPayload;
    using E = P::Event;
    std::size_t checked = 0;
    for (std::size_t n = 0; n <= 256; ++n) {
        for (const bool append : {false, true}) {
            P::count = 0;
            k::FrameBuffer<P> buffer;
            buffer.reserve(n);
            for (std::size_t i = 0; i < n; ++i)
                buffer.push_back(P(static_cast<int>(i)));
            const P external(0);
            const auto old = reinterpret_cast<std::uintptr_t>(buffer.data());
            P::count = 0;
            if (append)
                buffer.push_back(n ? buffer[0] : external);
            else
                buffer.reserve(n + 3);
            const auto fresh = reinterpret_cast<std::uintptr_t>(buffer.data());
            const std::size_t first = append ? 1 : 0;
            assert(buffer.size() == n + first && fresh != old);
            assert(P::count == first + 2 * n);
            if (append) {
                P::check(0, E::Copy, 0);
                assert(P::events[0].source == (n ? old : reinterpret_cast<std::uintptr_t>(&external)));
                assert(P::events[0].destination == fresh + n * sizeof(P));
                assert(buffer[n].id == 0 && !buffer[n].moved);
                ++checked;
            }
            for (std::size_t i = 0; i < n; ++i) {
                const auto move = first + i;
                const auto destroy = first + n + i;
                P::check(move, E::Move, static_cast<int>(i));
                P::check(destroy, E::DestroyMoved, static_cast<int>(n - 1 - i));
                assert(P::events[move].source == old + i * sizeof(P));
                assert(P::events[move].destination == fresh + i * sizeof(P));
                assert(P::events[destroy].source == old + (n - 1 - i) * sizeof(P));
                assert(buffer[i].id == static_cast<int>(i) && !buffer[i].moved);
                checked += 2;
            }
            P::count = 0;
            buffer.clear();
            assert(P::count == n + first);
            for (std::size_t i = 0; i < n + first; ++i) {
                const auto index = n + first - 1 - i;
                P::check(i, E::DestroyLive, append && index == n ? 0 : static_cast<int>(index));
                assert(P::events[i].source == fresh + index * sizeof(P));
                ++checked;
            }
        }
    }
    return checked;
}
// The public FrameBuffer API exposes only const elements. Even an explicit
// std::move(buffer[i]) is const T&& and selects the copying overload; for
// move-only T it is ill-formed. No mutable self-alias enters the native
// relocation path through the supported public interface.
static_assert(std::is_same_v<decltype(std::declval<k::FrameBuffer<OrderedPayload>&>()[0]), const OrderedPayload&>);
static_assert(std::is_same_v<decltype(std::declval<k::FrameBuffer<OrderedPayload>&>().data()), const OrderedPayload*>);
static_assert(std::is_convertible_v<k::FrameBuffer<OrderedPayload>&, std::span<const OrderedPayload>>);
static_assert(!std::is_convertible_v<k::FrameBuffer<OrderedPayload>&, std::span<OrderedPayload>>);

// Constructor failure after fresh storage was allocated must roll back
// the unpublished buffer without moving any previously live payload.
std::size_t alias_constructor_rollback() {
    std::size_t checks = 0;
    for (std::size_t n = 1; n <= 128; ++n) {
        k::FrameBuffer<Payload> buffer;
        buffer.reserve(n);
        for (std::size_t i = 0; i < n; ++i)
            buffer.push_back(Payload(static_cast<int>(i)));
        const auto* original = buffer.data();
        const auto moves = Payload::moves;
        const auto count = blocks;
        const auto live = Payload::live;
        bool caught = false;
        try {
            Fail fail(1);
            buffer.push_back(buffer[0]);
        } catch (const std::bad_alloc&) {
            caught = true;
        }
        assert(caught && blocks == count && buffer.data() == original);
        assert(buffer.size() == n && buffer.capacity() == n);
        assert(Payload::moves == moves && Payload::live == live);
        verify(buffer, n);
        ++checks;
    }
    assert(Payload::live == 0);
    return checks;
}

std::size_t readonly_alias_regressions() {
    using P = OrderedPayload;
    using E = P::Event;
    std::size_t checked = 0;
    for (std::size_t n = 1; n <= 256; ++n) {
        P::count = 0;
        k::FrameBuffer<P> buffer;
        buffer.reserve(n);
        for (std::size_t i = 0; i < n; ++i)
            buffer.push_back(P(static_cast<int>(i)));
        const auto* original = buffer.data();
        P::count = 0;
        // Failed allocation precedes any copy or relocation of the old source.
        bool caught = false;
        try {
            Fail fail(0);
            buffer.push_back(std::move(buffer[0]));
        } catch (const std::bad_alloc&) {
            caught = true;
        }
        assert(caught && buffer.data() == original && buffer[0].id == 0);
        assert(buffer.size() == n && P::count == 0);
        ++checked;
        buffer.push_back(std::move(buffer[0]));
        assert(buffer.size() == n + 1 && buffer.capacity() == n + 1);
        assert(buffer.data() != original && P::count == 1 + 2 * n);
        P::check(0, E::Copy, 0);
        assert(P::events[0].source == reinterpret_cast<std::uintptr_t>(original));
        for (std::size_t i = 0; i < n; ++i) {
            P::check(1 + i, E::Move, static_cast<int>(i));
            P::check(1 + n + i, E::DestroyMoved, static_cast<int>(n - 1 - i));
            assert(buffer[i].id == static_cast<int>(i) && !buffer[i].moved);
            checked += 2;
        }
        assert(buffer[n].id == 0 && !buffer[n].moved);
        ++checked;
        P::count = 0;
        buffer.clear();
    }
    return checked;
}

// C++ allocation and alignment remain host obligations. These tests run
// the real allocator with a payload whose alignment exceeds max_align_t.
struct alignas(128) AlignedPayload {
    int value;
    explicit AlignedPayload(int x) noexcept : value(x) {}
    AlignedPayload(const AlignedPayload&) = delete;
    AlignedPayload(AlignedPayload&& x) noexcept : value(x.value) {
        x.value = -1;
    }
    ~AlignedPayload() noexcept = default;
};
std::size_t aligned_storage_regressions() {
    k::FrameBuffer<AlignedPayload> buffer;
    std::size_t checked = 0;
    for (std::size_t n = 1; n <= 72; ++n) {
        buffer.push_back(AlignedPayload(static_cast<int>(n)));
        const auto addr = reinterpret_cast<std::uintptr_t>(buffer.data());
        assert(addr % alignof(AlignedPayload) == 0);
        assert(buffer.size() == n && buffer.capacity() >= n);
        for (std::size_t i = 0; i < n; ++i)
            assert(buffer[i].value == static_cast<int>(i + 1));
        checked += n;
    }
    buffer.reserve(96);
    assert(reinterpret_cast<std::uintptr_t>(buffer.data()) % alignof(AlignedPayload) == 0);
    buffer.clear();
    assert(buffer.size() == 0 && buffer.capacity() == 96);
    return checked + 1;
}
// A const-reference copy is not necessarily observationally pure. This
// adversarial payload mutates a mutable source member, then throws. Our
// structural rollback does NOT assert deep semantic atomicity for it.
struct MutatingCopy {
    mutable unsigned changes = 0;
    int id;
    explicit MutatingCopy(int value) noexcept : id(value) {}
    MutatingCopy(const MutatingCopy& other) : id(other.id) {
        ++other.changes;
        throw std::bad_alloc{};
    }
    MutatingCopy(MutatingCopy&& other) noexcept : id(other.id) {}
    ~MutatingCopy() noexcept = default;
};
std::size_t mutating_const_copy_boundary() {
    k::FrameBuffer<MutatingCopy> buffer;
    buffer.push_back(MutatingCopy(17));
    const auto* old = buffer.data();
    const auto allocated = blocks;
    bool caught = false;
    try {
        buffer.push_back(buffer[0]);
    } catch (const std::bad_alloc&) {
        caught = true;
    }
    assert(caught && blocks == allocated && buffer.data() == old);
    assert(buffer.size() == 1 && buffer.capacity() == 1);
    assert(buffer[0].id == 17 && buffer[0].changes == 1);
    return 1;
}
} // namespace
void* operator new(std::size_t n) {
    return allocate(n);
}
void* operator new[](std::size_t n) {
    return allocate(n);
}
void operator delete(void* p) noexcept {
    release(p);
}
void operator delete[](void* p) noexcept {
    release(p);
}
void operator delete(void* p, std::size_t) noexcept {
    release(p);
}
void operator delete[](void* p, std::size_t) noexcept {
    release(p);
}

int main() {
    relocation_order();
    const auto indexed = indexed_relocation_traces();
    const auto alias_checks = readonly_alias_regressions();
    const auto aligned_checks = aligned_storage_regressions();
    const auto rollback_checks = alias_constructor_rollback();
    const auto mutating_copy_checks = mutating_const_copy_boundary();
    const auto initial = blocks;
    std::size_t rejected = 0;
    {
        k::FrameBuffer<Payload> buffer;
        verify(buffer, 0);
        for (std::size_t i = 0; i < 128; ++i) {
            Payload source(static_cast<int>(i));
            const auto baseline = blocks;
            const auto* old = buffer.data();
            const auto moves = Payload::moves;
            // Fail the buffer allocation and then the first owned payload
            // allocation. Both failures must retain all old identities.
            for (std::size_t budget = 0; budget < 2; ++budget) {
                bool caught = false;
                try {
                    Fail fail(budget);
                    buffer.push_back(source);
                } catch (const std::bad_alloc&) {
                    caught = true;
                }
                assert(caught && blocks == baseline && buffer.data() == old);
                assert(buffer.capacity() == i && Payload::moves == moves);
                verify(buffer, i);
                ++rejected;
            }
            buffer.push_back(source);
            assert(buffer.capacity() == i + 1 && Payload::moves == moves + i);
            verify(buffer, i + 1);
        }
        const auto old = reinterpret_cast<std::uintptr_t>(buffer.data());
        const auto* child = buffer[0].child.get();
        // Self-aliasing const-reference append must copy before relocation.
        buffer.push_back(buffer[0]);
        assert(buffer[128].id == 0 && *buffer[128].child == 0);
        assert(buffer[0].child.get() == child && buffer[128].child.get() != child);
        assert(reinterpret_cast<std::uintptr_t>(buffer.data()) != old);
        buffer.pop_back();
        verify(buffer, 128);
        const auto* retained = buffer.data();
        const auto baseline = blocks;
        {
            bool caught = false;
            try {
                Fail fail(0);
                buffer.push_back(buffer[0]);
            } catch (const std::bad_alloc&) {
                caught = true;
            }
            assert(caught && blocks == baseline && buffer.data() == retained);
            ++rejected;
        }
        verify(buffer, 128);
        {
            bool caught = false;
            try {
                Fail fail(0);
                buffer.reserve(256);
            } catch (const std::bad_alloc&) {
                caught = true;
            }
            assert(caught && blocks == baseline && buffer.data() == retained);
            ++rejected;
        }
        buffer.reserve(256);
        verify(buffer, 128);
        assert(buffer.capacity() == 256 && buffer[0].child.get() == child);
        const auto* reserved = buffer.data();
        buffer.reserve(7);
        assert(buffer.data() == reserved && buffer.capacity() == 256);
        buffer.clear();
        assert(buffer.size() == 0 && buffer.data() == reserved && Payload::live == 0);
        bool caught = false;
        try {
            buffer.pop_back();
        } catch (const k::InvalidFrameAccess&) {
            caught = true;
        }
        assert(caught);
        ++rejected;
        caught = false;
        try {
            (void)buffer[0];
        } catch (const k::InvalidFrameAccess&) {
            caught = true;
        }
        assert(caught);
        ++rejected;
        caught = false;
        try {
            buffer.reserve(k::FrameBuffer<Payload>::max_size() + 1);
        } catch (const std::bad_array_new_length&) {
            caught = true;
        }
        assert(caught && buffer.data() == reserved && buffer.capacity() == 256);
        ++rejected;
        buffer.push_back(Payload(0));
        verify(buffer, 1);
    }
    assert(blocks == initial && Payload::live == 0);
    // Over-aligned allocation uses the standard allocator's aligned path.
    struct alignas(128) Aligned {
        int value;
    };
    k::FrameBuffer<Aligned> aligned;
    aligned.push_back(Aligned{42});
    assert(aligned[0].value == 42);
    std::cout << "FrameBuffer: " << rejected << " refusals; " << alias_checks << " read-only alias, " << aligned_checks
              << " aligned-storage; " << rollback_checks << " alias-rollback; " << mutating_copy_checks
              << " mutable-copy-boundary; " << indexed
              << " indexed lifetime events; exact growth, aliasing, lifetime and span checks passed\n";
}
