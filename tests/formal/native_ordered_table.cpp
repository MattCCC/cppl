// Exercise the exact production table, not a reconstruction of its algorithm.
// Exhaustive small shapes plus bounded randomized and large monotone workloads.
#include "cppl/kernel/ordered_table.hpp"

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <new>
#include <string>
#include <utility>
#include <vector>

namespace {
using cppl::kernel::detail::OrderedTable;
using Key = std::uint32_t;
using Value = __int128_t;
using Table = OrderedTable<Key, Value>;
using Oracle = std::map<Key, Value>;
std::size_t live = 0, allocations = 0, remaining = 0;
bool fault = false;
std::uint64_t cases = 0;
void* allocate(std::size_t n) {
    if (fault) {
        if (remaining == 0)
            throw std::bad_alloc{};
        --remaining;
    }
    void* p = std::malloc(n == 0 ? 1 : n);
    if (!p)
        throw std::bad_alloc{};
    ++live;
    ++allocations;
    return p;
}
void release(void* p) noexcept {
    if (p) {
        assert(live);
        --live;
        std::free(p);
    }
}
struct Fault {
    explicit Fault(std::size_t budget) {
        assert(!fault);
        remaining = budget;
        fault = true;
    }
    ~Fault() {
        fault = false;
    }
    Fault(const Fault&) = delete;
    Fault& operator=(const Fault&) = delete;
};
void equivalent(const Table& a, const Oracle& b) {
    assert(a.invariant());
    assert(a.empty() == b.empty());
    auto i = a.begin();
    for (const auto& row : b) {
        assert(i != a.end() && *i == row);
        ++i;
    }
    assert(i == a.end());
    ++cases;
}
void exhaustive() {
    std::array<Key, 5> order{0, 1, 2, 3, std::numeric_limits<Key>::max()};
    do {
        Table t;
        Oracle ref;
        for (Key k : order) {
            assert(t.emplace(k, k).second == ref.emplace(k, k).second);
            equivalent(t, ref);
        }
        std::array<Key, 5> erases{0, 1, 2, 3, std::numeric_limits<Key>::max()};
        do {
            Table a = t;
            Oracle b = ref;
            equivalent(a, b);
            for (Key k : erases) {
                assert(a.erase(k) == (b.erase(k) != 0));
                equivalent(a, b);
                assert(!a.erase(k));
                ++cases;
            }
        } while (std::next_permutation(erases.begin(), erases.end()));
    } while (std::next_permutation(order.begin(), order.end()));
}
std::uint64_t random_word(std::uint64_t& s) {
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    return s;
}
void random_mixed() {
    for (std::uint64_t seed : {1ULL, 0xdeadbeefULL, 0x123456789abcdefULL, 0x8000000000000000ULL}) {
        Table a;
        Oracle b;
        for (unsigned i = 0; i < 50000; ++i) {
            const auto v = random_word(seed);
            const Key k = static_cast<Key>((v >> 8) % 2048);
            const Value x = static_cast<Value>(v) - (Value{1} << 63);
            switch (v % 6) {
                case 0: {
                    auto r = a.emplace(k, x);
                    auto s = b.emplace(k, x);
                    assert(r.second == s.second && *r.first == *s.first);
                    break;
                }
                case 1:
                    assert(a.erase(k) == (b.erase(k) != 0));
                    break;
                case 2:
                    a[k] = x;
                    b[k] = x;
                    break;
                case 3: {
                    auto r = a.find(k);
                    auto s = b.find(k);
                    assert((r == a.end()) == (s == b.end()));
                    if (s != b.end())
                        assert(*r == *s);
                    break;
                }
                case 4:
                    a[k] += 1;
                    b[k] += 1;
                    break;
                default: {
                    auto r = a.try_emplace(k, x);
                    auto s = b.try_emplace(k, x);
                    assert(r.second == s.second && *r.first == *s.first);
                    break;
                }
            }
            ++cases;
            if ((i & 127) == 0)
                equivalent(a, b);
        }
        equivalent(a, b);
        Table copy = a;
        equivalent(copy, b);
        auto& same = copy;
        copy = same;
        equivalent(copy, b);
        Table moved = std::move(copy);
        equivalent(moved, b);
        assert(copy.empty());
        auto& alias = moved;
        moved = std::move(alias);
        equivalent(moved, b);
        copy = std::move(moved);
        equivalent(copy, b);
        assert(moved.empty());
    }
}
void stress() {
    constexpr Key n = 100000;
    for (bool reverse : {false, true}) {
        Table a;
        Oracle b;
        for (Key i = 0; i < n; ++i) {
            Key k = reverse ? n - 1 - i : i;
            assert(a.emplace(k, k).second);
            b.emplace(k, k);
            ++cases;
        }
        equivalent(a, b);
        // A degenerate tree would have height n; AVL must be logarithmic.
        assert(a.tree_height() <= 2 * 17);
        auto held = a.find(n / 2);
        const auto* address = std::addressof(*held);
        for (Key i = 0; i < n; ++i)
            if (i != n / 2) {
                assert(a.erase(i));
                b.erase(i);
                ++cases;
                if ((i & 8191) == 0)
                    equivalent(a, b);
            }
        assert(std::addressof(*a.find(n / 2)) == address && held->second == n / 2);
        equivalent(a, b);
        assert(a.erase(n / 2));
        assert(a.empty());
    }
}
struct ThrowCompare {
    static inline int budget = -1, calls = 0;
    bool operator()(Key a, Key b) const {
        ++calls;
        if (budget == 0)
            throw 17;
        if (budget > 0)
            --budget;
        return a < b;
    }
};
void exceptions() {
    Table t;
    Oracle b;
    for (Key i = 0; i < 63; ++i) {
        t.emplace(i, i);
        b.emplace(i, i);
    }
    const auto baseline = live;
    try {
        Fault f(0);
        (void)t.emplace(99, 1);
        assert(false);
    } catch (const std::bad_alloc&) {
    }
    assert(live == baseline);
    equivalent(t, b);
    {
        Fault f(0);
        assert(!t.emplace(1, 99).second);
        assert(t[1] == 1);
        assert(t.erase(0));
    }
    b.erase(0);
    equivalent(t, b);
    Table target;
    target.emplace(100, 77);
    const auto before = live;
    for (std::size_t i = 0; i < b.size(); ++i) {
        try {
            Fault f(i);
            target = t;
            assert(false);
        } catch (const std::bad_alloc&) {
        }
        assert(live == before && target.invariant() && target.begin()->first == 100);
        equivalent(t, b);
        ++cases;
    }
    target = t;
    equivalent(target, b);
    // Comparator exceptions must precede any mutation, including erase.
    OrderedTable<Key, Value, ThrowCompare> c;
    for (Key i = 0; i < 31; ++i)
        c.emplace(i, i);
    for (bool erase : {false, true}) {
        bool succeeded = false;
        for (int budget = 0; budget < 32; ++budget) {
            ThrowCompare::budget = budget;
            try {
                if (erase)
                    assert(c.erase(29));
                else
                    assert(c.emplace(99, 99).second);
                succeeded = true;
            } catch (int e) {
                assert(e == 17);
            }
            ThrowCompare::budget = -1;
            assert(c.invariant());
            if (succeeded)
                break;
            assert(c.find(29) != c.end() && c.find(99) == c.end());
            ++cases;
        }
        assert(succeeded);
        if (!erase)
            assert(c.erase(99));
    }
    // Same typed-key and pair-value usage as the Builder; ownership stays
    // attached to the original node when unrelated nodes are rotated away.
    OrderedTable<std::string, std::pair<Value, Value>> ranges;
    assert(ranges.try_emplace("a", Value{-4}, Value{8}).second);
    assert(!ranges.try_emplace("a", Value{0}, Value{0}).second);
    assert(ranges.find("a")->second.first == -4);
    assert(ranges.invariant());
    OrderedTable<Key, Value> bounds;
    const auto max = std::numeric_limits<Value>::max(), min = std::numeric_limits<Value>::min();
    bounds.emplace(0, min);
    bounds.emplace(std::numeric_limits<Key>::max(), max);
    assert(bounds.begin()->second == min && bounds.find(std::numeric_limits<Key>::max())->second == max);
    assert(bounds.invariant());
}
struct CountingLess {
    static inline std::size_t comparisons = 0;
    bool operator()(Key a, Key b) const noexcept {
        ++comparisons;
        return a < b;
    }
};
void complexity_and_payloads() {
    OrderedTable<Key, Value, CountingLess> a;
    constexpr Key n = 32768;
    CountingLess::comparisons = 0;
    const auto alloc_before = allocations;
    for (Key i = 0; i < n; ++i)
        assert(a.emplace(i, i).second);
    assert(allocations - alloc_before == n); // exactly one node allocation per insertion
    assert(CountingLess::comparisons < static_cast<std::size_t>(n) * 64);
    const auto height = a.tree_height();
    assert(height <= 30);
    const auto count = allocations;
    CountingLess::comparisons = 0;
    for (Key i = 0; i < n; ++i) {
        assert(a.find(i)->second == i);
        assert(!a.emplace(i, -1).second);
    }
    assert(CountingLess::comparisons < static_cast<std::size_t>(n) * 128 && allocations == count);
    const auto cmp = CountingLess::comparisons;
    Key seen = 0;
    for (const auto& row : a) {
        assert(row.first == seen++);
    }
    assert(seen == n && CountingLess::comparisons == cmp && allocations == count);
    for (Key i = 0; i < n; ++i)
        assert(a.erase(i));
    assert(a.empty() && allocations == count);
    cases += 5 * n;

    // Nontrivial keys and values: allocations can fail inside key or payload
    // construction, not only while allocating the tree node itself.
    using Payload = std::vector<std::string>;
    OrderedTable<std::string, Payload> t;
    const std::string first(100, 'a'), next(100, 'b');
    const Payload payload{std::string(100, 'x'), std::string(120, 'y')};
    assert(t.emplace(first, payload).second);
    const auto baseline = live;
    const auto prior = allocations;
    {
        auto copy = t;
        assert(copy.emplace(next, payload).second);
    }
    const auto attempts = allocations - prior;
    assert(live == baseline && attempts > 2);
    bool completed = false;
    for (std::size_t i = 0; i <= attempts; ++i) {
        try {
            Fault f(i);
            assert(t.emplace(next, payload).second);
            completed = true;
        } catch (const std::bad_alloc&) {
        }
        assert(t.invariant() && t.find(first)->second == payload);
        if (completed)
            break;
        assert(t.find(next) == t.end() && live == baseline);
        ++cases;
    }
    assert(completed && t.find(next)->second == payload);
    const auto baseline_copy = live;
    OrderedTable<std::string, Payload> dest;
    std::size_t copy_attempts = 0;
    for (; copy_attempts < 64; ++copy_attempts) {
        try {
            Fault f(copy_attempts);
            dest = t;
            break;
        } catch (const std::bad_alloc&) {
            assert(dest.empty() && live == baseline_copy);
        }
        ++cases;
    }
    assert(copy_attempts < 64 && dest.invariant() && dest.find(first)->second == payload &&
           dest.find(next)->second == payload);
    assert(std::addressof(*dest.find(first)) != std::addressof(*t.find(first)));
}
// No extra move or copy is required to construct the mapped payload.
struct InPlaceOnly {
    static inline unsigned constructed = 0, destroyed = 0;
    int value;
    explicit InPlaceOnly(int n) : value(n) {
        if (n < 0)
            throw 19;
        ++constructed;
    }
    InPlaceOnly(const InPlaceOnly&) = delete;
    InPlaceOnly(InPlaceOnly&&) = delete;
    ~InPlaceOnly() noexcept {
        ++destroyed;
    }
};
// The key already owns storage when construction of the mapped value fails.
// A partially formed pair must destroy the key and release the node.
void throwing_value_releases_key() {
    OrderedTable<std::string, InPlaceOnly> table;
    const auto baseline = live;
    try {
        std::string key(4096, 'k');
        assert(live > baseline);
        (void)table.try_emplace(std::move(key), -1);
        assert(false);
    } catch (int error) {
        assert(error == 19);
    }
    assert(table.empty() && table.invariant());
    assert(live == baseline);
    ++cases;
}

void in_place_and_iterator() {
    {
        OrderedTable<Key, InPlaceOnly> t;
        auto a = t.try_emplace(2, 20);
        assert(a.second && a.first->second.value == 20);
        assert(!t.try_emplace(2, -1).second);
        try {
            (void)t.try_emplace(3, -1);
            assert(false);
        } catch (int e) {
            assert(e == 19);
        }
        assert(t.invariant() && t.find(3) == t.end());
        auto b = t.try_emplace(1, 10);
        assert(b.second);
        auto c = t.try_emplace(3, 30);
        assert(c.second);
        assert(InPlaceOnly::constructed == 3 && InPlaceOnly::destroyed == 0);
        assert(t.erase(2));
        assert(c.first->second.value == 30 && b.first->second.value == 10);
        assert(InPlaceOnly::destroyed == 1 && t.invariant());
    }
    assert(InPlaceOnly::constructed == 3 && InPlaceOnly::destroyed == 3);
    cases += 10;
    for (Key anchor = 0; anchor < 32; ++anchor) {
        Table t;
        Oracle ref;
        t.emplace(anchor, anchor);
        ref.emplace(anchor, anchor);
        const auto held = t.find(anchor);
        const auto* address = std::addressof(*held);
        for (Key key = 0; key < 64; ++key)
            if (key != anchor) {
                t.emplace(key, key);
                ref.emplace(key, key);
            }
        for (Key key = 0; key < 64; ++key) {
            if (key != anchor && key % 3 != 0) {
                assert(t.erase(key));
                ref.erase(key);
            }
            auto iter = held;
            auto expected = ref.find(anchor);
            while (expected != ref.end()) {
                assert(iter != t.end() && *iter == *expected);
                ++iter;
                ++expected;
            }
            assert(iter == t.end() && std::addressof(*held) == address && t.invariant());
            ++cases;
        }
    }
}
void exact_comparator_failures() {
    using T = OrderedTable<Key, Value, ThrowCompare>;
    T base;
    for (Key i = 0; i < 32; ++i)
        base.emplace(2 * i, i);
    // Every throwing comparison on every path leaves the same old tree.
    for (Key key = 0; key <= 65; ++key) {
        ThrowCompare::calls = 0;
        const bool present = base.find(key) != base.end();
        const auto count = ThrowCompare::calls;
        for (int operation = 0; operation < 3; ++operation)
            for (int budget = 0; budget <= count; ++budget) {
                T t = base;
                const auto live_before = live;
                const auto alloc_before = allocations;
                bool threw = false, flag = false;
                ThrowCompare::calls = 0;
                ThrowCompare::budget = budget;
                try {
                    if (operation == 0)
                        flag = t.find(key) != t.end();
                    else if (operation == 1)
                        flag = t.try_emplace(key, 99).second;
                    else
                        flag = t.erase(key);
                } catch (int e) {
                    assert(e == 17);
                    threw = true;
                }
                ThrowCompare::budget = -1;
                assert(threw == (budget < count));
                if (threw) {
                    assert(live == live_before && allocations == alloc_before);
                    auto i = t.begin();
                    for (const auto& row : base) {
                        assert(i != t.end() && *i == row);
                        ++i;
                    }
                    assert(i == t.end());
                } else {
                    assert(ThrowCompare::calls == count);
                    assert(flag == (operation == 1 ? !present : present));
                    assert((t.find(key) != t.end()) == (operation == 1 || (operation == 0 && present)));
                }
                assert(t.invariant());
                ++cases;
            }
    }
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
    const auto baseline = live;
    exhaustive();
    random_mixed();
    stress();
    exceptions();
    complexity_and_payloads();
    throwing_value_releases_key();
    in_place_and_iterator();
    exact_comparator_failures();
    assert(live == baseline);
    std::cout << cases << " ordered table checks; " << allocations << " observed allocations; no retained nodes\n";
}
