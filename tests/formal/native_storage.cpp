// Regression tests of the exact native Box and standard-library contracts
// used by NativeOwnedStorage and NativeContainers. Not an implementation
// refinement proof; exercise successful and exceptional execution paths.
#include "cppl/kernel/box.hpp"

#include <algorithm>
#include <array>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <iostream>
#include <map>
#include <span>
#include <stdexcept>
#include <utility>
#include <variant>
#include <vector>

namespace k = cppl::kernel;
namespace {
struct Payload {
    static inline int live = 0;
    static inline bool fail_copy = false;
    int value;
    explicit Payload(int n) : value(n) {
        ++live;
    }
    Payload(const Payload& other) : value(other.value) {
        if (fail_copy)
            throw std::runtime_error("copy failed");
        ++live;
    }
    Payload(Payload&& other) noexcept : value(other.value) {
        ++live;
    }
    ~Payload() noexcept {
        --live;
    }
    friend bool operator==(const Payload&, const Payload&) = default;
};
void box_transitions() {
    assert(Payload::live == 0);
    {
        k::Box<Payload> a{Payload{42}};
        k::Box<Payload> b{a};
        assert(a == b);
        assert(a.operator->() != b.operator->());
        assert(&*a == &a.get());
        assert(Payload::live == 2);
        k::Box<Payload> c{Payload{7}};
        Payload::fail_copy = true;
        try {
            c = a;
            assert(false);
        } catch (const std::runtime_error&) {
        }
        assert(c->value == 7 && a->value == 42 && Payload::live == 3);
        try {
            k::Box<Payload> rejected{a};
            assert(false);
        } catch (const std::runtime_error&) {
        }
        assert(Payload::live == 3);
        const auto* old = a.operator->();
        const auto& alias = a;
        a = alias; // must not copy, even while copying is configured to fail
        assert(a.operator->() == old && a->value == 42);
        Payload::fail_copy = false;
        c = a;
        assert(c == a && c.operator->() != a.operator->());
        assert(Payload::live == 3);
        const auto* transferred = b.operator->();
        k::Box<Payload> moved{std::move(b)};
        assert(b.get_if() == nullptr && moved.operator->() == transferred);
        c = std::move(moved);
        assert(moved.get_if() == nullptr && c.operator->() == transferred);
        assert(Payload::live == 2);
        auto& move_alias = c;
        c = std::move(move_alias);
        assert(c.operator->() == transferred && c->value == 42);
        // A live moved-from slot can be restored by assignment.
        b = a;
        assert(b == a && b.operator->() != a.operator->());
        assert(Payload::live == 3);
        try {
            k::Box<Payload> scoped{Payload{99}};
            assert(Payload::live == 4);
            throw std::runtime_error("scope exit");
        } catch (const std::runtime_error&) {
        }
        assert(Payload::live == 3);
    }
    assert(Payload::live == 0);
}
void vector_transitions() {
    std::vector<k::Box<Payload>> v;
    v.reserve(4);
    v.emplace_back(Payload{1});
    const auto* first = &v[0];
    v.emplace_back(Payload{2});
    assert(&v[0] == first);
    assert(v.size() == 2 && v[0]->value == 1 && v[1]->value == 2);
    const auto larger = v.capacity() + 1;
    v.reserve(larger);
    assert(v.capacity() >= larger && v[0]->value == 1 && v[1]->value == 2);
    // Do not dereference the old, invalidated element reference.
    v.pop_back();
    assert(v.size() == 1 && v[0]->value == 1);
    v.emplace_back(Payload{3});
    assert(v[1]->value == 3);
    Payload::fail_copy = true;
    try {
        v.push_back(v.front());
        assert(false);
    } catch (const std::runtime_error&) {
    }
    assert(v.size() == 2 && v[0]->value == 1 && v[1]->value == 3);
    Payload::fail_copy = false;
    v.clear();
    assert(v.empty() && Payload::live == 0);
}
void map_transitions() {
    std::map<unsigned, long long> coefficients;
    assert(coefficients[9] == 0);
    coefficients[9] += 12;
    auto held = coefficients.find(9);
    const auto* held_value = &held->second;
    auto [first, inserted] = coefficients.try_emplace(3, -12);
    assert(inserted && first->second == -12);
    auto [same, duplicate] = coefficients.try_emplace(9, 999);
    assert(!duplicate && same->second == 12 && &same->second == held_value);
    coefficients[9] -= 12;
    assert(*held_value == 0);
    assert(coefficients.begin()->first == 3);
    coefficients.erase(3);
    assert(held == coefficients.find(9) && held->second == 0);
    coefficients.erase(9);
    assert(coefficients.find(9) == coefficients.end());
    // Never use held after erasing its node.
}
std::size_t map_order_transitions() {
    // Native map order is independent of the order in which the Builder
    // registered variables, including a reused low index and a late new one.
    using Key = std::uint32_t;
    using Row = std::pair<Key, long long>;
    const std::array<Row, 4> expected{{{1, -5}, {3, 7}, {6, -4}, {9, 2}}};
    std::array<unsigned, 4> order{0, 1, 2, 3};
    std::size_t cases = 0;
    do {
        std::map<Key, long long> rows;
        for (auto index : order) {
            const auto [key, value] = expected[index];
            const auto [node, inserted] = rows.try_emplace(key, value);
            assert(inserted && node->second == value);
        }
        assert(rows.size() == expected.size());
        std::vector<Row> emitted;
        for (const auto& [key, value] : rows)
            emitted.emplace_back(key, value);
        assert(std::equal(emitted.begin(), emitted.end(), expected.begin(), expected.end()));
        auto held = rows.find(6);
        assert(held != rows.end());
        const auto* address = &held->second;
        rows[6] = 100;
        assert(&held->second == address && held->second == 100);
        rows.erase(1);
        assert(&held->second == address && held->second == 100);
        auto [added, inserted] = rows.try_emplace(1, -5);
        assert(inserted && added->second == -5 && &held->second == address);
        // Never use a reference after removing its node, even if a later
        // insertion happens to reuse the same physical address.
        rows.erase(6);
        assert(rows.try_emplace(6, -4).second);
        assert(rows.find(6)->second == -4);
        ++cases;
    } while (std::next_permutation(order.begin(), order.end()));
    // Intermediate checked arithmetic depends on iteration order. In the
    // native order the negative coefficient is visited before the positive.
    __extension__ using Wide = __int128;
    __extension__ using WideUnsigned = unsigned __int128;
    const Wide max = static_cast<Wide>((WideUnsigned{1} << 127) - 1);
    Wide sum = max;
    const std::map<Key, Wide> contributions{{9, 1}, {3, -1}};
    for (const auto& [key, value] : contributions) {
        (void)key;
        Wide next = 0;
        assert(!__builtin_add_overflow(sum, value, &next));
        sum = next;
    }
    assert(sum == max);
    Wide overflow = 0;
    assert(__builtin_add_overflow(max, Wide{1}, &overflow));
    // A span of a reserved live prefix still denotes the prefix after a
    // non-reallocating push/pop. The span is discarded before reallocation.
    std::vector<int> prefix;
    prefix.reserve(4);
    prefix.push_back(1);
    prefix.push_back(2);
    {
        const std::span<const int> view(prefix);
        prefix.push_back(3);
        assert(view.size() == 2 && view[0] == 1 && view[1] == 2);
        prefix.pop_back();
        assert(view.data() == prefix.data() && view[1] == 2);
    }
    prefix.reserve(prefix.capacity() + 1);
    assert(prefix[0] == 1 && prefix[1] == 2);
    return cases;
}
void discriminated_results() {
    std::variant<int, long> v{std::in_place_index<0>, 7};
    assert(v.index() == 0 && *std::get_if<int>(&v) == 7);
    assert(std::get_if<long>(&v) == nullptr);
    try {
        (void)std::get<long>(v);
        assert(false);
    } catch (const std::bad_variant_access&) {
    }
    v.emplace<1>(8L);
    assert(v.index() == 1 && *std::get_if<long>(&v) == 8);
    std::expected<int, int> value{42};
    std::expected<int, int> error{std::unexpected(7)};
    assert(value.has_value() && *value == 42);
    assert(!error.has_value() && error.error() == 7);
}
} // namespace
int main() {
    box_transitions();
    vector_transitions();
    map_transitions();
    std::cout << map_order_transitions() << " map-order permutations plus overflow and span edges passed\n";
    discriminated_results();
}
