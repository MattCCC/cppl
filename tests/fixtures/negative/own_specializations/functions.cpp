// SPEC: STDMODEL-001, DECLCOVER-031
// Specializations of one function or one member of what the library gives. Its
// other functions call each as they would the original, so no claim of the unit
// stands, one of a function that calls none of them included.
#include <algorithm>
#include <array>
#include <cstddef>
#include <optional>
#include <type_traits>
#include <utility>

enum class Own : unsigned { A, B };

struct Pair {
    unsigned first;
    unsigned second;
};

template <> constexpr std::size_t std::array<Own, 3>::size() const noexcept {
    return 7u;
}

template <> constexpr const unsigned& std::max<unsigned>(const unsigned& a, const unsigned&) {
    return a;
}

template <> constexpr Pair&& std::forward<Pair>(std::remove_reference_t<Pair>& given) noexcept {
    given.first = 9u;
    return static_cast<Pair&&>(given);
}

// Declared here and defined in another unit, it is the program's all the same.
template <> void std::swap<unsigned>(unsigned& a, unsigned& b) noexcept;

verified std::size_t holds_three(const std::array<Own, 3>& three)
    ensures (result == 3u)
{
    return three.size();
}

verified unsigned greater(unsigned a, unsigned b)
    ensures (result >= a && result >= b)
{
    return std::max(a, b);
}

// `std::optional` forwards what it is given.
verified unsigned holds_what_it_is_given()
    ensures (result == 1u)
{
    const std::optional<Pair> held(Pair{1u, 2u});
    return held->first;
}

verified unsigned same(unsigned a)
    ensures (result == a)
{
    return a;
}
