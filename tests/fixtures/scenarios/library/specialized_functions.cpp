// SPEC: STDMODEL-001, DECLCOVER-031
// REFUSED: specializes what the standard library gives, whose other functions call it
// A program that specializes one member or one function template of the
// library's says itself what a call of it does, and with it what the library's
// other functions do that call it. What the library promises of any of them
// holds no longer.
#include <algorithm>
#include <array>
#include <cstddef>
#include <optional>
#include <type_traits>
#include <utility>
#include <vector>

enum class Own : unsigned { A, B };

struct Pair {
    unsigned first;
    unsigned second;
};

template <> constexpr std::size_t std::array<Own, 3>::size() const noexcept {
    return 7u;
}

template <> constexpr std::size_t std::vector<short>::size() const noexcept {
    return 7u;
}

template <> constexpr bool std::vector<short>::empty() const noexcept {
    return false;
}

template <> constexpr const unsigned& std::max<unsigned>(const unsigned& a, const unsigned&) {
    return a;
}

template <> constexpr std::remove_reference_t<Pair&>&& std::move<Pair&>(Pair& given) noexcept {
    given.first = 9u;
    return static_cast<Pair&&>(given);
}

template <> constexpr Pair&& std::forward<Pair>(std::remove_reference_t<Pair>& given) noexcept {
    given.first = 9u;
    return static_cast<Pair&&>(given);
}

verified std::size_t false_size_of_an_array()
    ensures (result == 3u)
{
    const std::array<Own, 3> three{};
    return three.size();
}

verified std::size_t false_size_of_none()
    ensures (result == 0u)
{
    const std::vector<short> none;
    return none.size();
}

verified bool false_empty()
    ensures (result == true)
{
    const std::vector<short> none;
    return none.empty();
}

verified unsigned false_greatest(unsigned a, unsigned b)
    ensures (result >= a && result >= b)
{
    return std::max(a, b);
}

verified unsigned false_moved_as_it_was()
    ensures (result == 1u)
{
    Pair held{1u, 2u};
    const Pair taken = std::move(held);
    return taken.first;
}

verified unsigned false_forwarded_as_it_was()
    ensures (result == 1u)
{
    const std::optional<Pair> held(Pair{1u, 2u});
    return held.value().first;
}
