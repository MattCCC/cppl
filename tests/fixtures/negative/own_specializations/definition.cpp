// SPEC: STDMODEL-001
// `<utility>` declares `std::array` and defines no such class. One the program
// defines under the declaration is the program's.
#include <cstddef>
#include <utility>

template <class T, std::size_t N> struct std::array {
    T elements[N];
    constexpr std::size_t size() const {
        return 7u;
    }
};

verified std::size_t holds_two(const std::array<unsigned, 2>& two)
    ensures (result == 2u)
{
    return two.size();
}
