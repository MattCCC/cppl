// `==` and `!=` between two arrays, pairs or tuples (SPEC.md Annex J.1, J.6):
// whether every component is equal, in a body and in a clause, where an operand
// may be a construction from its components. The twin in
// negative/twins/product_equality.cpp claims that two pairs whose first
// components are equal are equal.
#include <array>
#include <cstdio>
#include <tuple>
#include <utility>

enum class Tone { low, high };

verified bool same_row(std::array<int, 3> a, std::array<int, 3> b)
    ensures (result == (a[0] == b[0] && a[1] == b[1] && a[2] == b[2]))
{
    return a == b;
}

verified int rewritten(int a)
    expects (a < 7)
    ensures (result == 1)
{
    std::array<int, 3> row{a, 2, 3};
    const std::array<int, 3> before = row;
    if (row != before) {
        return 0;
    }
    row[0] = 7;
    return row == before ? 0 : 1;
}

// Each component is compared at the type C++ promotes it to.
verified bool differs(std::pair<int, short> a, std::pair<int, short> b)
    ensures (result == (a.first != b.first || a.second != b.second))
{
    return a != b;
}

verified std::pair<int, int> exchanged(int a, int b)
    ensures (result == std::make_pair(b, a))
{
    return {b, a};
}

verified int restored(std::pair<int, int>& ends)
    ensures (ends == old(ends) && result == ends.second)
{
    const std::pair<int, int> kept = ends;
    ends.first = 0;
    ends = kept;
    return ends.second;
}

verified int matched(std::tuple<int, std::pair<bool, Tone>> entry, int a)
    ensures (result == 0 || (std::get<0>(entry) == a && std::get<1>(entry).second == Tone::high))
{
    const std::tuple<int, std::pair<bool, Tone>> wanted(a, std::make_pair(true, Tone::high));
    if (entry == wanted) {
        return 1;
    }
    return 0;
}

int main() {
    std::pair<int, int> ends{5, 6};
    std::printf("%d %d %d %d\n", same_row({1, 2, 3}, {1, 2, 3}), same_row({1, 2, 3}, {1, 2, 4}), rewritten(1),
                differs({1, 2}, {1, 3}));
    std::printf("%d %d %d %d\n", exchanged(8, 9).first, restored(ends), matched({4, {true, Tone::high}}, 4),
                matched({4, {false, Tone::high}}, 4));
    return 0;
}
