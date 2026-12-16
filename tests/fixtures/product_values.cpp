// std::pair and std::tuple followed component by component (SPEC.md Annex J.6):
// constructed, made, converted, copied, returned, passed and decomposed, read and
// written by name and through `std::get`, as members of a struct and as
// storage a reference designates. The twin in negative/twins/product_values.cpp
// claims that a write through `std::get` leaves the component as it was.
#include <array>
#include <cstdio>
#include <tuple>
#include <utility>

struct Point {
    int x;
    int y;
};

struct Window {
    std::pair<int, int> rows;
    std::tuple<int, bool> mark;
    int depth;
};

verified int difference(std::pair<int, int> ends)
    expects (0 <= ends.first && ends.first <= ends.second)
    ensures (result == ends.second - ends.first)
{
    return std::get<1>(ends) - std::get<0>(ends);
}

verified std::pair<int, int> ordered(int a, int b)
    ensures (result.first <= result.second && (result.first == a || result.first == b))
{
    if (b < a) {
        return {b, a};
    }
    return std::make_pair(a, b);
}

verified int rewritten(int a, int b)
    expects (0 <= b && b < 100)
    ensures (result == b + 7)
{
    std::pair<int, int> held(a, b);
    held.first = 3;
    std::get<0>(held) += 4;
    return std::get<0>(held) + held.second;
}

verified long widened(int a, int b)
    ensures (result == a)
{
    std::pair<long, long> wide = std::make_pair(a, b);
    return wide.first;
}

// The default constructor zeroes each component.
verified int blank()
    ensures (result == 0)
{
    std::pair<int, int> none;
    std::tuple<int, Point> empty{};
    return none.first + none.second + std::get<0>(empty) + std::get<1>(empty).y;
}

verified int picked(int a, bool chosen, int x, int y)
    ensures (result == (chosen ? a : y))
{
    const std::tuple<int, bool, Point> entry{a, chosen, Point{x, y}};
    const auto copy = entry;
    return std::get<bool>(copy) ? std::get<0>(copy) : std::get<Point>(copy).y;
}

verified int unpacked(int a, int b)
    ensures (result == b)
{
    auto [first, second] = std::make_tuple(a, b);
    first = 0;
    return second + first;
}

verified int nested(int a, int b)
    ensures (result == b)
{
    std::tuple<std::pair<int, int>, int> held(std::make_pair(a, b), 5);
    auto& inner = std::get<0>(held);
    inner.first = 1;
    return std::get<0>(held).second;
}

verified int windowed(int low, int high)
    ensures (result == high)
{
    Window window{{low, high}, {4, true}, 2};
    window.rows.first = 9;
    std::get<0>(window.mark) = 1;
    return std::get<1>(window.mark) ? window.rows.second : 0;
}

verified void shift(std::pair<int, int>& ends)
    expects (ends.first < 1000)
    ensures (ends.first == old(ends.first) + 1 && ends.second == old(ends.second))
{
    ++ends.first;
}

verified int shifted(int from)
    expects (0 <= from && from < 1000)
    ensures (result == from + 1)
{
    std::pair<int, int> ends{from, 0};
    shift(ends);
    return ends.first + ends.second;
}

verified int measured(int a, int b)
    expects (0 <= a && a <= b)
    ensures (result == b - a)
{
    return difference({a, b});
}

verified int counted(int n)
    expects (0 <= n && n < 100)
    ensures (result == n)
{
    std::pair<int, int> state{0, 0};
    while (state.first < n)
        invariant (state.first >= 0 && state.first <= n && state.second == state.first)
    {
        state.first = state.first + 1;
        std::get<1>(state) = state.second + 1;
    }
    return state.second;
}

verified int element(std::array<int, 3> row)
    ensures (result == row[1])
{
    auto [head, middle, tail] = row;
    head = 0;
    tail = 0;
    return middle + head + tail + (std::get<2>(row) - row[2]);
}

int main() {
    std::pair<int, int> ends{5, 6};
    shift(ends);
    std::printf("%d %d %d %ld %d %d\n", difference({2, 9}), ordered(8, 3).first, rewritten(1, 2), widened(6, 7),
                blank(), picked(1, true, 2, 3));
    std::printf("%d %d %d %d %d\n", unpacked(1, 2), nested(3, 4), windowed(5, 6), shifted(7), measured(3, 8));
    std::printf("%d %d %d\n", counted(9), element({1, 2, 3}), ends.first);
    return 0;
}
