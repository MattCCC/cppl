// What std::optional and std::variant are read by besides their state and a
// payload: a comparison, a payload or a value given in its place, and a
// member of the payload through `->`; a move, a construction in place, and
// payloads that are floating-point numbers, arrays and optionals (SPEC.md
// STDMODEL-003, STDMODEL-004). The twin in negative/twins/optional_values.cpp
// claims that a value given in a payload's place is returned where one is held.
#include <cstdio>
#include <optional>
#include <utility>
#include <variant>

struct Point {
    int x;
    int y;
};

struct Grid {
    int cells[2];
    double weight;
};

verified int or_given(std::optional<int> count, int otherwise)
    ensures ((count.has_value() ==> result == *count) && (!count.has_value() ==> result == otherwise))
{
    return count.value_or(otherwise);
}

verified bool empty(std::optional<int> count)
    ensures (result == !count.has_value())
{
    return count == std::nullopt;
}

verified bool is_seven(std::optional<int> count)
    ensures ((result == true ==> count.has_value()) && (count.has_value() &&* count == 7 ==> result))
{
    return count == 7;
}

verified bool alike(std::optional<int> a, std::optional<int> b)
    ensures (result && a.has_value() ==> b.has_value())
{
    return a == b;
}

// Stated by a contract, and met by what the body returns.
verified std::optional<int> positive(int value)
    ensures ((value > 0 ==> result == value) && (value <= 0 ==> result == std::nullopt))
{
    if (value > 0) {
        return value;
    }
    return std::nullopt;
}

// A member of the payload, read through `->` where it is held.
verified int across(std::optional<Point> at)
    expects (at.has_value())
    ensures (result == (at->x))
{
    return at->x;
}

// A move leaves an optional holding what it held, and takes the value.
verified int moved(int value)
    ensures (result == value)
{
    std::optional<int> from = value;
    const std::optional<int> to = std::move(from);
    return *to;
}

// Constructed in place from a value for each member.
verified int placed(int a, int b)
    ensures (result == b)
{
    const Point corner{a, b};
    std::optional<Point> at;
    at.emplace(corner);
    const std::optional<int> second(std::in_place, at->y);
    return second.value();
}

verified double measured(std::optional<Grid> grid, double otherwise)
    ensures (true)
{
    if (!grid.has_value()) {
        return otherwise;
    }
    return grid->weight;
}

verified int cell(std::optional<Grid> grid)
    expects (grid.has_value())
    ensures (result == (*grid).cells[1])
{
    const Grid held = *grid;
    return held.cells[1];
}

verified bool nested(std::optional<std::optional<int>> outer)
    expects (outer.has_value())
    ensures (true)
{
    const std::optional<int> inner = *outer;
    return inner.has_value();
}

verified bool same_shape(std::variant<int, bool> a, std::variant<int, bool> b)
    ensures (result ==> a.index() == b.index())
{
    return a == b;
}

verified bool holds_one(std::variant<int, bool> value)
    expects (value.index() == 0u)
    ensures (!result)
{
    return value.valueless_by_exception();
}

int main() {
    std::printf("%d %d %d %d %d %d %d %d\n", or_given(std::nullopt, 4), or_given(3, 4), empty(std::nullopt) ? 1 : 0,
                is_seven(7) ? 1 : 0, alike(1, 2) ? 1 : 0, *positive(6), across(Point{8, 9}), moved(5));
    std::printf("%d %.1f %d %d %d %d\n", placed(1, 2), measured(Grid{{1, 2}, 2.5}, 0.0), cell(Grid{{3, 4}, 0.0}),
                nested(std::optional<int>(1)) ? 1 : 0, same_shape(1, true) ? 1 : 0, holds_one(1) ? 1 : 0);
    return 0;
}
