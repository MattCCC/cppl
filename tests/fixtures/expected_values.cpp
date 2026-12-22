// std::expected compared with a value and with an error, read for a value or
// one given in its place, converted from a narrower integer, holding an
// enumeration as its error, and holding no value at all (SPEC.md STDMODEL-005).
// The twin in negative/twins/expected_values.cpp claims a failure succeeds.
#include <cstdio>
#include <expected>
#include <utility>

enum class Fault { none, range };

struct Point {
    int x;
    int y;
};

verified std::expected<long, Fault> halved(int value)
    ensures ((value >= 0 ==> result.has_value()) && (value < 0 ==> result == std::unexpected(Fault::range)))
{
    if (value < 0) {
        return std::unexpected(Fault::range);
    }
    return value / 2;
}

verified long or_zero(std::expected<long, Fault> read)
    ensures ((read.has_value() ==> result == *read) && (!read.has_value() ==> result == 0L))
{
    return read.value_or(0L);
}

verified bool is_four(std::expected<long, Fault> read)
    ensures (result == true ==> read.has_value())
{
    return read == 4L;
}

// Nothing to hold where it succeeds.
verified std::expected<void, Fault> checked(int value)
    ensures (result.has_value() == (value < 10))
{
    if (value >= 10) {
        return std::unexpected(Fault::range);
    }
    return {};
}

// Constructed in place from a value for each member of an aggregate.
verified int placed(int a, int b)
    ensures (result == b)
{
    const std::expected<Point, Fault> at(std::in_place, a, b);
    return at->y;
}

int main() {
    std::printf("%ld %ld %d %d %d %d\n", or_zero(halved(8)), or_zero(halved(-8)), is_four(halved(8)) ? 1 : 0,
                checked(3).has_value() ? 1 : 0, checked(12).has_value() ? 1 : 0, placed(5, 6));
    return 0;
}
