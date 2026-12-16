// Writes of what a std::optional or a std::variant holds, whole, by member and
// by an update, and the exchange of two values by `swap` (SPEC.md STDMODEL-003,
// STDMODEL-004, 12.10). Each is a write of the value holding the payload, which
// keeps its state, and each owes that a payload is held. The twin in
// negative/twins/payload_writes.cpp claims that a loop writing a payload leaves
// it as it was.
#include <cstdio>
#include <optional>
#include <variant>

struct Point {
    int x;
    int y;
};

verified int replaced(std::optional<int> count, int value)
    expects (count.has_value())
    ensures (result == value)
{
    *count = value;
    return *count;
}

verified int counted(int start)
    expects (start < 100)
    ensures (result == start + 3)
{
    std::optional<int> count = start;
    *count += 2;
    ++*count;
    return *count;
}

// A member written leaves the others as they were.
verified int along(int a, int b)
    ensures (result == b)
{
    const Point corner{a, b};
    std::optional<Point> at = corner;
    at->x = 7;
    return at->y;
}

verified int across(int a, int b)
    ensures (result == 8)
{
    const Point corner{a, b};
    std::optional<Point> at = corner;
    at->x = 7;
    (*at).x += 1;
    return at->x;
}

verified int reassigned(int a, int b)
    ensures (result == b)
{
    const Point corner{a, a};
    std::optional<Point> at = corner;
    *at = Point{a, b};
    return at->y;
}

// Through a reference, the payload written is the caller's.
verified void fill(std::optional<int>& slot, int value)
    expects (slot.has_value())
    ensures (slot.has_value())
{
    *slot = value;
}

verified int alternative(int a)
    ensures (result == a)
{
    std::variant<int, bool> held = 3;
    std::get<0>(held) = a;
    return std::get<int>(held);
}

verified int exchanged(int a)
    ensures (result == a)
{
    std::optional<int> full = a;
    std::optional<int> none;
    full.swap(none);
    return *none;
}

// A loop that writes a payload keeps what its invariant states of it.
verified int summed(int n)
    expects (0 <= n && n < 100)
    ensures (result == n)
{
    std::optional<int> total = 0;
    int i = 0;
    while (i < n)
        invariant (i >= 0 && i <= n && total.has_value() && *total == i)
    {
        ++*total;
        i = i + 1;
    }
    return *total;
}

int main() {
    std::optional<int> slot = 1;
    fill(slot, 12);
    std::printf("%d %d %d %d %d %d\n", replaced(2, 5), counted(4), along(1, 2), across(1, 2), reassigned(3, 9), *slot);
    std::printf("%d %d %d\n", alternative(6), exchanged(11), summed(10));
    return 0;
}
