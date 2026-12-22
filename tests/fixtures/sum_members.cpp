// A struct, a pair and an array holding a std::optional or a std::variant,
// followed as one place among the others of the object (SPEC.md STDMODEL-003,
// STDMODEL-004, 12.10): given a value, nothing or its default, copied,
// returned, passed, and written whole, by its payload and by `reset`, each
// write leaving the other members as they were. The twin in
// negative/twins/sum_members.cpp claims that a member that was reset still
// holds its value.
#include <array>
#include <cstdio>
#include <optional>
#include <utility>
#include <variant>

struct Reading {
    std::optional<int> level;
    int count;
};

struct Setting {
    std::optional<int> limit = std::nullopt;
    int step = 2;
};

struct Tag {
    std::variant<int, bool> kind;
    int weight;
};

verified int given(int value, int count)
    ensures (result == value)
{
    const Reading reading{value, count};
    return *reading.level;
}

// Given nothing, an empty list, no initializer at all, and a default member
// initializer, the member holds nothing.
verified int absent(int count)
    expects (0 <= count && count < 100)
    ensures (result == count + 2)
{
    const Reading none{std::nullopt, count};
    const Reading empty{{}, 1};
    const Reading zero{};
    Setting setting;
    if (none.level.has_value() || empty.level.has_value() || zero.level.has_value() || setting.limit.has_value()) {
        return 0;
    }
    return none.count + zero.count + setting.step;
}

verified int rewritten(int first, int second)
    expects (0 <= second && second < 100)
    ensures (result == second + 5)
{
    Reading reading{first, 4};
    reading.level = second;
    *reading.level += 1;
    return *reading.level + reading.count;
}

verified int cleared(int value, int count)
    ensures (result == count)
{
    Reading reading{value, count};
    reading.level.reset();
    return reading.level.has_value() ? 0 : reading.count;
}

// A write of the copy leaves the object copied as it was.
verified int copied(int value)
    ensures (result == value)
{
    const Reading reading{value, 1};
    Reading copy = reading;
    copy.level = 3;
    return *reading.level;
}

verified Reading measured(int value)
    ensures ((value >= 0 ==> result.level.has_value()) && (value < 0 ==> !result.level.has_value()) &&
            (result.level.has_value() ==> *result.level == value))
{
    if (value < 0) {
        return {std::nullopt, 0};
    }
    return {value, 1};
}

verified int level_or(Reading reading, int other)
    ensures ((reading.level.has_value() ==> result == *reading.level) &&
                                                          (!reading.level.has_value() ==> result == other))
{
    return reading.level.value_or(other);
}

verified int positive_level(int value)
    expects (value >= 0)
    ensures (result == value)
{
    const Reading reading = measured(value);
    return level_or(reading, -1);
}

// Through a reference, the member written is the caller's.
verified void fill(Reading& reading, int value)
    ensures (reading.level.has_value() && *reading.level == value && reading.count == old(reading.count))
{
    reading.level = value;
}

verified int filled(int value)
    ensures (result == value)
{
    Reading reading{};
    fill(reading, value);
    return *reading.level + reading.count;
}

verified int retagged(int value)
    ensures (result == 3)
{
    Tag tag{value, 3};
    tag.kind = true;
    return std::holds_alternative<bool>(tag.kind) ? tag.weight : 0;
}

verified int paired(int value)
    ensures (result == value)
{
    std::pair<std::optional<int>, int> held{value, 5};
    held.second = 0;
    return *held.first + held.second;
}

verified int in_slots(int value)
    expects (0 <= value && value < 100)
    ensures (result == value + 6)
{
    std::array<std::optional<int>, 2> slots{value, std::nullopt};
    slots[1] = 6;
    return *slots[0] + *slots[1];
}

// A loop that writes the payload of a member keeps what its invariant states.
verified int summed(int n)
    expects (0 <= n && n < 100)
    ensures (result == n + 7)
{
    Reading total{0, 7};
    int i = 0;
    while (i < n)
        invariant (i >= 0 && i <= n && total.level.has_value() && *total.level == i && total.count == 7)
    {
        ++*total.level;
        i = i + 1;
    }
    return *total.level + total.count;
}

int main() {
    std::printf("%d %d %d %d %d\n", given(4, 1), absent(5), rewritten(1, 2), cleared(3, 8), copied(6));
    std::printf("%d %d %d %d\n", level_or(measured(-1), 9), positive_level(12), filled(7), retagged(1));
    std::printf("%d %d %d\n", paired(11), in_slots(4), summed(10));
    return 0;
}
