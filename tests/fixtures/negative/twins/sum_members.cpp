// The refused twin of fixtures/sum_members.cpp: a member that was reset is
// claimed to hold its value still.
#include <optional>

struct Reading {
    std::optional<int> level;
    int count;
};

verified bool cleared(int value, int count)
    ensures (result)
{
    Reading reading{value, count};
    reading.level.reset();
    return reading.level.has_value();
}

int main() {
    return cleared(0, 0) ? 0 : 1;
}
