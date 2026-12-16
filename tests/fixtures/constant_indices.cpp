// SPEC: ARITH-006, EDGECASE-043
// Subscripts decided to be one element: literals, enumerators, operators on
// them, `constexpr` constants and constants of static storage no `constexpr`
// makes C++ check, whose initializer is a constant expression. An element written
// through one is the element read through another of the same value. The refused
// counterpart is `negative/twins/constant_indices.cpp`.

#include <cstdio>

enum { kFirst, kSecond };

constexpr int kThird = kSecond + 1;
const int kLast = 1 + 2;

struct Pace {
    int step = 2 * 3;
};

verified int last()
    ensures (result == 7)
{
    int cells[4] = {1, 2, 3, 4};
    cells[kLast] = 7;
    return cells[3];
}

verified int summed()
    ensures (result == 6)
{
    int cells[4] = {1, 2, 3, 4};
    const int at = kThird - 1;
    return cells[kFirst] + cells[at] + cells[kThird];
}

verified int paced()
    ensures (result == 6)
{
    Pace pace{};
    return pace.step;
}

int main() {
    std::printf("%d %d %d\n", last(), summed(), paced());
}
