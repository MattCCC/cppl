// Both branches assign, but not the values the contract states: the read
// sees what the path wrote, so the claim is checked against it.
#include <cstdint>

verified std::uint32_t both_branches(std::uint32_t y)
    ensures (result == (y > 10u ? 1u : 2u))
{
    std::uint32_t x;
    if (y > 10u) {
        x = 1u;
    } else {
        x = 3u;
    }
    return x;
}

int main() {
    return static_cast<int>(both_branches(11u)) - 1;
}
