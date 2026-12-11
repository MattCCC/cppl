// The twin of `both_branches` in uninitialized_locals.cpp: the else branch
// does not assign, so the read after the join is indeterminate there.
#include <cstdint>

verified std::uint32_t both_branches(std::uint32_t y)
    ensures (result == (y > 10u ? 1u : 2u))
{
    std::uint32_t x;
    if (y > 10u) {
        x = 1u;
    }
    return x;
}

int main() {
    return static_cast<int>(both_branches(11u)) - 1;
}
