// A compound assignment reads the local before anything assigned it.
#include <cstdint>

verified std::uint32_t updated(std::uint32_t y)
    ensures (result >= 1u)
{
    std::uint32_t x;
    x += 1u;
    return x;
}

int main() {
    return static_cast<int>(updated(0u)) - 1;
}
