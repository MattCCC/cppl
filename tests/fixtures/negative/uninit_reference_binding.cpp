// Binding a reference to the local before it is assigned.
#include <cstdint>

verified std::uint32_t bound(std::uint32_t y)
    ensures (result == y)
{
    std::uint32_t x;
    std::uint32_t& r = x;
    r = y;
    return x;
}

int main() {
    return static_cast<int>(bound(0u));
}
