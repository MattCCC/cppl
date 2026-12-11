// A local whose address is taken could be read through a pointer the path
// does not follow.
#include <cstdint>

verified std::uint32_t addressed(std::uint32_t y)
    ensures (result == y)
{
    std::uint32_t x;
    const void* where = &x;
    x = y;
    return where != nullptr ? x : 0u;
}

int main() {
    return static_cast<int>(addressed(0u));
}
