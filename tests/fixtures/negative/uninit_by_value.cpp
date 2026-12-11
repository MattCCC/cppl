// Passing by value reads the local.
#include <cstdint>

verified std::uint32_t same(std::uint32_t v)
    ensures (result == v)
{
    return v;
}

verified std::uint32_t passed(std::uint32_t y)
    ensures (result == result)
{
    std::uint32_t x;
    return same(x);
}

int main() {
    return static_cast<int>(passed(0u)) * 0;
}
