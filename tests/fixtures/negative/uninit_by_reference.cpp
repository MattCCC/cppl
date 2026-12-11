// A callee holding the local by reference may read it before writing it.
#include <cstdint>

verified void set_one(std::uint32_t& v)
    ensures (v == 1u)
{
    v = 1u;
}

verified std::uint32_t handed(std::uint32_t y)
    ensures (result == 1u)
{
    std::uint32_t x;
    set_one(x);
    return x;
}

int main() {
    return static_cast<int>(handed(0u)) - 1;
}
