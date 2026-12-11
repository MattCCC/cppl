// std::array is default-initialized as its element array is.

#include <array>

verified unsigned second(unsigned y)
    ensures (result == y)
{
    std::array<unsigned, 2> a;
    a[0] = y;
    return a[1];
}

int main() {
    return static_cast<int>(second(1u));
}
