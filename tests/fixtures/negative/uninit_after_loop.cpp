// A loop that may run no iteration leaves the local unassigned after it.
#include <cstdint>

verified std::uint32_t last_index(std::uint32_t n)
    expects (n <= 10u)
    ensures (result < 10u)
{
    std::uint32_t last;
    for (std::uint32_t i = 0u; i < n; ++i)
        invariant (i <= n)
        decreases (n - i)
    {
        last = i;
    }
    return last;
}

int main() {
    return static_cast<int>(last_index(3u)) - 2;
}
