// `std::midpoint` over one integer type: half the sum of two values, which
// never overflows, rounded towards the first (SPEC.md STDOBL-043,
// STDMODEL-010). The twin in negative/twins/midpoints.cpp rounds the other way.
#include <cstdio>
#include <numeric>

verified int middle(int low, int high)
    expects (low <= high)
    ensures (result >= low && result <= high)
{
    return std::midpoint(low, high);
}

verified unsigned between(unsigned a, unsigned b)
    ensures ((a <= b ==> a <= result && result <= b) && (b <= a ==> b <= result && result <= a))
{
    return std::midpoint(a, b);
}

int main() {
    std::printf("%d %d %u %u\n", middle(2, 7), middle(2147483645, 2147483647), between(9u, 4u), between(3u, 3u));
    return 0;
}
