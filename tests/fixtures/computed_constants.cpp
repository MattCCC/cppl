// SPEC: ARITH-006, ARITH-007, ARITH-008, FLOAT-003, CONSTRUCT-108
// Constants of static storage whose initializer computes, with no `constexpr`
// that would make C++ check it, compiled with `-ffp-contract=off`: sums,
// products, shifts, complements, conversions, `sizeof`, limits, comparisons and
// selections of literals, enumerators and other constants, at namespace scope,
// in a class and in a class template. Each read is the value the initializer
// computes and owes what its operations owe. The refused counterparts are
// `negative/twins/computed_constants.cpp` and `negative/global_constants.sh`.

#include <cstdio>
#include <limits>

enum { kRows = 4, kColumns = 8 };

const int kSum = 1 + 2;
const unsigned kMask = ~0u >> 4;
const int kFloor = -std::numeric_limits<int>::max() - 1;
const long long kBytes = static_cast<long long>(sizeof(char)) * 1024;
const int kCells = kRows * kColumns;
const int kBorder = kCells + 2 * kSum;
const bool kWide = kCells > 16 && kRows != 0;
const int kStride = kWide ? kColumns : 1;
const char kNext = 'a' + 1;

constexpr double kScale = 0.5;
const double kReach = kScale * 3.0 + 1.0 / 4.0;

struct Grid {
    static const int cap = kRows * 2;
};

template <int N> struct Ring {
    static const int size = N * 2;
};

verified int sum()
    ensures (result == 3)
{
    return kSum;
}

verified unsigned mask()
    ensures (result == 268435455u)
{
    return kMask;
}

verified int least()
    ensures (result == -2147483647 - 1)
{
    return kFloor;
}

verified long long bytes()
    ensures (result == 1024)
{
    return kBytes;
}

verified int border()
    ensures (result == 38)
{
    return kBorder;
}

verified int stride()
    ensures (result == 8)
{
    return kStride;
}

verified char next()
    ensures (result == 'b')
{
    return kNext;
}

verified double reach()
    ensures (result == 1.75)
{
    return kReach;
}

verified int cap()
    ensures (result == 8)
{
    return Grid::cap;
}

verified int size()
    ensures (result == 6)
{
    return Ring<3>::size;
}

// A clause reads one as a body does.
verified int capped(int x)
    ensures (result <= kSum)
{
    return x < kSum ? x : kSum;
}

int main() {
    std::printf("%d %u %d %lld\n", sum(), mask(), least(), bytes());
    std::printf("%d %d %c %.2f\n", border(), stride(), next(), reach());
    std::printf("%d %d %d %d\n", cap(), size(), capped(1), capped(9));
}
