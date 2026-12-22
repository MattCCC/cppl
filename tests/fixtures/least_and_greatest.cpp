// `std::min` and `std::max` over one integer type, of two values or of a list,
// in a verified body and in the clauses of a contract and of a loop (SPEC.md
// STDOBL-043, STDMODEL-010). The twin in negative/twins/least_and_greatest.cpp
// claims more of one than it states.
#include <algorithm>
#include <cstdio>
#include <initializer_list>

verified int larger(int a, int b)
    ensures (result >= a && result >= b && (result == a || result == b))
{
    return std::max(a, b);
}

verified int smaller(int a, int b)
    ensures (result <= a && result <= b && (result == a || result == b))
{
    return std::min(a, b);
}

// A value brought into a range by one of each.
verified int bounded(int value)
    ensures (result >= 0 && result <= 100 && (value >= 0 && value <= 100 ==> result == value))
{
    return std::min(std::max(value, 0), 100);
}

// Of a list, and of `unsigned long`.
verified unsigned long widest(unsigned long a, unsigned long b, unsigned long c)
    ensures (result >= a && result >= b && result >= c && (result == a || result == b || result == c))
{
    return std::max({a, b, c});
}

// Stated by a contract, and met by a body that compares by hand.
verified int chosen(int a, int b)
    ensures (result == std::max(a, b))
{
    if (a < b) {
        return b;
    }
    return a;
}

// Called through that contract.
verified int floored(int value)
    ensures (result >= 0)
{
    return chosen(value, 0);
}

// The bound of a loop, and a fact of each of its rounds.
verified unsigned taken(unsigned wanted, unsigned available)
    ensures (result == std::min(wanted, available))
{
    const unsigned limit = std::min(wanted, available);
    unsigned count = 0u;
    while (count < limit)
        invariant (count <= std::min(wanted, available))
        decreases (limit - count)
    {
        ++count;
    }
    return count;
}

int main() {
    std::printf("%d %d %d %d %lu %d %d %u\n", larger(-3, 4), smaller(-3, 4), bounded(-8), bounded(250),
                widest(3ul, 9ul, 5ul), chosen(2, 1), floored(-6), taken(7u, 4u));
    return 0;
}
