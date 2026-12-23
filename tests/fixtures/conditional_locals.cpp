// Locals given a conditional, in functions with a total definition: read in
// another order than they are written, in one branch only, through another
// local, or never. `negative/conditional_locals.cpp` holds the false twins.
#include <cstdio>

// Two locals decide on one condition, and the second is read first.
verified unsigned spread(unsigned a, unsigned b)
    ensures (result == (a < b ? b - a : a - b))
{
    unsigned lo = a < b ? a : b;
    unsigned hi = a < b ? b : a;
    return hi - lo;
}

// Only one of them is read.
verified unsigned widest(unsigned a, unsigned b)
    ensures (result >= a && result >= b)
{
    unsigned lo = a < b ? a : b;
    unsigned hi = a < b ? b : a;
    return hi;
}

// Equal locals, and another one between them on the same condition.
verified unsigned repeated(bool p, unsigned x, unsigned y)
    ensures (result == (p ? x + y + x : y + x + y))
{
    unsigned first = p ? x : y;
    unsigned other = p ? y : x;
    unsigned second = p ? x : y;
    return first + other + second;
}

// Read in one branch, in both, and in the condition of the branch.
verified unsigned digit_unless_zero(unsigned a, unsigned b)
    ensures (result <= 9u)
{
    unsigned digit = a < 10u ? a : 9u;
    if (b == 0u) {
        return 0u;
    }
    return digit;
}

verified unsigned digit_either_way(unsigned a, unsigned b)
    ensures (result <= 10u)
{
    unsigned digit = a < 10u ? a : 9u;
    if (b == 0u) {
        return digit;
    }
    return digit + 1u;
}

verified unsigned is_nine(unsigned a)
    ensures (result == (a >= 9u ? 1u : 0u))
{
    unsigned digit = a < 10u ? a : 9u;
    if (digit == 9u) {
        return 1u;
    }
    return 0u;
}

// Decided before a branch that does not read it.
verified unsigned before_a_branch(unsigned x, bool p)
    ensures (result == (x == 0u ? 1u : 2u))
{
    unsigned seen = p ? 3u : 4u;
    if (x == 0u) {
        return 1u;
    }
    return 2u;
}

// Read through another local, which a condition reads.
verified unsigned through_a_sum(bool p)
    ensures (result == (p ? 7u : 9u))
{
    unsigned a = p ? 1u : 2u;
    unsigned b = a + 1u;
    if (b == 2u) {
        return 7u;
    }
    return 9u;
}

// One local is read inside a conditional, its copy outside.
verified unsigned copied(bool p)
    ensures (result == (p ? 11u : 22u))
{
    unsigned a = p ? 1u : 2u;
    unsigned b = a;
    unsigned tens = a == 1u ? 10u : 20u;
    return tens + b;
}

// Arms that choose again, in two orders of the same conditions.
verified unsigned same_choice(bool p, bool q)
    ensures (result == 0u)
{
    unsigned a = p ? (q ? 1u : 2u) : 3u;
    unsigned b = q ? (p ? 1u : 3u) : (p ? 2u : 3u);
    return a - b;
}

// Logical values are chosen as well, and neither has to be read.
verified bool second_of(bool p, bool q)
    ensures (result == q)
{
    bool both = p && q;
    bool either = p || q;
    return q;
}

verified unsigned positive(unsigned x)
    expects (x > 0u)
    ensures (result == x)
{
    return x;
}

// A local that is never read is still evaluated: what its arms call and what
// its type requires is proven.
type Small = unsigned where (self < 10u);

verified unsigned unread(unsigned x, bool p)
    ensures (result == x)
{
    unsigned called = x > 0u ? positive(x) : 0u;
    Small crossed = p && x < 10u ? x : 9u;
    return x;
}

// The decided local is an argument of a verified call.
verified unsigned passed_on(unsigned x, bool p)
    expects (x > 0u)
    ensures (result == x || result == 1u)
{
    unsigned chosen = p ? x : 1u;
    unsigned other = p ? 3u : 4u;
    return positive(chosen);
}

int main() {
    std::printf("%u %u %u\n", spread(3u, 8u), spread(8u, 3u), spread(5u, 5u));
    std::printf("%u %u\n", widest(3u, 8u), widest(8u, 3u));
    std::printf("%u %u\n", repeated(true, 1u, 10u), repeated(false, 1u, 10u));
    std::printf("%u %u %u\n", digit_unless_zero(4u, 0u), digit_unless_zero(4u, 1u), digit_unless_zero(40u, 1u));
    std::printf("%u %u\n", digit_either_way(4u, 0u), digit_either_way(40u, 1u));
    std::printf("%u %u %u\n", is_nine(8u), is_nine(9u), is_nine(12u));
    std::printf("%u %u\n", before_a_branch(0u, true), before_a_branch(7u, false));
    std::printf("%u %u\n", through_a_sum(true), through_a_sum(false));
    std::printf("%u %u\n", copied(true), copied(false));
    std::printf("%u %u\n", same_choice(true, false), same_choice(false, true));
    std::printf("%d %d\n", second_of(true, false) ? 1 : 0, second_of(false, true) ? 1 : 0);
    std::printf("%u %u\n", unread(0u, true), unread(12u, true));
    std::printf("%u %u\n", passed_on(6u, true), passed_on(6u, false));
}
