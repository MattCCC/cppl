// SPEC: EXPR-002
// What a call establishes by returning holds for what C++ evaluates after it:
// the next statement, the right operand of `,`, `&&` and `<<`, an arm of `?:`, a
// later element of a braced list, the target of an assignment, and whatever
// reads the value the call returned. An operand C++ may evaluate first owes what
// it owes by what was known before the call.
#include <cstdio>

verified unsigned check(unsigned x)
    ensures (x < 4u && result == 0u)
{
    if (x >= 4u) {
        throw 1;
    }
    return 0u;
}

verified unsigned small(unsigned x)
    expects (x < 4u)
    ensures (result == x)
{
    return x;
}

verified unsigned limited(unsigned x)
    ensures (result < 4u)
{
    return x < 4u ? x : 3u;
}

struct Meter {
    unsigned last = 0u;

    verified unsigned step(unsigned x)
        ensures (x < 4u && result == 1u && last == x)
    {
        if (x >= 4u) {
            throw 1;
        }
        last = x;
        return 1u;
    }

    verified unsigned keep(unsigned x) noexcept
        ensures (result == 1u && last == x)
    {
        last = x;
        return 1u;
    }
};

struct Pair {
    unsigned first;
    unsigned second;
};

struct Row {
    unsigned of[2];
};

verified unsigned known_before(unsigned i)
    expects (i < 4u)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned b[2] = {5u, 6u};
    Meter m;
    return a[i] + b[m.step(i)];
}

verified unsigned call_known_before(unsigned i)
    expects (i < 4u)
    ensures (true)
{
    const unsigned b[2] = {5u, 6u};
    Meter m;
    return b[m.step(i)] + small(i);
}

verified unsigned row_known_before(unsigned i)
    expects (i < 4u)
    ensures (true)
{
    const unsigned a[4][2] = {{1u, 2u}, {3u, 4u}, {5u, 6u}, {7u, 8u}};
    Meter m;
    return a[i][m.step(i)];
}

verified unsigned member_known_before(unsigned i)
    expects (i < 2u)
    ensures (true)
{
    const Row rows[2] = {Row{{1u, 2u}}, Row{{3u, 4u}}};
    Meter m;
    return rows[i].of[m.step(i)];
}

verified unsigned object_known_before(unsigned i)
    expects (i < 2u)
    ensures (result == 1u)
{
    Meter meters[2];
    const unsigned b[2] = {2u, 3u};
    Meter m;
    return meters[i].step(b[m.step(i)]);
}

verified unsigned caught(unsigned i)
    expects (i < 4u)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned b[2] = {5u, 6u};
    Meter m;
    try {
        return a[i] + b[m.step(i)];
    } catch (...) {
        return 0u;
    }
}

verified unsigned throwing_nothing(unsigned i) noexcept
    expects (i < 4u)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned b[2] = {5u, 6u};
    Meter m;
    return a[i] + b[m.keep(i)];
}

verified unsigned owing_nothing(unsigned i, unsigned x)
    ensures (true)
{
    const unsigned b[2] = {5u, 6u};
    Meter m;
    return (x * 3u + i) + b[m.step(i)];
}

verified unsigned next_statement(unsigned i)
    ensures (result == i)
{
    const unsigned zero = check(i);
    return zero + small(i);
}

verified unsigned comma(unsigned i)
    ensures (result == i)
{
    return (check(i), small(i));
}

verified unsigned comma_of_a_step(unsigned i)
    ensures (result == i)
{
    const unsigned b[2] = {5u, 6u};
    Meter m;
    return (b[m.step(i)], small(i));
}

verified unsigned conjunction(unsigned i)
    ensures (true)
{
    if (check(i) == 0u && small(i) < 3u) {
        return 1u;
    }
    return 0u;
}

verified unsigned arm(unsigned i)
    ensures (true)
{
    return check(i) == 0u ? small(i) : 0u;
}

verified unsigned arm_beside_a_literal(unsigned i)
    ensures (true)
{
    return 1u + (check(i) == 0u ? small(i) : 0u);
}

verified unsigned shifted(unsigned i)
    ensures (true)
{
    const unsigned b[2] = {5u, 6u};
    Meter m;
    return b[m.step(i)] << small(i);
}

verified unsigned listed(unsigned i)
    ensures (result == i)
{
    const unsigned b[2] = {5u, 6u};
    Meter m;
    const Pair pair{b[m.step(i)], small(i)};
    return pair.second;
}

verified unsigned target(unsigned i)
    ensures (true)
{
    unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned b[2] = {5u, 6u};
    Meter m;
    a[i] = b[m.step(i)];
    return a[0];
}

verified unsigned returned_value(unsigned i)
    ensures (result < 4u)
{
    return small(limited(i));
}

verified unsigned left_by_the_step(unsigned i)
    ensures (result == i)
{
    const unsigned b[2] = {5u, 6u};
    Meter m;
    const unsigned read = b[m.step(i)];
    return read == 6u ? small(m.last) : small(i);
}

verified unsigned ordered_initializers(unsigned i)
    ensures (result == i)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned first = a[check(i)], second = small(i);
    return first == 1u ? second : 0u;
}

int main() {
    std::printf("%u %u %u ", known_before(2u), call_known_before(3u), owing_nothing(1u, 2u));
    std::printf("%u %u %u ", row_known_before(1u), member_known_before(1u), object_known_before(0u));
    std::printf("%u %u ", caught(2u), throwing_nothing(1u));
    std::printf("%u %u %u %u ", next_statement(3u), comma(2u), comma_of_a_step(1u), conjunction(3u));
    std::printf("%u %u %u %u ", arm(2u), arm_beside_a_literal(2u), shifted(1u), listed(3u));
    std::printf("%u %u %u\n", target(0u), returned_value(9u), left_by_the_step(2u));
    return ordered_initializers(3u) == 3u ? 0 : 1;
}
