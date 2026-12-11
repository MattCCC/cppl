// Aggregate initializers that leave out a nested member's braces, attacked
// from the accepted side (SPEC.md CONSTRUCT-112, REFINEOBL-002, EXPR-002). The
// true counterpart of each claim in `negative/brace_elision_adv_*.cpp`: every
// member of a nested aggregate by position, a nested default member
// initializer and the members after it value-initialized, arrays of
// aggregates filled by position and partly, an array member, a `std::array`
// member, one element for an array and a count, empty braces for a nested
// member, an array of arrays, braces given for one element and left out for
// the next, braces in the middle that start an element afresh, a bit-field
// the value fits, elements of a refined aggregate that satisfy it, and a list
// left out of its braces when it is returned and when it is assigned. Each is
// proven with nothing unresolved, and the program checks each claim against
// what it computes. `tests/e2e/brace_elision_adversarial.sh` drives it.
#include <array>
#include <cstdio>

struct In {
    unsigned a;
    unsigned b = 7u;
};

struct Out {
    In in;
    unsigned c;
};

struct P {
    unsigned a;
    unsigned b;
};

struct Arr {
    unsigned v[3];
    unsigned n;
};

struct Pair {
    unsigned v[2];
    unsigned n;
};

struct Std {
    std::array<unsigned, 2> a;
    unsigned n;
};

struct Bits {
    unsigned lo : 2;
    unsigned hi;
};

struct BitsOut {
    Bits bits;
    unsigned c;
};

type Ordered = P where (self.a <= self.b);

verified unsigned full(unsigned x)
    expects (x < 100u)
    ensures (result == x + 5u)
{
    const Out o{x, 2u, 3u};
    return o.in.a + o.in.b + o.c;
}

verified unsigned partial(unsigned x)
    expects (x < 100u)
    ensures (result == x + 7u)
{
    const Out o{x};
    return o.in.a + o.in.b + o.c;
}

verified unsigned partial_two(unsigned x)
    ensures (result == 0u)
{
    const Out o{x, 2u};
    return o.c;
}

verified unsigned array_of(unsigned x)
    ensures (result == 3u)
{
    const P ps[2] = {x, 2u, 3u, 4u};
    return ps[1].a;
}

verified unsigned array_of_first(unsigned x)
    ensures (result == 2u)
{
    const P ps[2] = {x, 2u, 3u, 4u};
    return ps[0].b;
}

verified unsigned array_partial(unsigned x)
    ensures (result == 0u)
{
    const P ps[2] = {x, 2u, 3u};
    return ps[1].b;
}

verified unsigned array_member(unsigned x)
    ensures (result == 3u)
{
    const Pair a{x, 2u, 3u};
    return a.n;
}

verified unsigned array_member_second(unsigned x)
    ensures (result == 2u)
{
    const Pair a{x, 2u, 3u};
    return a.v[1];
}

verified unsigned std_array(unsigned x)
    ensures (result == 5u)
{
    const Std s{x, 2u, 3u};
    return s.a[1] + s.n;
}

verified unsigned one_element(unsigned x)
    ensures (result == 0u)
{
    const Arr a{x};
    return a.v[2] + a.n;
}

verified unsigned empty_nested(unsigned x)
    ensures (result == 12u)
{
    const Out o{{}, 5u};
    return o.in.a + o.in.b + o.c;
}

verified unsigned matrix(unsigned x)
    ensures (result == 5u)
{
    const unsigned m[2][2] = {x, 2u, 3u};
    return m[0][1] + m[1][0] + m[1][1];
}

verified unsigned partly_braced(unsigned x)
    ensures (result == 7u)
{
    const P ps[2] = {{x, 2u}, 3u, 4u};
    return ps[1].a + ps[1].b;
}

verified unsigned middle_braces(unsigned x)
    ensures (result == 9u)
{
    const P ps[3] = {x, 2u, {3u, 4u}, 5u};
    return ps[1].b + ps[2].a + ps[2].b;
}

verified unsigned bit_elided(unsigned x)
    expects (x < 4u)
    ensures (result == x)
{
    const BitsOut o{x, 1u, 2u};
    return o.bits.lo;
}

verified unsigned ordered(unsigned x)
    ensures (result == 1u)
{
    const Ordered os[2] = {1u, 3u, 0u, 0u};
    return os[0].a;
}

verified Out returned(unsigned x)
    ensures (result.c == 3u)
{
    return Out{x, 2u, 3u};
}

verified unsigned assigned(unsigned x)
    ensures (result == 3u)
{
    Out o{0u, 0u, 0u};
    o = Out{x, 2u, 3u};
    return o.c;
}

unsigned failures = 0u;
unsigned long long digest = 0u;

void check(const char* name, long long input, long long value, bool holds) {
    digest = digest * 1000003u + static_cast<unsigned long long>(value);
    if (!holds) {
        std::printf("%s(%lld) returned %lld, against its contract\n", name, input, value);
        ++failures;
    }
}

int main() {
    const unsigned values[] = {0u, 1u, 3u, 99u, 4294967295u};
    for (const unsigned x : values) {
        if (x < 100u) {
            check("full", x, full(x), full(x) == x + 5u);
            check("partial", x, partial(x), partial(x) == x + 7u);
        }
        if (x < 4u) {
            check("bit_elided", x, bit_elided(x), bit_elided(x) == x);
        }
        check("partial_two", x, partial_two(x), partial_two(x) == 0u);
        check("array_of", x, array_of(x), array_of(x) == 3u);
        check("array_of_first", x, array_of_first(x), array_of_first(x) == 2u);
        check("array_partial", x, array_partial(x), array_partial(x) == 0u);
        check("array_member", x, array_member(x), array_member(x) == 3u);
        check("array_member_second", x, array_member_second(x), array_member_second(x) == 2u);
        check("std_array", x, std_array(x), std_array(x) == 5u);
        check("one_element", x, one_element(x), one_element(x) == 0u);
        check("empty_nested", x, empty_nested(x), empty_nested(x) == 12u);
        check("matrix", x, matrix(x), matrix(x) == 5u);
        check("partly_braced", x, partly_braced(x), partly_braced(x) == 7u);
        check("middle_braces", x, middle_braces(x), middle_braces(x) == 9u);
        check("ordered", x, ordered(x), ordered(x) == 1u);
        check("returned", x, returned(x).c, returned(x).c == 3u);
        check("assigned", x, assigned(x), assigned(x) == 3u);
    }
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
