// SPEC: STORAGE-013, CONTRACT-024, VERIFIED-037
//
// A contract speaks of the object a pointer parameter designates once a
// precondition says the object may be read: a precondition of the value the
// call finds there, a postcondition of the value the function leaves, and
// `old(*p)` of the value the call found. A caller that hands its own pointer
// parameter on owes the precondition of the object it holds and takes the
// postcondition back of it.
#include <cstdio>

verified unsigned value_of(const unsigned* p)
    expects (readable(p))
    ensures (result == *p)
    ensures (*p == old(*p))
{
    return *p;
}

verified unsigned small(const unsigned* p)
    expects (readable(p))
    expects (*p < 10u)
    ensures (result < 10u)
{
    return *p;
}

verified void set_one(unsigned* p)
    expects (writable(p))
    ensures (*p == 1u)
{
    *p = 1u;
}

verified void raise(unsigned* p)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == old(*p) + 1u)
{
    ++*p;
}

// What the function leaves is what it wrote, whichever object the other
// pointer designates.
verified void copy(const unsigned* from, unsigned* to)
    expects (readable(from))
    expects (writable(to))
    ensures (*to == old(*from))
{
    *to = *from;
}

verified void keep(unsigned* p, bool change)
    expects (writable(p))
    expects (readable(p))
    ensures (change ? *p == 7u : *p == old(*p))
{
    if (change) {
        *p = 7u;
    }
}

// A caller owes what the callee's precondition says of the object, and takes
// what its postcondition says of it.
verified unsigned smaller(const unsigned* q)
    expects (readable(q))
    expects (*q < 5u)
    ensures (result < 10u)
{
    return small(q);
}

verified void raise_twice(unsigned* q)
    expects (writable(q))
    expects (readable(q))
    ensures (*q == old(*q) + 2u)
{
    raise(q);
    raise(q);
}

verified unsigned one_after(unsigned* q)
    expects (writable(q))
    expects (readable(q))
    ensures (result == 1u)
    ensures (*q == 1u)
{
    set_one(q);
    return *q;
}

// A callee that only reads leaves what the caller knew of the object.
verified unsigned read_keeps(unsigned* q)
    expects (writable(q))
    expects (readable(q))
    ensures (result == 5u)
{
    *q = 5u;
    return *q;
}

verified unsigned handed_on(const unsigned* q)
    expects (readable(q))
    ensures (result == *q)
{
    return value_of(q);
}

// The object is a place of the body through a loop and through its own calls.
verified void count(unsigned* p, unsigned n)
    expects (writable(p))
    expects (readable(p))
    expects (*p == 0u)
    ensures (*p == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && *p == i)
        decreases (n - i)
    {
        ++*p;
        ++i;
    }
}

verified void raise_by(unsigned* p, unsigned n)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == old(*p) + n)
    decreases (n)
{
    if (n == 0u) {
        return;
    }
    raise(p);
    raise_by(p, n - 1u);
}

// A call that is an operand, a call one route makes, and a formal clause.
verified unsigned doubled(const unsigned* q)
    expects (readable(q))
    expects (*q < 5u)
    ensures (result < 20u)
{
    return small(q) + small(q);
}

verified void perhaps_one(unsigned* q, bool set)
    expects (writable(q))
    expects (readable(q))
    ensures (set ? *q == 1u : *q == old(*q))
{
    if (set) {
        set_one(q);
    }
}

verified bool above_three(const unsigned* p)
    expects (readable(p))
    ensures (result ==> *p > 0u)
{
    return *p > 3u;
}

// One object handed for both pointers is one place with one value after.
verified void first_then_second(unsigned* a, unsigned* b)
    expects (writable(a))
    expects (writable(b))
    ensures (*b == 2u)
{
    *a = 1u;
    *b = 2u;
}

verified void both_the_same(unsigned* q)
    expects (writable(q))
    ensures (*q == 2u)
{
    first_then_second(q, q);
}

// Beside two references stated to be different objects: the truth value and
// the object's value both stand after the parameters written.
verified unsigned beside(unsigned& a, unsigned& b, unsigned* p)
    expects (&a != &b)
    expects (writable(p))
    ensures (*p == 3u)
    ensures (result == b)
{
    a = 1u;
    *p = 3u;
    return b;
}

verified unsigned beside_locals(unsigned* q)
    expects (writable(q))
    expects (readable(q))
    ensures (*q == 3u)
{
    unsigned x = 4u;
    unsigned y = 6u;
    return beside(x, y, q);
}

int main() {
    unsigned x = 3u;
    unsigned y = 0u;
    const unsigned first = value_of(&x);
    const unsigned second = small(&x);
    set_one(&y);
    raise(&y);
    copy(&x, &y);
    keep(&y, true);
    const unsigned third = smaller(&x);
    raise_twice(&x);
    const unsigned fourth = one_after(&y);
    const unsigned fifth = read_keeps(&y);
    const unsigned sixth = handed_on(&x);
    unsigned z = 0u;
    count(&z, 4u);
    raise_by(&z, 3u);
    unsigned w = 2u;
    const unsigned seventh = doubled(&w) + z;
    perhaps_one(&z, false);
    const unsigned eighth = above_three(&z) ? 1u : 0u;
    both_the_same(&z);
    const unsigned ninth = beside_locals(&w);
    std::printf("%u %u %u %u %u %u %u %u %u %u %u %u %u\n", first, second, third, fourth, fifth, sixth, seventh, eighth,
                ninth, w, x, y, z);
    return 0;
}
