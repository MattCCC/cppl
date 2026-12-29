// SPEC: STORAGE-012, STORAGE-002, CONTRACT-024
// RFC 0073
//
// A precondition stating that two reference parameters are different objects.
//
// Two reference parameters may designate one object, so a write through one
// leaves the other unknown (SPEC.md 12.10). `&a != &b` as a conjunct of a
// precondition states that they do not: the body keeps the two apart, and
// every call owes it, shown where the calling body's own alias model keeps the
// two arguments apart. Each claim below is true and is run by `main`.
#include <cstdio>

verified unsigned keep_second(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (result == old(b) && b == old(b))
    ensures (a == 1u)
{
    a = 1u;
    return b;
}

verified void exchange(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (a == old(b) && b == old(a))
{
    a = a + b;
    b = a - b;
    a = a - b;
}

// A reference to const is a reference like any other, and the conjunct may
// stand among others and name its parameters in either order.
verified unsigned add_into(unsigned& total, const unsigned& step, unsigned count)
    expects (total == 0u && &step != &total && step <= 10u)
    expects (count <= 10u)
    ensures (result == count * step)
{
    unsigned index = 0u;
    while (index < count)
        invariant (index <= count && total == index * step)
        decreases (count - index)
    {
        total = total + step;
        index = index + 1u;
    }
    return total;
}

// Only the pairs stated are apart: `a` and `b` may still be one object.
verified unsigned keep_last(unsigned& a, unsigned& b, const unsigned& c)
    expects (&a != &c && &b != &c)
    ensures (result == old(c))
{
    a = 1u;
    b = 2u;
    return c;
}

// The body of a function that states it owes it to its own calls, here to
// itself, with what its own precondition states.
verified unsigned count_down(unsigned& a, const unsigned& b, unsigned n)
    expects (&a != &b)
    expects (n <= 100u)
    ensures (result == b)
    decreases (n)
{
    if (n == 0u) {
        return b;
    }
    a = n;
    return count_down(a, b, n - 1u);
}

// A clause that is no plain condition restates the parameters as well.
verified unsigned bounded(unsigned& a, const unsigned& b, bool small)
    expects (&a != &b)
    expects (small ==> b < 5u)
    ensures (small ==> result < 5u)
    ensures (result == b)
{
    a = 9u;
    return b;
}

verified unsigned first_of(const unsigned& a, const unsigned& b)
    expects (&a != &b)
    ensures (result == a)
{
    return a;
}

verified unsigned two_locals()
    ensures (result == 2u)
{
    unsigned x = 3u;
    unsigned y = 2u;
    return keep_second(x, y);
}

// What the caller's own precondition states is what it hands on.
verified unsigned two_references(unsigned& p, unsigned& q)
    expects (&q != &p)
    ensures (result == old(q))
{
    return keep_second(p, q);
}

// A local is no object a reference parameter designates.
verified unsigned reference_and_local(unsigned& p)
    ensures (result == 5u)
{
    unsigned y = 5u;
    return keep_second(p, y);
}

struct Pair {
    unsigned first;
    unsigned second;

    verified void turn()
        ensures (first == old(second) && second == old(first))
    {
        exchange(first, second);
    }
};

verified unsigned two_members()
    ensures (result == 7u)
{
    Pair pair{4u, 7u};
    return keep_second(pair.first, pair.second);
}

verified unsigned two_elements()
    ensures (result == 6u)
{
    unsigned cells[3] = {4u, 5u, 6u};
    return keep_second(cells[1], cells[2]);
}

verified unsigned in_a_loop()
    ensures (result == 9u)
{
    unsigned x = 5u;
    unsigned y = 9u;
    unsigned round = 0u;
    while (round < 3u)
        invariant (round <= 3u && ((round == 0u || round == 2u) ==> (x == 5u && y == 9u)) &&
                   ((round == 1u || round == 3u) ==> (x == 9u && y == 5u)))
        decreases (3u - round)
    {
        exchange(x, y);
        round = round + 1u;
    }
    return x;
}

verified unsigned added()
    ensures (result == 12u)
{
    unsigned total = 0u;
    unsigned step = 4u;
    return add_into(total, step, 3u);
}

verified unsigned first_two_shared()
    ensures (result == 9u)
{
    unsigned x = 3u;
    unsigned z = 9u;
    return keep_last(x, x, z);
}

verified unsigned counted()
    ensures (result == 4u)
{
    unsigned x = 0u;
    unsigned y = 4u;
    return count_down(x, y, 3u);
}

verified unsigned kept_small()
    ensures (result == 4u)
{
    unsigned x = 0u;
    unsigned y = 4u;
    const unsigned kept = bounded(x, y, true);
    return kept;
}

// Two different named locals are different objects wherever the call stands.
verified unsigned as_operands()
    ensures (result == 6u)
{
    unsigned x = 1u;
    unsigned y = 5u;
    if (first_of(y, x) == 5u) {
        return first_of(x, y) + first_of(y, x);
    }
    return 0u;
}

int main() {
    unsigned p = 8u;
    unsigned q = 3u;
    Pair pair{1u, 2u};
    pair.turn();
    std::printf("%u %u %u %u %u %u %u %u %u %u %u %u %u\n", two_locals(), two_references(p, q), reference_and_local(p),
                two_members(), two_elements(), in_a_loop(), added(), first_two_shared(), counted(), kept_small(),
                as_operands(), pair.first, pair.second);
    return 0;
}
