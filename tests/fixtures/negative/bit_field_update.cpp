// SPEC: CONSTRUCT-122, DECLCOVER-011, ARITH-013
// An update of a bit-field computes in the type its width promotes it to, and
// owes that the width holds the result. The accepted twins are in
// compound_integer_types.cpp.

struct Counter {
    unsigned ticks : 4;
    unsigned laps : 4;
};

verified void tick(Counter& counter)
    ensures (counter.ticks == old(counter.ticks) + 1u)
{
    ++counter.ticks;
}

verified void lap(Counter& counter)
    expects (counter.laps < 14u)
    ensures (counter.laps == old(counter.laps) + 1u)
{
    counter.laps += 2u;
}

int main() {
    Counter counter{1u, 2u};
    tick(counter);
    lap(counter);
    return static_cast<int>(counter.ticks + counter.laps);
}
