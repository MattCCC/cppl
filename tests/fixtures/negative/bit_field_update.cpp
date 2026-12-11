// SPEC: CONSTRUCT-122, DECLCOVER-011, ARITH-013
// A compound assignment, an increment or a decrement of a bit-field computes in
// the type its width promotes it to, which libclang does not expose, and is
// refused; an assignment of the same value is modeled.

struct Counter {
    unsigned ticks : 4;
    unsigned laps : 4;
};

verified void tick(Counter& counter)
    expects (counter.ticks < 15u)
    ensures (counter.ticks == old(counter.ticks) + 1u)
{
    ++counter.ticks;
}

verified void lap(Counter& counter)
    expects (counter.laps < 14u)
    ensures (counter.laps == old(counter.laps) + 2u)
{
    counter.laps += 2u;
}

int main() {
    Counter counter{1u, 2u};
    tick(counter);
    lap(counter);
    return static_cast<int>(counter.ticks + counter.laps);
}
