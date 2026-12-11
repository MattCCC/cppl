// SPEC: CONTRACT-009, VERIFIED-031
// `old(x)` is the value `x` had on entry (SPEC.md 11.4), so a postcondition
// stating a different relation to it than the body establishes is refused, and
// so is a caller relying on more than the postcondition says.
verified void bump(unsigned& x)
    expects (x < 10u)
    ensures (x == old(x) + 2u)
{
    x = x + 1u;
}

// The body changes its reference parameter, and the contract claims that it
// leaves it unchanged (TRUST.md 36.3).
verified void unchanged(unsigned& x)
    expects (x < 10u)
    ensures (x == old(x))
{
    x = x + 1u;
}

// So does a member function of the object it writes.
struct Counter {
    unsigned count = 0u;

    verified void tick()
        expects (count < 10u)
        ensures (count == old(count))
    {
        count = count + 1u;
    }
};

// A caller instantiates the entry value at the argument it passed, as it stood
// before the call. Were it the value the call leaves, the postcondition would
// state `x == x + 1u`, which is false, and anything would follow from it.
verified void bumped_once(unsigned& x)
    expects (x < 10u)
    ensures (x == old(x) + 1u)
{
    x = x + 1u;
}

verified unsigned twice(unsigned start)
    expects (start < 5u)
    ensures (result == start + 3u)
{
    unsigned value = start;
    bumped_once(value);
    bumped_once(value);
    return value;
}

int main() {
    unsigned value = 0u;
    bump(value);
    unchanged(value);
    Counter counter;
    counter.tick();
    return static_cast<int>(value + counter.count + twice(1u));
}
