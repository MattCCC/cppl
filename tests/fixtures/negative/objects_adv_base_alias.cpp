// SPEC: CLASS-015, CONSTRUCT-148
// A base handed by reference beside a reference the callee writes may be the
// same storage: the callee cannot claim of the base's entry values what its
// write through the other reference changes, and a caller handing a member of
// the base beside the base does not keep that member's value. The accepted
// twin is `fixtures/objects_adversarial.cpp`.
struct Pair {
    unsigned low;
    unsigned high;
};

struct Triple : Pair {
    unsigned middle;
};

verified void add_into(const Pair& pair, unsigned& total)
    expects (pair.low < 10u && pair.high < 10u && total < 100u)
    ensures (total == old(total) + old(pair.low) + old(pair.high))
{
    const unsigned start = total;
    total = 0u;
    total = start + pair.low + pair.high;
}

verified void increase(const Pair& pair, unsigned& total)
    expects (total < 100u)
    ensures (total == old(total) + 1u)
{
    total = total + 1u;
}

verified unsigned into_base(unsigned v)
    expects (v < 9u)
    ensures (result == v)
{
    Triple t{{v, v}, v};
    increase(t, t.low);
    return t.low;
}

int main() {
    return 0;
}
