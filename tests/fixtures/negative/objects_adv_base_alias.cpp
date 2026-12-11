// SPEC: CLASS-015, CONSTRUCT-148
// A base handed by reference beside a reference the callee writes may be the
// same storage: the callee cannot claim of the base's entry values what its
// write through the other reference changes, and a caller handing a member of
// the base beside the base is refused, since the base's post-state is not
// modeled. The accepted twin is `fixtures/objects_adversarial.cpp`.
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

verified unsigned into_base(unsigned v)
    expects (v < 9u)
    ensures (result == v + v + v)
{
    Triple t{{v, v}, v};
    add_into(t, t.low);
    return t.low;
}

int main() {
    return 0;
}
