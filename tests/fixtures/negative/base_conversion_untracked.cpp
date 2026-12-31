// SPEC: CLASS-015, CLASS-021
// A base that holds a pointer is no value assembled from its members, so a
// derived object handed on as that base is not the places of the base's
// members. A callee that may write it, and a callee that reads it while the
// same call writes storage that may be it, are refused.
struct Held {
    unsigned tag;
    const unsigned* place;
};

struct Holding : Held {
    unsigned more;
};

verified void touch(Held& held)
    ensures (true)
{
}

verified unsigned tag_then_set(const Held& held, unsigned& out)
    ensures (result == old(held.tag))
{
    const unsigned before = held.tag;
    out = before + 1u;
    return before;
}

verified void handed_to_a_writer(Holding& holding)
    ensures (true)
{
    touch(holding);
}

verified unsigned read_while_written(const Holding& holding, unsigned& out)
    ensures (result == old(holding.tag))
{
    return tag_then_set(holding, out);
}

int main() {
    return 0;
}
