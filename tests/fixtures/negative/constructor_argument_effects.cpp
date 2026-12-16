// SPEC: CLASS-019, CONSTRUCT-108, CONCUR-002
// What an initializer's argument may not evaluate: a call on the object under
// construction, whose members hold nothing yet; a call that writes, which the
// order C++ leaves open among the arguments would let another one see; and a
// call whose own argument reads storage any code may change.
unsigned origin = 3u;

verified unsigned next(unsigned value)
    ensures (result == value + 1u)
{
    return value + 1u;
}

verified unsigned advance(unsigned& value)
    ensures (result == old(value) && value == old(value) + 1u)
{
    const unsigned before = value;
    value = value + 1u;
    return before;
}

struct Object {
    unsigned offset;

    verified unsigned level() const
        ensures (result == offset)
    {
        return offset;
    }

    verified explicit Object(bool, unsigned from)
        ensures (offset == from) : offset(from) {}

    verified Object()
        ensures (true) : Object(true, level()) {}
};

struct Writes {
    unsigned offset;

    verified explicit Writes(unsigned low, unsigned high)
        ensures (offset == low + high) : offset(low + high) {}

    verified explicit Writes(unsigned start)
        ensures (offset == start + start) : Writes(advance(start), start) {}
};

struct Nested {
    unsigned offset;

    verified explicit Nested(bool, unsigned from = next(origin))
        ensures (offset == from) : offset(from) {}

    verified Nested()
        ensures (offset == 4u) : Nested(true) {}
};

int main() {
    return 0;
}
