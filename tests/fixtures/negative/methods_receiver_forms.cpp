// SPEC: CLASS-011, CLASS-015
//
// A receiver this implementation forms no sound place for is refused where the
// call is written: a temporary, which is a new object rather than one the
// caller holds. An element selected at a term has the value some element of the
// array holds, which its call leaves unknown. An object a parameter designates
// by reference is followed member by member, so a call on it leaves the value
// its contract states, and a claim of another value is refused.
struct Cell {
    unsigned v;

    verified void set(unsigned x)
        ensures (v == x)
    {
        v = x;
    }

    verified unsigned get() const
        ensures (result == v)
    {
        return v;
    }
};

verified unsigned through_reference(Cell& c)
    ensures (result == 6u)
{
    c.set(5u);
    return c.get();
}

verified unsigned at_index(unsigned i)
    expects (i < 3u)
    ensures (result == 7u)
{
    Cell cells[3] = {{7u}, {7u}, {7u}};
    return cells[i].get();
}

verified unsigned temporary()
    ensures (result == 7u)
{
    return Cell{7u}.get();
}

int main() {
    return 0;
}
