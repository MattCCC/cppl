// SPEC: STORAGE-012
//
// A call of a function that writes nothing through what it is handed is no
// step the calling body follows, so it shows two arguments apart only where
// they name two different locals. Two members are different objects, and
// nothing is shown of them here.
struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned first_of(const unsigned& a, const unsigned& b)
    expects (&a != &b)
    ensures (result == a)
{
    return a;
}

verified unsigned read_only()
    ensures (result == 1u)
{
    Pair pair{1u, 2u};
    return first_of(pair.first, pair.second);
}
