// SPEC: GHOST-001, DEFINEDBEHAVIOR-010
// A ghost declared without a value holds what C++ leaves such a local, an
// indeterminate value, and nothing that runs may write it later, so no proof
// may read it.
verified unsigned empty(unsigned x)
    ensures (result == x)
{
    ghost unsigned g;
    ghost unsigned h = g;
    return x;
}

int main() {
    return static_cast<int>(empty(2u));
}
