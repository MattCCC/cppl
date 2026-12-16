// SPEC: GHOST-001, CXXTYPE-007
// A mathematical value has no indeterminate state, so a ghost of a domain is
// declared with the value it holds.
verified unsigned empty(unsigned x)
    ensures (result == x)
{
    ghost @Z total;
    return x;
}

int main() {
    return static_cast<int>(empty(2u));
}
