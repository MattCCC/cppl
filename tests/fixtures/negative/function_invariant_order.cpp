// SPEC: CONTRACT-003, CONTRACT-016
verified void late(unsigned& x)
    ensures (x == 0u)
    invariant (x <= 8u)
{
    x = 0u;
}

verified void twice(unsigned& x)
    invariant (x <= 8u)
    invariant (x <= 7u)
{
    x = 0u;
}

verified void reversed(unsigned& x)
    invariant (x <= 8u)
    expects (x == 0u)
{
    x = 0u;
}

int main() {}
