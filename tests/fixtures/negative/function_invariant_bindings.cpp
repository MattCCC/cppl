// SPEC: CONTRACT-016. Both names belong to the postcondition environment.
verified unsigned result_scope(unsigned x)
    invariant (result == x)
    ensures (result == x)
{
    return x;
}

verified void snapshot_scope(unsigned& x)
    invariant (old(x) == x)
{
    x = 1u;
}

int main() {}
