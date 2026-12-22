// A loop no iteration of which can begin another: every path through its
// body leaves it by `break`, so its modeled program has no cycle, and the
// profile covers the definition (SPEC.md MEM-060). The pointer it sets to an
// object of the body designates `a` again before the loop is left. The
// verified function beside it gives the unit its checked erased bytes.
verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

int first_read(int a) {
    int* p = &a;
    int v = 0;
    while (a != 0) {
        int x = a;
        p = &x;
        v = *p;
        p = &a;
        break;
    }
    return v;
}
