// A range-based for that copies each element reads them all.

verified unsigned last(unsigned y)
    ensures (result == y)
{
    unsigned a[2];
    a[0] = y;
    unsigned s = 0u;
    for (unsigned v : a)
        invariant (true)
    {
        s = v;
    }
    return s;
}

int main() {
    return static_cast<int>(last(1u));
}
