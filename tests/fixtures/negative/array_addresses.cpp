// SPEC: CONSTRUCT-012, CONSTRUCT-023, DEFINEDBEHAVIOR-006, DEFINEDBEHAVIOR-007
verified unsigned one_past()
    ensures (result == result)
{
    const unsigned a[2] = {1u, 2u};
    const unsigned* p = a + 2;
    return *p;
}

verified unsigned shifted_past()
    ensures (result == result)
{
    const unsigned a[2] = {1u, 2u};
    const unsigned* p = a + 1;
    return *(p + 1);
}

verified bool formed_outside()
    ensures (result)
{
    const unsigned a[2] = {1u, 2u};
    const unsigned* p = a + 3;
    return p != nullptr;
}

verified unsigned changed()
    ensures (result == 1u)
{
    const unsigned a[2] = {1u, 2u};
    const unsigned* p = a;
    ++p;
    return *p;
}

verified unsigned wrong_index()
    ensures (result == 1u)
{
    const unsigned a[2] = {1u, 2u};
    const unsigned* p = a + 1;
    return *p;
}

verified long unrelated()
    ensures (result == result)
{
    const unsigned a[2] = {1u, 2u};
    const unsigned b[2] = {1u, 2u};
    return &a[1] - &b[0];
}

verified bool ordered()
    ensures (result)
{
    const unsigned a = 1u;
    const unsigned b = 1u;
    return &a < &b;
}

verified long bytes()
    ensures (result == 4)
{
    const unsigned a[2] = {1u, 2u};
    return &a[1] - &a[0];
}

verified bool same_value()
    ensures (result)
{
    const unsigned a = 1u;
    const unsigned b = 1u;
    return &a == &b;
}

verified unsigned no_wrap()
    ensures (result == 1u)
{
    const unsigned a[2] = {1u, 2u};
    const unsigned* p = a + 1;
    return *(p + 4294967295u);
}

int main() { return 0; }
