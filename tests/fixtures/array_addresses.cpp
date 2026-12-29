// SPEC: CONSTRUCT-012, CONSTRUCT-023, DEFINEDBEHAVIOR-006, DEFINEDBEHAVIOR-007
verified unsigned element()
    ensures (result == 12u)
{
    const unsigned a[4] = {4u, 8u, 12u, 16u};
    const unsigned* p = a;
    return *(p + 2);
}

verified unsigned displaced()
    ensures (result == 16u)
{
    const unsigned a[4] = {4u, 8u, 12u, 16u};
    const unsigned* p = a + 1;
    return *(2 + p);
}

verified unsigned last()
    ensures (result == 9u)
{
    const unsigned a[2] = {8u, 9u};
    const unsigned* p = a + 1;
    return *p;
}

verified bool end_position()
    ensures (result)
{
    const unsigned a[2] = {1u, 2u};
    const unsigned* p = a + 2;
    return p != nullptr;
}

verified long distance()
    ensures (result == -2)
{
    const unsigned a[3] = {1u, 1u, 1u};
    return &a[0] - &a[2];
}

verified bool ordering()
    ensures (result)
{
    const unsigned a[3] = {1u, 1u, 1u};
    return &a[0] < &a[1] && &a[1] <= &a[1] && &a[2] > &a[1] && &a[0] >= &a[0];
}

verified bool distinct_objects()
    ensures (!result)
{
    const unsigned a = 1u;
    const unsigned b = 1u;
    return &a == &b;
}

int main() {
    return element() == 12u && displaced() == 16u && last() == 9u && end_position() && distance() == -2 && ordering() &&
                   !distinct_objects()
               ? 0
               : 1;
}
