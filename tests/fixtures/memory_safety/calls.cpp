// Calls between functions of one unit: each call is checked against its
// callee's own certificate, which the compile checks in the same document, so
// the caller is covered with its callee (SPEC.md MEM-058).
verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

verified unsigned chained(unsigned value)
    ensures (result == value)
{
    unsigned first = leaf(value);
    first = leaf(first);
    return leaf(first);
}
