// SPEC: CONSTRUCT-037
// Exclusive or, whose identities checksums and swaps rest on.

verified unsigned true_with_itself(unsigned a)
    ensures (result == 0u)
{
    return a ^ a;
}

verified unsigned true_with_zero(unsigned a)
    ensures (result == a)
{
    return a ^ 0u;
}

verified unsigned true_twice(unsigned a, unsigned b)
    ensures (result == a)
{
    return (a ^ b) ^ b;
}

verified unsigned true_with_all_ones(unsigned a)
    ensures (result == ~a)
{
    return a ^ 4294967295u;
}

verified unsigned true_order_does_not_matter(unsigned a, unsigned b)
    ensures (result == (b ^ a))
{
    return a ^ b;
}

verified unsigned true_sum_from_bits(unsigned a, unsigned b)
    ensures (result == a + b)
{
    return (a ^ b) + 2u * (a & b);
}

verified unsigned true_swap_without_a_temporary(unsigned a, unsigned b)
    ensures (result == a)
{
    unsigned x = a;
    unsigned y = b;
    x ^= y;
    y ^= x;
    x ^= y;
    return y;
}

verified unsigned true_constants()
    ensures (result == 6u)
{
    const unsigned x = 5u;
    return x ^ 3u;
}

verified unsigned false_is_a_sum(unsigned a, unsigned b)
    ensures (result == a + b)
{
    return a ^ b;
}

verified unsigned false_is_no_smaller(unsigned a, unsigned b)
    ensures (result >= a)
{
    return a ^ b;
}
