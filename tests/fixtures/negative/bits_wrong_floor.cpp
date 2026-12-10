// SPEC: ARITH-005
// A signed right shift claimed to truncate, as division does: twin of
// minus_two. C++20 rounds it down; earlier modes leave it
// implementation-defined.
verified int minus_two(int x)
    expects (x == -3)
    ensures (result == x / 2)
{
    return x >> 1;
}
