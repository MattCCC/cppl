verified unsigned bump_zero(unsigned x)
    expects (x == 0u)
    ensures (result == 1u)
{
    return x + 1u;
}

verified unsigned caller(unsigned x)
    expects (x == 0u)
    ensures (result == 1u)
{
    return bump_zero(x);
}
