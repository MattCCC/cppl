verified unsigned division(unsigned x, unsigned y)
    expects (y != 0u)
    ensures (result == x / y)
{
    return x / y;
}
