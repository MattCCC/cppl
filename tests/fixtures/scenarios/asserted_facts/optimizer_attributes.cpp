// SPEC: DECLCOVER-021
// `const` and `pure` promise the optimizer what a function reads and writes. A
// verified function that carries one is compiled as if that held, whatever its
// body does.

__attribute__((const)) verified unsigned false_reads_memory_as_const(const unsigned& x)
    ensures (result == x)
{
    return x;
}

__attribute__((pure)) verified unsigned false_writes_as_pure(unsigned& x)
    ensures (result == 1u)
{
    x = 1u;
    return x;
}

[[gnu::const]] verified unsigned false_scoped_const(const unsigned& x)
    ensures (result == x)
{
    return x;
}
