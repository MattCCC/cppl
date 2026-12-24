// SPEC: CORRECT-002, CORRECT-007, TERMINATION-007
// The same steps as a loop and as a recursion, neither of which states a
// measure. The loop makes its contract partial, and Clang compiles the unit
// without assuming that it ends. A recursion that need not end is refused
// instead: LLVM may take a call to return just as well, so it could be accepted
// only with the same care.

verified unsigned stepped_loop(unsigned i, unsigned n)
    expects (i % 2u == 0u)
    ensures (result == 1u && n % 2u == 0u)
{
    while (i != n)
        invariant (i % 2u == 0u)
    {
        i = i + 2u;
    }
    return 1u;
}

verified unsigned stepped_recursion(unsigned i, unsigned n)
    expects (i % 2u == 0u)
    ensures (result == 1u && n % 2u == 0u)
{
    if (i == n) {
        return 1u;
    }
    return stepped_recursion(i + 2u, n);
}

int main() {
    return stepped_loop(0u, 4u) == 1u && stepped_recursion(0u, 4u) == 1u ? 0 : 1;
}
