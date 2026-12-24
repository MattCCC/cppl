// SPEC: DECLCOVER-021, DEFINEDBEHAVIOR-001
// An assumption is undefined behavior where it does not hold, so it is owed like
// any other operation and never adds a fact.

verified unsigned false_assumed_bound(unsigned x)
    ensures (result < 10u)
{
    [[assume(x < 10u)]];
    return x;
}

verified unsigned false_builtin_assume(unsigned x)
    ensures (result < 10u)
{
    __builtin_assume(x < 10u);
    return x;
}

verified unsigned false_unreachable(unsigned x)
    ensures (result < 10u)
{
    if (x >= 10u) {
        __builtin_unreachable();
    }
    return x;
}

verified unsigned true_tested_bound(unsigned x)
    ensures (result < 10u)
{
    if (x >= 10u) {
        return 9u;
    }
    return x;
}
