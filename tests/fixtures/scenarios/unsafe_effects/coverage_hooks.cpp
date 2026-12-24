// SPEC: UNSAFE-005, EXPR-002
// FLAGS: -fsanitize-coverage=trace-pc
// REFUSED: with '-fsanitize-coverage-trace-pc' its functions call one that the program may define
// Every branch calls a hook another unit may define.

verified unsigned false_hook_at_a_branch(const unsigned& x, bool b)
    ensures (result == 0u)
{
    const unsigned before = x;
    unsigned other = 1u;
    if (b) {
        other = 2u;
    }
    return (x - before) + (other - other);
}
