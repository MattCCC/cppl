// SPEC: DECLCOVER-021, STMT-003
//
// Statements and labels marked `[[likely]]` or `[[unlikely]]` (C++
// [dcl.attr.likelihood]) are verified as the statements and labels they mark:
// the branches of an if, an expression statement and a block, a statement in a
// loop body, and the case and default labels of a switch, with fall-through
// after a marked label.
#include <cstdio>

verified unsigned likely_branch(unsigned x)
    expects (x < 100u)
    ensures (result == (x > 10u ? x - 10u : x + 1u))
{
    if (x > 10u) [[likely]] {
        return x - 10u;
    } else [[unlikely]] {
        return x + 1u;
    }
}

verified unsigned marked_statement(unsigned x)
    expects (x < 100u)
    ensures (result == x + 2u)
{
    unsigned y = x;
    [[likely]] y = y + 1u;
    [[unlikely]] { y = y + 1u; }
    return y;
}

verified unsigned marked_loop(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        [[likely]] i = i + 1u;
    }
    return i;
}

verified unsigned marked_labels(unsigned k)
    ensures (result == (k == 0u ? 3u : (k == 1u ? 2u : 7u)))
{
    unsigned total = 0u;
    switch (k) {
        [[likely]] case 0u:
            total = total + 1u;
            [[fallthrough]];
        [[unlikely]] case 1u:
            total = total + 2u;
            break;
        [[unlikely]] default:
            total = 7u;
    }
    return total;
}

int main() {
    std::printf("%u %u %u %u %u %u %u\n", likely_branch(15u), likely_branch(3u), marked_statement(4u), marked_loop(6u),
                marked_labels(0u), marked_labels(1u), marked_labels(9u));
    return 0;
}
