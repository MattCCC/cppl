// `goto` (C++ [stmt.goto], SPEC.md C.11, COVERAGE-040, EDGECASE-089): a jump
// to a label later in a statement list that encloses it, out of loops and
// switches as a `break` leaves them. What holds after the label is what holds
// on each path that reaches it. The refused counterparts are
// `negative/goto_*.cpp`, driven by `negative/goto_statements.sh`.
#include <cstdio>

verified unsigned clamp(unsigned x)
    ensures (result <= 10u)
{
    unsigned y = x;
    if (y <= 10u) {
        goto done;
    }
    y = 10u;
done:
    return y;
}

// Out of two loops at once.
verified unsigned first_pair(unsigned n)
    expects (n < 50u)
    ensures (result <= n)
{
    unsigned found = 0u;
    for (unsigned i = 0u; i < n; ++i)
        invariant (found <= n && i <= n)
        decreases (n - i)
    {
        for (unsigned j = 0u; j < n; ++j)
            invariant (found <= n && j <= n && i < n)
            decreases (n - j)
        {
            if (i + j == n - 1u) {
                found = i;
                goto out;
            }
        }
    }
out:
    return found;
}

// Out of a switch, past what follows it.
verified unsigned classify(unsigned x)
    ensures (result == 1u || result == 4u)
{
    unsigned r = 0u;
    switch (x) {
        case 0u:
            r = 1u;
            goto done;
        default:
            r = 2u;
            break;
    }
    r = r * 2u;
done:
    return r;
}

// To the end of one iteration, as a `continue` would.
verified unsigned count_even(unsigned n)
    expects (n < 100u)
    ensures (result <= n)
{
    unsigned c = 0u;
    for (unsigned i = 0u; i < n; ++i)
        invariant (c <= i && i <= n)
        decreases (n - i)
    {
        if (i % 2u == 1u) {
            goto next;
        }
        ++c;
next:;
    }
    return c;
}

// To a label on an expression statement, which runs on both paths.
verified unsigned labelled(unsigned x)
    expects (x < 100u)
    ensures (result == x + 2u)
{
    if (x > 50u) {
        goto bump;
    }
    x = x + 1u;
    x = x - 1u;
bump:
    x++;
    return x + 1u;
}

// To a label after a return, which only the jump reaches.
verified unsigned after_return(unsigned x)
    expects (x < 100u)
    ensures (result == (x > 5u ? 2u : 1u))
{
    if (x > 5u) {
        goto big;
    }
    return 1u;
big:
    return 2u;
}

int main() {
    std::printf("%u %u %u %u %u %u %u %u %u %u %u\n", clamp(4u), clamp(40u), first_pair(7u), first_pair(0u),
                classify(0u), classify(3u), count_even(9u), labelled(3u), labelled(60u), after_return(9u),
                after_return(1u));
    return 0;
}
