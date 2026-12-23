// SPEC: SPECEXPR-009
// Refused: an invariant of a loop that is a comma expression, and one whose
// quantifier has such a body.

verified unsigned plain(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i >= 0u, i <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}

verified unsigned enclosed(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant ((i >= 0u, i <= n))
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}

verified unsigned quantified(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && forall (unsigned k) { k >= 0u, k == k })
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}

int main() {
    return plain(3u) + enclosed(4u) + quantified(5u) == 12u ? 0 : 1;
}
