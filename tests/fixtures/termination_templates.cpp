// Measures of function templates (SPEC.md TERMINATION-004 to TERMINATION-007,
// TEMPLATE-001). Every specialization is a function of its own: its measure is
// read at its own arguments, and its recursion descends there or is refused.

template <unsigned Step>
verified unsigned walk(unsigned n)
    expects (Step > 0u)
    ensures (result == 0u)
    decreases (n)
{
    if (n < Step) {
        return 0u;
    }
    return walk<Step>(n - Step);
}

template <typename T>
verified T drain(T amount)
    ensures (result == 0u)
    decreases (amount)
{
    if (amount == 0u) {
        return amount;
    }
    return drain<T>(amount / 2u);
}

// A list whose components stand on lines of their own, and a measure whose
// value depends on the argument the template was given.
template <unsigned Width>
verified unsigned sweep(unsigned row, unsigned column)
    expects (row <= 1000u && column <= Width && Width <= 1000u)
    ensures (result == 0u)
    decreases (row,
               Width - column)
{
    if (column < Width) {
        return sweep<Width>(row, column + 1u);
    }
    if (row == 0u) {
        return 0u;
    }
    return sweep<Width>(row - 1u, 0u);
}

// An explicit specialization states its own contract and its own measure.
template <>
verified unsigned walk<7u>(unsigned n)
    ensures (result == 0u)
    decreases (n)
{
    return n == 0u ? 0u : walk<7u>(n - 1u);
}

int main() {
    const unsigned walked = walk<1u>(5u) + walk<3u>(10u) + walk<7u>(9u);
    const unsigned swept = sweep<2u>(2u, 0u) + sweep<4u>(1u, 3u);
    const unsigned drained = drain<unsigned>(84u);
    const unsigned long long wide = drain<unsigned long long>(10000000000u);
    return walked == 0u && swept == 0u && drained == 0u && wide == 0u ? 0 : 1;
}
