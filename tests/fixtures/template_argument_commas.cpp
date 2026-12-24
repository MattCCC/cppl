// SPEC: TERMINATION-004, PROOFSRC-005
// A comma between template arguments separates neither two components of a
// measure nor two of the terms a proof reference is instantiated at.
// negative/template_argument_commas/ states measures that do not decrease and
// terms its Law does not hold at.
#include <type_traits>

verified unsigned counts_up(unsigned n)
    expects (n < 9u)
    ensures (result == 9u)
{
    unsigned i = n;
    while (i < 9u)
        invariant (i <= 9u)
        decreases (std::integral_constant<unsigned, 9u>::value - i)
    {
        ++i;
    }
    return i;
}

// Two components, of which the first holds a comma of its own.
verified unsigned restarts(unsigned n)
    expects (n < 9u)
    ensures (result == 9u)
{
    unsigned i = n;
    unsigned j = 3u;
    while (i < 9u || j > 0u)
        invariant (i <= 9u)
        decreases (std::integral_constant<unsigned, 9u>::value - i, j)
    {
        if (i < 9u) {
            ++i;
            j = 5u;
        } else {
            --j;
        }
    }
    return i;
}

verified unsigned to_zero(unsigned n)
    ensures (result == 0u)
    decreases (static_cast<std::conditional_t<true, unsigned, int>>(n))
{
    if (n == 0u) {
        return 0u;
    }
    return to_zero(n - 1u);
}

// Two conditional expressions are two components, whatever a `<` and a `>`
// enclose between them.
verified unsigned closes_in(unsigned n, unsigned m)
    expects (n < 100u && m < 100u)
    ensures (result == 0u)
{
    unsigned i = n;
    unsigned j = m;
    while (i > 0u)
        invariant (i < 100u && j < 100u)
        decreases (i < j ? i : i, i > j ? i : j)
    {
        --i;
    }
    return i;
}

law ordered(unsigned x, unsigned y)
    expects (x < y)
    proves (x != y);

proof three_and_four()
    proves (std::integral_constant<unsigned, 3u>::value != 4u)
{
    exact ordered(std::integral_constant<unsigned, 3u>::value, 4u);
}

proof converted(unsigned n)
    proves (n < 9u ==> static_cast<std::conditional_t<true, unsigned, int>>(n) != 9u)
{
    assume bound : n < 9u;
    exact ordered(static_cast<std::conditional_t<true, unsigned, int>>(n), 9u);
}

int main() {
    return counts_up(2u) == 9u && restarts(7u) == 9u && to_zero(4u) == 0u && closes_in(3u, 5u) == 0u ? 0 : 1;
}
