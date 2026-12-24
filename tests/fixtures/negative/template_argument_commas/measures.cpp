// A measure whose template arguments hold a comma is the one expression it is
// written as, and has to decrease.
#include <type_traits>

verified unsigned grows(unsigned n)
    expects (n < 9u)
    ensures (result == 9u)
{
    unsigned i = n;
    while (i < 9u)
        invariant (i <= 9u)
        decreases (std::integral_constant<unsigned, 9u>::value + i)
    {
        ++i;
    }
    return i;
}

// The components in the other order: `j` starts again where `i` advances.
verified unsigned restarts(unsigned n)
    expects (n < 9u)
    ensures (result == 9u)
{
    unsigned i = n;
    unsigned j = 3u;
    while (i < 9u || j > 0u)
        invariant (i <= 9u)
        decreases (j, std::integral_constant<unsigned, 9u>::value - i)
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

verified unsigned stays(unsigned n)
    ensures (result == 0u)
    decreases (static_cast<std::conditional_t<true, unsigned, int>>(n))
{
    if (n == 0u) {
        return 0u;
    }
    return stays(n);
}

int main() {
    return 0;
}
