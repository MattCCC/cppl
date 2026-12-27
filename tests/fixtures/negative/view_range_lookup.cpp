// SPEC: WORD-001, WORD-020, VERIFIED-049
#include <span>

namespace app {
pure bool valid_range(unsigned n) { return n != 0u; }
}
using app::valid_range;

verified unsigned wrong(unsigned n)
    expects (app::valid_range(n))
    ensures (result == 0u)
{
    return n;
}

verified unsigned unqualified(unsigned n)
    expects (valid_range(n))
    ensures (result != 0u)
{
    return n;
}

verified bool unrelated(std::span<unsigned> s, unsigned n)
    expects (app::valid_range(n))
    ensures (result)
{
    return s.first(0u).empty();
}
