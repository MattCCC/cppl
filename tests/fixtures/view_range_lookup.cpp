// SPEC: WORD-001, WORD-020, VERIFIED-049, ERASE-002
#include <span>

namespace app {
pure bool valid_range(unsigned n) {
    return n != 0u;
}
}
using app::valid_range;

verified unsigned test(unsigned n)
    expects (app::valid_range(n))
    ensures (result != 0u)
{
    return n;
}

verified bool empty(std::span<unsigned> s)
    expects (valid_range(s))
    ensures (result)
{
    return s.first(0u).empty();
}

int main() {
    return !valid_range(test(1u)) || valid_range(0u) || !empty({});
}
