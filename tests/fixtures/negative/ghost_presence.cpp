// SPEC: GHOST-001, GHOST-002
// Recording presence cannot establish its negation on the next iteration.
#include <optional>

verified unsigned present(const std::optional<unsigned>& held, unsigned n)
    ensures (result == n)
{
    ghost std::optional<unsigned> entry = held;
    ghost bool holds = entry.has_value();
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && (i == 0u || holds != held.has_value()))
    {
        ++i;
    }
    return i;
}

int main() {
    return 0;
}
