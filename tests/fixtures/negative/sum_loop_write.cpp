// SPEC: STDMODEL-003, CASE-020
// The loop may reset `o`, so at its head and after it nothing is known of the
// state the construction established, and the read after it owes a state the
// path no longer holds.
#include <optional>

verified int looped(int a, int n)
    ensures (result == a)
{
    std::optional<int> o = a;
    int i = 0;
    while (i < n)
        invariant (i >= 0)
    {
        o.reset();
        i = i + 1;
    }
    return *o;
}
