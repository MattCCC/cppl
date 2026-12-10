// SPEC: STDMODEL-003
// After the assignment the payload is `b`, never the `a` it replaced: twin of
// rewritten in sum_type_operations.cpp, claiming the stale payload.
#include <optional>

verified int rewritten(int a, int b)
    ensures (result == a)
{
    std::optional<int> o = a;
    o = b;
    return o.value();
}
