// SPEC: STDMODEL-003
// `reset()` establishes a new version of `o`: the engaged state and the payload
// known before it describe the version it replaced, so the read owes a state
// nothing now establishes. Twin of rewritten in sum_type_operations.cpp.
#include <optional>

verified int rewritten(int a, int b)
    ensures (result == a)
{
    std::optional<int> o = a;
    o.reset();
    return o.value();
}
